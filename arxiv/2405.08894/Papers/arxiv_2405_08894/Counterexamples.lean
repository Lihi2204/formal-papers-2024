module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Marouan
   Handa, Jan Zeman, "Global weight optimization of frame structures under free-vibration
   eigenvalue constraints", arXiv:2405.08894, https://arxiv.org/abs/2405.08894, DOI:
   https://doi.org/10.1137/24M1713934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08894.ScalingConditions
public import Papers.arxiv_2405_08894.BeamElements

import PaperLib.Optimization.SumOfSquares.MomentCone

/-!
# Counterexamples for Section 3.2 and Section 3.3 Claims

This module constructs concrete finite-dimensional `FrameProblem` instances certifying the
exact boundary assumptions documented in `README.md#formalization-notes`.

## Main declarations

- Counterexample 0 (`lower_quasiconvex_counterexample`):
  Refutes convexity and quasiconvexity of `\label{eq:bilevel-lower}` on the full `δ ≥ 0`
  feasible set `{δ | IsLowerFeasible aHat δ}` when `M_0 = 0` and `force = 0` (`Ls = ∅`),
  on `disconnectedSampleFrame` with `aHat = ![1]`: `0` and `1` are feasible while `1/2` is not.
- Counterexample 1 (`supremum_eq_counterexample`):
  Refutes the un-repaired equality `\label{prop:supremum}` when
  `Ker(\hat{K}^{(2)} + \hat{K}^{(3)}) \cap Im(K)` is larger than
  `Ker(\hat{K}^{(2)} + \hat{K}^{(3)}) \cap Im(M)`: here `⨆ δ > 0, rayleighMin ... δ = 1 < 2`.
- Counterexample 2a (`scaling_massless_coupling_counterexample`):
  Refutes `\label{prop:scaling}` when non-strict membrane positivity holds only on
  `Ker(\hat{K}^{(2)} + \hat{K}^{(3)}) \cap Im(M)` without controlling massless coupling modes.
- Counterexample 2b (`scaling_boundary_nonstrict_counterexample`) &
  Counterexample 2c (`scaling_nonstructural_mass_counterexample`):
  Refute `\label{prop:scaling}` and `\label{th:feasibility_cond}` under non-strict `≥ 0`
  membrane equality on `Ker(\hat{K}^{(2)} + \hat{K}^{(3)})` (`M_0 = 0` bending-coupled case and
  `1×1` nonstructural mass `M_0 > 0` case).
- Counterexample 3 (`initial_ub_zero_entry_counterexample`):
  Refutes `\label{lemma:initial_ub}` when `\tilde{a}` is permitted to have zero entries (`0 ≤ aHat`)
  so that `Ker(∑ (K^{(2)} + K^{(3)})) ⊊ Ker(\hat{K}^{(2)}(\tilde{a}) + \hat{K}^{(3)}(\tilde{a}))`.
- Counterexample 4 (`singularConvFrame`, `singularConvFrame_unique_minimizer`,
  `singularConvFrame_gap_diverges`):
  Refutes the unguarded conclusion of `\label{th:convergence_up}` on a 2-element frame with a
  unique (hence convex) global minimizer `![0, 1]` due to the thin-element boundary singularity.
-/

public section

open Filter Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2405_08894

/-! ### Counterexample 1 & 2a: Massless Coupling Mode -/

section MasslessCoupling

/-- Coupled 2×2 membrane stiffness matrix for Counterexamples 1 and 2a. -/
def k1Coupled : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![2, 1; 1, 1]

/-- Rank-1 2×2 structural mass matrix for Counterexamples 1, 2a, and 2b. -/
def m1Rank1 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 0]

private lemma k1Coupled_psd (e : Fin 1) : (k1Coupled e).PosSemidef := by
  have hHerm : (k1Coupled e).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial]
  simp only [k1Coupled, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private lemma m1Rank1_psd (e : Fin 1) : (m1Rank1 e).PosSemidef := by
  have hHerm : (m1Rank1 e).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial]
  simp only [m1Rank1, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 0)]

/-- **Counterexample 1**: with `K₁ = !![2, 1; 1, 1]`, `K₂ = K₃ = 0`,
`M₀ = 0`, `M₁ = !![1, 0; 0, 0]`, and `aHat = ![1]`, we have `Im(M) ⊆ Im(K)`, every vector
`w ∈ Ker(K₂ + K₃) ∩ Im(M)` (`w ≠ 0`) has `(wᵀ hatK₁ w) / (wᵀ hatM₁ w) = 2`, yet
`⨆ δ > 0, rayleighMin ... δ = 1 < 2`. -/
theorem supremum_eq_counterexample :
    let aHat : Fin 1 → ℝ := ![1]
    LinearMap.range (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness k1Coupled (fun _ ↦ 0) (fun _ ↦ 0) aHat).mulVecLin ∧
    (∀ w : Fin 2 → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 2 aHat +
        hatStiffTerm (fun _ ↦ 0) 3 aHat).mulVecLin →
      w ∈ LinearMap.range (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin →
      w ≠ 0 →
      dotProduct w ((hatStiffTerm k1Coupled 1 aHat).mulVec w) /
        dotProduct w ((hatMass1 m1Rank1 aHat).mulVec w) = 2) ∧
    (⨆ d : Set.Ioi (0 : ℝ),
      rayleighMin k1Coupled (fun _ ↦ 0) (fun _ ↦ 0) 0 m1Rank1 aHat d.1) = 1 := by
  intro aHat
  have hK1 : polyStiffness k1Coupled (fun _ ↦ 0) (fun _ ↦ 0) aHat = !![2, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [polyStiffness_def, k1Coupled, aHat]
  have hM1 : affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [affineMass_def, m1Rank1, aHat]
  have hhatK1 : hatStiffTerm k1Coupled 1 aHat = !![2, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hatStiffTerm_def, k1Coupled, aHat]
  have hhatM1 : hatMass1 m1Rank1 aHat = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hatMass1_def, m1Rank1, aHat]
  have hrange : LinearMap.range (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness k1Coupled (fun _ ↦ 0) (fun _ ↦ 0) aHat).mulVecLin := by
    intro y _
    refine ⟨![y 0 - y 1, 2 * y 1 - y 0], ?_⟩
    rw [Matrix.mulVecLin_apply, hK1]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> ring
  refine ⟨hrange, fun w _ hwM hw0 ↦ ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hwM
    rw [Matrix.mulVecLin_apply, hM1] at hu
    have hw1 : w 1 = 0 := by
      have := congrFun hu 1
      simpa [Matrix.mulVec, dotProduct] using this.symm
    have hw0_ne : w 0 ≠ 0 := fun h0 ↦ hw0 (by ext i; fin_cases i <;> simp [h0, hw1])
    rw [hhatK1, hhatM1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hw1]
    field_simp [hw0_ne]
    ring
  · have hray_eq : ∀ d : Set.Ioi (0 : ℝ),
        rayleighMin k1Coupled (fun _ ↦ 0) (fun _ ↦ 0) 0 m1Rank1 aHat d.1 = 1 := fun d ↦ by
      rw [rayleighMin_def]
      have hd : 0 < d.1 := d.2
      have hne_mem : ![-1, 1] ∉ LinearMap.ker
          (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin := by
        intro hk
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hM1] at hk
        have h0 := congrFun hk 0
        simp [Matrix.mulVec, dotProduct] at h0
      have hval_neg11 :
          dotProduct ![-1, 1] ((polyStiffness k1Coupled (fun _ ↦ 0) (fun _ ↦ 0)
            (fun e ↦ d.1 * aHat e)).mulVec ![-1, 1]) /
          dotProduct ![-1, 1] ((affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1
            (fun e ↦ d.1 * aHat e)).mulVec ![-1, 1]) = 1 := by
        rw [dotProduct_polyStiffness_smul, dotProduct_affineMass_smul, hhatK1, hhatM1]
        simp only [hatStiffTerm_def, Finset.sum_const_zero, smul_zero,
          Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hd.ne']
        ring
      have hle1 : sInf ((fun v : Fin 2 → ℝ ↦
            dotProduct v ((polyStiffness k1Coupled (fun _ ↦ 0) (fun _ ↦ 0)
              (fun e ↦ d.1 * aHat e)).mulVec v) /
            dotProduct v ((affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1
              (fun e ↦ d.1 * aHat e)).mulVec v)) ''
          {v : Fin 2 → ℝ |
            v ∉ LinearMap.ker (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin})
          ≤ 1 := by
        rw [← hval_neg11]
        refine csInf_le ⟨0, ?_⟩ ⟨![-1, 1], hne_mem, rfl⟩
        rintro _ ⟨v, _, rfl⟩
        have ha_d : ∀ e : Fin 1, 0 ≤ d.1 * aHat e := fun e ↦
          mul_nonneg hd.le (by fin_cases e; simp [aHat])
        have hKδ := posSemidef_polyStiffness k1Coupled_psd (fun _ ↦ Matrix.PosSemidef.zero)
          (fun _ ↦ Matrix.PosSemidef.zero) ha_d
        have hMδ := posSemidef_affineMass Matrix.PosSemidef.zero m1Rank1_psd ha_d
        exact div_nonneg (by simpa only [star_trivial] using hKδ.dotProduct_mulVec_nonneg v)
          (by simpa only [star_trivial] using hMδ.dotProduct_mulVec_nonneg v)
      have hge1 : 1 ≤ sInf ((fun v : Fin 2 → ℝ ↦
            dotProduct v ((polyStiffness k1Coupled (fun _ ↦ 0) (fun _ ↦ 0)
              (fun e ↦ d.1 * aHat e)).mulVec v) /
            dotProduct v ((affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1
              (fun e ↦ d.1 * aHat e)).mulVec v)) ''
          {v : Fin 2 → ℝ |
            v ∉ LinearMap.ker
              (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin}) := by
        refine le_csInf ⟨1, ![-1, 1], hne_mem, hval_neg11⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hM1]
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, h0])
        have hden_pos : 0 < dotProduct v ((affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1
            (fun e ↦ d.1 * aHat e)).mulVec v) := by
          rw [dotProduct_affineMass_smul, hhatM1]
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.zero_apply]
          have hv0_sq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
          nlinarith
        dsimp only
        rw [le_div_iff₀ hden_pos, dotProduct_polyStiffness_smul, dotProduct_affineMass_smul,
          hhatK1, hhatM1]
        simp only [hatStiffTerm_def, Finset.sum_const_zero, smul_zero, Matrix.zero_apply,
          dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (v 0 + v 1)]
      exact le_antisymm hle1 hge1
    simp only [hray_eq]
    exact ciSup_const

/-- **Counterexample 2a**: with `lam = 3/2`, strict membrane positivity
holds on `(Ker(K₂ + K₃) ∩ Im(M)) \ {0}`, `Im(M) ⊆ Im(K)`, yet NO `δ > 0` makes
`K(δ aHat) - (3/2) M(δ aHat)` positive semidefinite. -/
theorem scaling_massless_coupling_counterexample :
    let aHat : Fin 1 → ℝ := ![1]
    LinearMap.range (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness k1Coupled (fun _ ↦ 0) (fun _ ↦ 0) aHat).mulVecLin ∧
    (∀ w : Fin 2 → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 2 aHat +
        hatStiffTerm (fun _ ↦ 0) 3 aHat).mulVecLin →
      w ∈ LinearMap.range (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm k1Coupled 1 aHat -
        (3 / 2 : ℝ) • hatMass1 m1Rank1 aHat).mulVec w)) ∧
    (∀ δ : ℝ, 0 < δ →
      ¬ (polyStiffness k1Coupled (fun _ ↦ 0) (fun _ ↦ 0) (fun e ↦ δ * aHat e) -
        (3 / 2 : ℝ) • affineMass 0 m1Rank1 (fun e ↦ δ * aHat e)).PosSemidef) := by
  intro aHat
  obtain ⟨hrange, hquot, _⟩ := supremum_eq_counterexample
  refine ⟨hrange, fun w hwK hwM hw0 ↦ ?_, fun δ hδ hpsd ↦ ?_⟩
  · have hq := hquot w hwK hwM hw0
    have ha1 : ∀ e : Fin 1, 0 ≤ aHat e := fun e ↦ by fin_cases e; simp [aHat]
    have hhatM := posSemidef_hatMass1 m1Rank1_psd ha1
    have hm_pos : 0 < dotProduct w ((hatMass1 m1Rank1 aHat).mulVec w) := by
      refine lt_of_le_of_ne
        (by simpa only [star_trivial] using hhatM.dotProduct_mulVec_nonneg w) fun h0 ↦ ?_
      have hker := hhatM.mem_ker_mulVecLin_iff_dotProduct_eq_zero.mpr h0.symm
      rw [hatMass1_def] at hker
      have hw_ker_M : (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVec w = 0 := by
        rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker]
        simpa [affineMass_def] using hker
      obtain ⟨u, hu⟩ := hwM
      have hM_symm : (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat)ᵀ =
          affineMass 0 m1Rank1 aHat := Matrix.isHermitian_iff_isSymm.mp
        (posSemidef_affineMass Matrix.PosSemidef.zero m1Rank1_psd ha1).isHermitian
      have hww : dotProduct w w = 0 := by
        calc dotProduct w w
            = dotProduct
                ((affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVec u) w := by
              rw [← Matrix.mulVecLin_apply, hu]
          _ = dotProduct u
                ((affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat)ᵀ.mulVec w) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm]
          _ = 0 := by rw [hM_symm, hw_ker_M, dotProduct_zero]
      exact hw0 (dotProduct_self_eq_zero.mp hww)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hmul := (div_eq_iff hm_pos.ne').mp hq
    linarith
  · have hq := hpsd.dotProduct_mulVec_nonneg ![-2, 1]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_polyStiffness_smul, dotProduct_affineMass_smul] at hq
    simp only [hatStiffTerm_def, hatMass1_def, k1Coupled, m1Rank1, aHat, Finset.sum_const_zero,
      smul_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, pow_one, one_smul, Matrix.cons_val_fin_one] at hq
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq
    nlinarith

end MasslessCoupling

/-! ### Counterexamples 2b & 2c: Non-Strict Boundary and Nonstructural Mass -/

section BoundaryAndMass0

/-- Rank-1 2×2 membrane boundary stiffness matrix for Counterexample 2b. -/
def k1Bdry : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 1; 1, 1]

/-- Rank-1 2×2 bending boundary stiffness matrix for Counterexample 2b. -/
def k2Bdry : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, 0; 0, 1]

private lemma k1Bdry_psd (e : Fin 1) : (k1Bdry e).PosSemidef := by
  have hHerm : (k1Bdry e).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial]
  simp only [k1Bdry, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 0 + x 1)]

private lemma k2Bdry_psd (e : Fin 1) : (k2Bdry e).PosSemidef := by
  have hHerm : (k2Bdry e).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial]
  simp only [k2Bdry, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 1)]

/-- **Counterexample 2b**: even with
`M₀ = 0`, `Im(M) ⊆ Im(K)`, and non-strict PSD (`0 ≤ wᵀ (hatK₁ - λ hatM₁) w`) on the entire
bending kernel `Ker(hatK₂ + hatK₃)`, equality on a vector with off-diagonal coupling makes
`K(δ aHat) - λ M(δ aHat)` non-PSD for EVERY `δ > 0`. -/
theorem scaling_boundary_nonstrict_counterexample :
    let aHat : Fin 1 → ℝ := ![1]
    LinearMap.range (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness k1Bdry k2Bdry (fun _ ↦ 0) aHat).mulVecLin ∧
    (∀ w : Fin 2 → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm k2Bdry 2 aHat +
        hatStiffTerm (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) 3 aHat).mulVecLin →
      0 ≤ dotProduct w ((hatStiffTerm k1Bdry 1 aHat -
        (1 : ℝ) • hatMass1 m1Rank1 aHat).mulVec w)) ∧
    (∀ δ : ℝ, 0 < δ →
      ¬ (polyStiffness k1Bdry k2Bdry (fun _ ↦ 0) (fun e ↦ δ * aHat e) -
        (1 : ℝ) • affineMass 0 m1Rank1 (fun e ↦ δ * aHat e)).PosSemidef) := by
  intro aHat
  have hK : polyStiffness k1Bdry k2Bdry (fun _ ↦ 0) aHat = !![1, 1; 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [polyStiffness_def, k1Bdry, k2Bdry, aHat]; norm_num
  have hrange : LinearMap.range (affineMass (0 : Matrix (Fin 2) (Fin 2) ℝ) m1Rank1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness k1Bdry k2Bdry (fun _ ↦ 0) aHat).mulVecLin := by
    intro y _
    refine ⟨![2 * y 0 - y 1, y 1 - y 0], ?_⟩
    rw [Matrix.mulVecLin_apply, hK]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> ring
  refine ⟨hrange, fun w hwK ↦ ?_, fun δ hδ hpsd ↦ ?_⟩
  · have ha1 : ∀ e : Fin 1, 0 ≤ aHat e := fun e ↦ by fin_cases e; simp [aHat]
    have hhat2 := posSemidef_hatStiffTerm k2Bdry_psd 2 ha1
    have hhat3 := posSemidef_hatStiffTerm (n := Fin 2) (fun _ ↦ Matrix.PosSemidef.zero) 3 ha1
    rw [hhat2.ker_add_eq_inf hhat3] at hwK
    have hw2 := LinearMap.mem_ker.mp hwK.1
    rw [hatStiffTerm_def] at hw2
    have hw1 : w 1 = 0 := by
      have := congrFun hw2 1
      simpa [k2Bdry, aHat, Matrix.mulVec, dotProduct] using this
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hatStiffTerm_def, hatMass1_def]
    simp [k1Bdry, m1Rank1, aHat, dotProduct, Matrix.mulVec, hw1]
  · have hq := hpsd.dotProduct_mulVec_nonneg ![-(δ + 1), 1]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_polyStiffness_smul, dotProduct_affineMass_smul] at hq
    simp [hatStiffTerm_def, hatMass1_def, k1Bdry, k2Bdry, m1Rank1, aHat, dotProduct,
      Matrix.mulVec] at hq
    nlinarith

/-- **Counterexample 2c**: in `1×1` with
nonstructural mass `M₀ = [[1]]`, `M₁ = [[1]]`, `K₁ = [[1]]`, `K₂ = K₃ = 0`, `λ = 1`, we have
`Im(M) ⊆ Im(K)` and `hatK₁ - λ hatM₁ = 0 ⪰ 0`, yet `K(δ aHat) - λ M(δ aHat) = [[-1]]` is never
PSD for any `δ : ℝ`. -/
theorem scaling_nonstructural_mass_counterexample :
    let K1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
    let Z : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let M0 : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let M1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![1]
    let aHat : Fin 1 → ℝ := ![1]
    LinearMap.range (affineMass M0 M1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness K1 Z Z aHat).mulVecLin ∧
    (∀ w : Fin 1 → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm Z 2 aHat + hatStiffTerm Z 3 aHat).mulVecLin →
      0 ≤ dotProduct w ((hatStiffTerm K1 1 aHat - (1 : ℝ) • hatMass1 M1 aHat).mulVec w)) ∧
    (∀ δ : ℝ, ¬ (polyStiffness K1 Z Z (fun e ↦ δ * aHat e) -
      (1 : ℝ) • affineMass M0 M1 (fun e ↦ δ * aHat e)).PosSemidef) := by
  intro K1 Z M0 M1 aHat
  refine ⟨?_, fun w _ ↦ ?_, fun δ hpsd ↦ ?_⟩
  · intro y _
    refine ⟨y, ?_⟩
    rw [Matrix.mulVecLin_apply, polyStiffness_def]
    ext i; fin_cases i; dsimp [K1, Z, aHat]; simp [Matrix.mulVec, dotProduct]
  · simp [hatStiffTerm_def, hatMass1_def, K1, M1, aHat]
  · have hq := hpsd.dotProduct_mulVec_nonneg ![1]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_polyStiffness_smul, dotProduct_affineMass_smul] at hq
    simp [hatStiffTerm_def, hatMass1_def, K1, Z, M0, M1, aHat, dotProduct, Matrix.mulVec] at hq
    linarith

end BoundaryAndMass0

/-! ### Counterexample 3: Zero Entry Escaping Fixed-Support Kernel in `\label{lemma:initial_ub}` -/

section InitialUBCounterexample

private lemma diag_psd_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hEq : (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![a, b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hEq]
  exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> assumption

/-- 2-element, 2-DOF frame witnessing failure of `\label{lemma:initial_ub}` when zero entries
escape the fixed-support bending kernel `Ker(∑ (K^{(2)}_e + K^{(3)}_e))`. -/
def initUBFrame :
    FrameProblem (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  len := ![1, 1]
  lenPos e := by fin_cases e <;> norm_num
  density := ![1, 1]
  densityPos e := by fin_cases e <;> norm_num
  cBar := ![1]
  cBarPos _ := by norm_num
  force _ := ![1, 0]
  staticK1 _ e := if e = 0 then !![1, 0; 0, 0] else 0
  staticK1PSD _ e := by
    split_ifs
    · exact diag_psd_fin2 (by norm_num) (by norm_num)
    · exact Matrix.PosSemidef.zero
  staticK2 _ _ := 0
  staticK2PSD _ _ := Matrix.PosSemidef.zero
  staticK3 _ _ := 0
  staticK3PSD _ _ := Matrix.PosSemidef.zero
  lambdaBar := ![1]
  lambdaBarPos _ := by norm_num
  vibK1 _ e := if e = 0 then !![1, 0; 0, 1] else 0
  vibK1PSD _ e := by
    split_ifs
    · exact diag_psd_fin2 (by norm_num) (by norm_num)
    · exact Matrix.PosSemidef.zero
  vibK2 _ e := if e = 1 then !![0, 0; 0, 1] else 0
  vibK2PSD _ e := by
    split_ifs
    · exact diag_psd_fin2 (by norm_num) (by norm_num)
    · exact Matrix.PosSemidef.zero
  vibK3 _ _ := 0
  vibK3PSD _ _ := Matrix.PosSemidef.zero
  mass0 _ := 0
  mass0PSD _ := Matrix.PosSemidef.zero
  mass1 _ e := if e = 0 then !![1, 0; 0, 2] else 0
  mass1PSD _ e := by
    split_ifs
    · exact diag_psd_fin2 (by norm_num) (by norm_num)
    · exact Matrix.PosSemidef.zero

/-- **Counterexample 3**: `(γ = 1/2, aHat = ![1, 0])` satisfies
every constraint of the linearized SDP `\label{eq:linprob}` (`initUBFrame.IsLinearInitFeasible`),
yet `initUBFrame.IsLowerFeasible ![1, 0] δ` holds for NO `δ : ℝ` at all. -/
theorem initial_ub_zero_entry_counterexample :
    initUBFrame.IsLinearInitFeasible (1 / 2) ![1, 0] ∧
      ∀ δ : ℝ, ¬ initUBFrame.IsLowerFeasible ![1, 0] δ := by
  let aHat : Fin 2 → ℝ := ![1, 0]
  refine ⟨⟨by norm_num, fun e ↦ by fin_cases e <;> norm_num, fun j w hw ↦ ?_,
      fun j ↦ ?_, fun j ↦ ?_⟩, fun δ hlow ↦ ?_⟩
  · rw [Fin.eq_zero j] at hw ⊢
    have hsum : (∑ e : Fin 2, (initUBFrame.vibK2 0 e + initUBFrame.vibK3 0 e)) =
        !![0, 0; 0, 1] := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [initUBFrame]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hsum] at hw
    have hw1 : w 1 = 0 := by
      have := congrFun hw 1
      simpa [Matrix.mulVec, dotProduct] using this
    have hmat : hatStiffTerm (initUBFrame.vibK1 0) 1 aHat -
        initUBFrame.lambdaBar 0 • hatMass1 (initUBFrame.mass1 0) aHat = !![0, 0; 0, -1] := by
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [hatStiffTerm_def, hatMass1_def, initUBFrame, aHat]; norm_num
    rw [hmat]
    simp [dotProduct, Matrix.mulVec, hw1]
  · rw [Fin.eq_zero j]
    have hmat : initUBFrame.linearVibK 0 aHat - (1 / 2 : ℝ) • initUBFrame.vibM 0 aHat =
        !![1 / 2, 0; 0, 0] := by
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [FrameProblem.linearVibK_def, FrameProblem.vibM_def, affineMass_def, initUBFrame,
          aHat]; norm_num
    rw [hmat]
    exact diag_psd_fin2 (by norm_num) (by norm_num)
  · rw [Fin.eq_zero j]
    have hK : initUBFrame.linearStaticK 0 aHat = !![1, 0; 0, 0] := by
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [FrameProblem.linearStaticK_def, initUBFrame, aHat]
    rw [hK]
    refine (exists_disp_compliance_iff_complianceBlock_posSemidef
      (diag_psd_fin2 (by norm_num) (by norm_num))).mp ?_
    refine ⟨![1, 0], ?_, ?_⟩
    · ext i; fin_cases i <;> simp [initUBFrame, Matrix.mulVec, dotProduct]
    · simp [initUBFrame, dotProduct]
  · by_cases hδ : δ = 0
    · subst hδ
      have hst := (hlow.2.1 0).dotProduct_mulVec_nonneg (Sum.elim (fun _ : Fin 1 ↦ 1) ![2, 0])
      rw [star_trivial, FrameProblem.staticBlock_def, dotProduct_complianceBlock_sumElim] at hst
      have hK0 : initUBFrame.staticK 0 (fun e ↦ 0 * aHat e) = 0 := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [FrameProblem.staticK_def, polyStiffness_def]
      rw [hK0, Matrix.zero_mulVec, dotProduct_zero, add_zero] at hst
      simp [initUBFrame, dotProduct] at hst
      linarith
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hlow.1 (Ne.symm hδ)
      have hq := (hlow.2.2 0).dotProduct_mulVec_nonneg ![0, 1]
      rw [star_trivial, FrameProblem.vibK_def, FrameProblem.vibM_def, Matrix.sub_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_polyStiffness_smul, dotProduct_affineMass_smul] at hq
      simp [hatStiffTerm_def, hatMass1_def, initUBFrame, dotProduct, Matrix.mulVec] at hq
      linarith

end InitialUBCounterexample

/-! ### Counterexample 4: Thin-Element Singularity in `\label{th:convergence_up}` -/

section ConvergenceUpperCounterexample

/-- A concrete 2-element, 2-DOF frame with a thin-element bending singularity at `a₀ = 0`:
static compliance enforces `a₁ ≥ 1`, free-vibration enforces `a₀² - a₀ ≥ 0`, so the feasible
set is `({0} ∪ [1, ∞)) × [1, ∞)` with unique global minimizer `![0, 1]`. -/
noncomputable def singularConvFrame :
    FrameProblem (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  len := ![1, 1]
  lenPos e := by fin_cases e <;> norm_num
  density := ![1, 1]
  densityPos e := by fin_cases e <;> norm_num
  cBar := ![1]
  cBarPos _ := by norm_num
  force _ := ![0, 1]
  staticK1 _ e := if e = 1 then Matrix.diagonal ![0, 1] else 0
  staticK1PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  staticK2 _ _ := 0
  staticK2PSD _ _ := Matrix.PosSemidef.zero
  staticK3 _ _ := 0
  staticK3PSD _ _ := Matrix.PosSemidef.zero
  lambdaBar := ![1]
  lambdaBarPos _ := by norm_num
  vibK1 _ e := if e = 1 then Matrix.diagonal ![0, 1] else 0
  vibK1PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  vibK2 _ e := if e = 0 then Matrix.diagonal ![1, 0] else 0
  vibK2PSD _ e := by
    split_ifs
    · exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    · exact Matrix.PosSemidef.zero
  vibK3 _ _ := 0
  vibK3PSD _ _ := Matrix.PosSemidef.zero
  mass0 _ := 0
  mass0PSD _ := Matrix.PosSemidef.zero
  mass1 _ e := if e = 0 then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1]
  mass1PSD _ e := by
    split_ifs <;> exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num

theorem singularConvFrame_sdpFeasible_iff (a : Fin 2 → ℝ) :
    singularConvFrame.IsSdpFeasible a ↔ (a 0 = 0 ∨ 1 ≤ a 0) ∧ 1 ≤ a 1 := by
  rw [FrameProblem.isSdpFeasible_def]
  constructor
  · rintro ⟨ha, hfv, hst⟩
    have hfv0 := (hfv 0).dotProduct_mulVec_nonneg ![1, 0]
    rw [star_trivial] at hfv0
    have hfv_eval : dotProduct ![1, 0]
        ((singularConvFrame.vibK 0 a -
          singularConvFrame.lambdaBar 0 • singularConvFrame.vibM 0 a).mulVec ![1, 0]) =
        a 0 ^ 2 - a 0 := by
      simp [FrameProblem.vibK_def, FrameProblem.vibM_def, polyStiffness_def, affineMass_def,
        singularConvFrame, dotProduct, Matrix.mulVec]
    rw [hfv_eval] at hfv0
    have ha0_cond : a 0 = 0 ∨ 1 ≤ a 0 := by
      rcases eq_or_lt_of_le (ha 0) with h0 | hpos
      · exact Or.inl h0.symm
      · right
        have hfac : a 0 * (a 0 - 1) ≥ 0 := by linarith
        nlinarith
    have hst0 := hst 0
    have ha1 : 1 ≤ a 1 := by
      obtain ⟨u, hu, hcu⟩ := (exists_disp_compliance_iff_complianceBlock_posSemidef
        (singularConvFrame.posSemidef_staticK 0 ha)).mpr hst0
      have hK_eq : singularConvFrame.staticK 0 a = Matrix.diagonal ![0, a 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [FrameProblem.staticK_def, polyStiffness_def,
          singularConvFrame]
      rw [hK_eq] at hu
      have h1 : a 1 * u 1 = 1 := by
        have := congrFun hu 1
        simpa [Matrix.mulVec, dotProduct, singularConvFrame] using this
      have hfu : u 1 ≤ 1 := by
        simpa [singularConvFrame, dotProduct] using hcu
      have ha1_pos : 0 < a 1 := by
        by_contra hle
        have := le_antisymm (not_lt.mp hle) (ha 1)
        rw [this, zero_mul] at h1
        norm_num at h1
      nlinarith
    exact ⟨ha0_cond, ha1⟩
  · rintro ⟨ha0, ha1⟩
    have ha : ∀ e : Fin 2, 0 ≤ a e := fun e ↦ by
      fin_cases e
      · dsimp; rcases ha0 with h0 | h1 <;> linarith
      · dsimp; linarith
    refine ⟨ha, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [Fin.eq_zero j]
      have hmat : singularConvFrame.vibK 0 a -
          singularConvFrame.lambdaBar 0 • singularConvFrame.vibM 0 a =
          Matrix.diagonal ![a 0 ^ 2 - a 0, 0] := by
        ext i k; fin_cases i <;> fin_cases k <;>
          simp [FrameProblem.vibK_def, FrameProblem.vibM_def, polyStiffness_def, affineMass_def,
            singularConvFrame]
      rw [hmat]
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      fin_cases i
      · dsimp
        rcases ha0 with h0 | h1
        · simp [h0]
        · nlinarith
      · norm_num
    · rw [Fin.eq_zero j]
      refine (exists_disp_compliance_iff_complianceBlock_posSemidef
        (singularConvFrame.posSemidef_staticK 0 ha)).mp ?_
      refine ⟨![0, (a 1)⁻¹], ?_, ?_⟩
      · have ha1_ne : a 1 ≠ 0 := by linarith
        ext i; fin_cases i <;>
          simp [FrameProblem.staticK_def, polyStiffness_def, singularConvFrame, Matrix.mulVec,
            dotProduct, ha1_ne]
      · have ha1_inv : (a 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
        simpa [singularConvFrame, dotProduct] using ha1_inv

/-- `singularConvFrame` has unique global minimizer `![0, 1]` (so its global minimizer set is a
singleton and hence convex), with `sdpOptVal = 1`. -/
theorem singularConvFrame_unique_minimizer :
    singularConvFrame.sdpOptVal = 1 ∧
      {a : Fin 2 → ℝ | singularConvFrame.IsSdpFeasible a ∧
        singularConvFrame.weight a = singularConvFrame.sdpOptVal} = {![0, 1]} := by
  have hfeas01 : singularConvFrame.IsSdpFeasible ![0, 1] :=
    (singularConvFrame_sdpFeasible_iff ![0, 1]).mpr ⟨Or.inl rfl, le_rfl⟩
  have hw_ge : ∀ a : Fin 2 → ℝ, singularConvFrame.IsSdpFeasible a →
      1 ≤ singularConvFrame.weight a := fun a ha ↦ by
    obtain ⟨ha0, ha1⟩ := (singularConvFrame_sdpFeasible_iff a).mp ha
    have ha0_nn : 0 ≤ a 0 := by rcases ha0 with h0 | h1 <;> linarith
    have hw_eq : singularConvFrame.weight a = a 0 + a 1 := by
      simp [FrameProblem.weight_def, singularConvFrame]
    linarith
  have hw01 : singularConvFrame.weight ![0, 1] = 1 := by
    simp [FrameProblem.weight_def, singularConvFrame]
  have hsdp_val : singularConvFrame.sdpOptVal = 1 := by
    rw [FrameProblem.sdpOptVal_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨1, ?_⟩ ⟨![0, 1], hfeas01, hw01.symm⟩
      rintro _ ⟨a, ha, rfl⟩; exact hw_ge a ha
    · refine le_csInf ⟨1, ![0, 1], hfeas01, hw01.symm⟩ ?_
      rintro _ ⟨a, ha, rfl⟩; exact hw_ge a ha
  refine ⟨hsdp_val, ?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hsdp_val]
  constructor
  · rintro ⟨hfeas, hw⟩
    obtain ⟨ha0, ha1⟩ := (singularConvFrame_sdpFeasible_iff a).mp hfeas
    have ha0_nn : 0 ≤ a 0 := by rcases ha0 with h0 | h1 <;> linarith
    have hw_eq : singularConvFrame.weight a = a 0 + a 1 := by
      simp [FrameProblem.weight_def, singularConvFrame]
    have ha0_zero : a 0 = 0 := by linarith
    have ha1_one : a 1 = 1 := by linarith
    ext i; fin_cases i <;> simp [ha0_zero, ha1_one]
  · rintro rfl
    exact ⟨hfeas01, hw01⟩

/-- **Counterexample 4**: on `singularConvFrame`, the sequence
`aHat r = ![1 / (r + 2), 1]` converges to the unique minimizer `![0, 1]` and lies in the convex
hull of the two feasible points `![1, 1]` and `![0, 1]` (making each `aHat r` realizable as the
first-order moment projection of a valid measure for every relaxation degree), yet every feasible
lower-level scaling `δ` for `aHat r` satisfies `δ ≥ r + 2` and optimality gap `≥ r + 1 → ∞`. -/
theorem singularConvFrame_gap_diverges :
    let aHat : ℕ → Fin 2 → ℝ := fun r ↦ ![1 / ((r : ℝ) + 2), 1]
    Tendsto aHat atTop (𝓝 ![0, 1]) ∧
    (∀ r : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      aHat r = t • ![1, 1] + (1 - t) • ![0, 1] ∧
      singularConvFrame.IsSdpFeasible ![1, 1] ∧
      singularConvFrame.IsSdpFeasible ![0, 1]) ∧
    (∀ r : ℕ, ∀ δ : ℝ, singularConvFrame.IsLowerFeasible (aHat r) δ →
      (r : ℝ) + 2 ≤ δ ∧
      (r : ℝ) + 1 ≤ (δ - 1) * singularConvFrame.weight (aHat r)) := by
  intro aHat
  refine ⟨?_, fun r ↦ ?_, fun r δ hlow ↦ ?_⟩
  · rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp [aHat]; push_cast; ring
    · simp [aHat]
  · refine ⟨1 / ((r : ℝ) + 2), by positivity, ?_, ?_,
      (singularConvFrame_sdpFeasible_iff ![1, 1]).mpr ⟨Or.inr le_rfl, le_rfl⟩,
      (singularConvFrame_sdpFeasible_iff ![0, 1]).mpr ⟨Or.inl rfl, le_rfl⟩⟩
    · rw [div_lt_one (by positivity)]; linarith
    · ext i; fin_cases i <;> simp [aHat]
  · have ha_nn : ∀ e : Fin 2, 0 ≤ aHat r e := fun e ↦ by
      fin_cases e
      · change 0 ≤ 1 / ((r : ℝ) + 2); positivity
      · change 0 ≤ (1 : ℝ); norm_num
    have hsdp := ((singularConvFrame.bilevel_feasible_iff ha_nn).mpr hlow).2
    obtain ⟨ha0, ha1⟩ := (singularConvFrame_sdpFeasible_iff (fun e ↦ δ * aHat r e)).mp hsdp
    have hδ_pos : 0 < δ := by
      have h1 : 1 ≤ δ * 1 := by simpa [aHat] using ha1
      linarith
    have hδ_ge : (r : ℝ) + 2 ≤ δ := by
      rcases ha0 with h0 | h1
      · exfalso
        have hne : ((r : ℝ) + 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        have hzero : δ * (1 / ((r : ℝ) + 2)) = 0 := by simpa [aHat] using h0
        rcases mul_eq_zero.mp hzero with h | h
        · linarith
        · simp at h; linarith
      · have hmul : 1 ≤ δ * (1 / ((r : ℝ) + 2)) := by simpa [aHat] using h1
        rw [mul_one_div, le_div_iff₀ (by positivity)] at hmul
        linarith
    have hw_ge : 1 ≤ singularConvFrame.weight (aHat r) := by
      have hw_eq : singularConvFrame.weight (aHat r) = 1 / ((r : ℝ) + 2) + 1 := by
        simp [FrameProblem.weight_def, singularConvFrame, aHat]
      have hinv : 0 ≤ 1 / ((r : ℝ) + 2) := by positivity
      linarith
    refine ⟨hδ_ge, ?_⟩
    nlinarith

end ConvergenceUpperCounterexample

/-! ### Counterexample 0: Non-Quasiconvexity of `\label{eq:bilevel-lower}` at `δ = 0` -/

section LowerQuasiconvexCounterexample

/-- **Counterexample 0** (`\label{eq:bilevel-lower}` quasiconvexity on `δ ≥ 0`): on
`disconnectedSampleFrame` with `aHat = ![1]`, both `δ = 0` and `δ = 1` belong to the lower-level
feasible set `{δ | disconnectedSampleFrame.IsLowerFeasible ![1] δ}`, whereas `δ = 1 / 2` does not,
refuting both `Convex ℝ` and `QuasiconvexOn ℝ _ id` on the full `δ ≥ 0` domain. -/
theorem lower_quasiconvex_counterexample :
    disconnectedSampleFrame.IsLowerFeasible ![1] 0 ∧
      disconnectedSampleFrame.IsLowerFeasible ![1] 1 ∧
      ¬ disconnectedSampleFrame.IsLowerFeasible ![1] (1 / 2) ∧
      ¬ Convex ℝ {δ : ℝ | disconnectedSampleFrame.IsLowerFeasible ![1] δ} ∧
      ¬ QuasiconvexOn ℝ {δ : ℝ | disconnectedSampleFrame.IsLowerFeasible ![1] δ} id := by
  have ha : ∀ e : Fin 1, 0 ≤ (![1] : Fin 1 → ℝ) e := fun e ↦ by
    rw [Fin.eq_zero e]; norm_num
  have hscale_eq : ∀ δ : ℝ, (fun e : Fin 1 ↦ δ * (![1] : Fin 1 → ℝ) e) = ![δ] := fun δ ↦ by
    ext e; rw [Fin.eq_zero e]; simp
  have h0 : disconnectedSampleFrame.IsLowerFeasible ![1] 0 := by
    rw [← disconnectedSampleFrame.bilevel_feasible_iff ha, hscale_eq,
      disconnectedSampleFrame_feasible_iff]
    exact ⟨le_rfl, Or.inl rfl⟩
  have h1 : disconnectedSampleFrame.IsLowerFeasible ![1] 1 := by
    rw [← disconnectedSampleFrame.bilevel_feasible_iff ha, hscale_eq,
      disconnectedSampleFrame_feasible_iff]
    exact ⟨zero_le_one, Or.inr le_rfl⟩
  have hhalf : ¬ disconnectedSampleFrame.IsLowerFeasible ![1] (1 / 2) := by
    rw [← disconnectedSampleFrame.bilevel_feasible_iff ha, hscale_eq,
      disconnectedSampleFrame_feasible_iff]
    norm_num
  refine ⟨h0, h1, hhalf, ?_, ?_⟩
  · intro hconv
    have hmem := hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have heq : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
    rw [heq] at hmem
    exact hhalf hmem
  · intro hqc
    have hconv1 := hqc 1
    have h0' : (0 : ℝ) ∈
        {δ : ℝ | disconnectedSampleFrame.IsLowerFeasible ![1] δ} ∩ id ⁻¹' Set.Iic 1 :=
      ⟨h0, by simp⟩
    have h1' : (1 : ℝ) ∈
        {δ : ℝ | disconnectedSampleFrame.IsLowerFeasible ![1] δ} ∩ id ⁻¹' Set.Iic 1 :=
      ⟨h1, by simp⟩
    have hmem := hconv1 h0' h1' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have heq : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
    rw [heq] at hmem
    exact hhalf hmem.1

end LowerQuasiconvexCounterexample

end Papers.arxiv_2405_08894
