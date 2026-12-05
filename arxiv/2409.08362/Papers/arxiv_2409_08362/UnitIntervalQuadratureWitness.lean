module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.GeneralEllipticConvergence

import Mathlib.MeasureTheory.Function.Floor

/-!
# Concrete 1D Variable-Coefficient Quadrature Non-Vacuity Witness

Concrete 1D variable-coefficient elliptic quadrature instantiation on
`unitIntervalOpen = (0, 1)` (`unitVarDiffusion`, `unitVarReaction`, `unitMidpointBilinearForm`),
verifying `IsDiscreteEllipticCoercive`, `IsUniformStrangQuadratureConsistent`,
`HasEllipticQuadratureDiagConsistency`, and `IsDiscreteEllipticConsistent` for cellwise midpoint
quadrature (Section 1.6 and Section 2.2 Remark `\label{gen_ell_conv}`) from
`DeepRitz_FE.tex` (`arXiv:2409.08362v1`).

## Main declarations

- `unitCellMidpoint`, `unitCellMidpoint_mem_Icc`, `unitCellMidpoint_eq_on_cell`,
  `abs_sub_unitCellMidpoint_le`.
- `unitVarDiffusion`, `unitVarReaction`, `unitVarDiffusionMid`, `unitVarReactionMid`,
  `unitMidpointBilinearForm`.
- `isDiscreteEllipticCoercive_unitMidpointBilinearForm`,
  `abs_energyFormH1_sub_unitMidpointBilinearForm_le`,
  `isUniformStrangQuadratureConsistent_unitMidpoint`,
  `hasEllipticQuadratureDiagConsistency_unitMidpoint`, `isDiscreteEllipticConsistent_unitMidpoint`.

## Source correspondence

- Section 1.6 (`\eqref{genEll_quadr_ass}`) and Section 2.2 Remark `\label{gen_ell_conv}`
  (`L1342–L1353`) of `DeepRitz_FE.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal Topology

/-! ### Concrete 1D Variable-Coefficient Midpoint Quadrature Witness -/

section ConcreteQuadratureWitness

/-- Cell midpoint coordinate `(e + 1/2) / (N + 1)` on the uniform partition of `[0, 1]`. -/
noncomputable def unitCellMidpoint (N : ℕ) (t : ℝ) : ℝ :=
  (((min ⌊((N : ℝ) + 1) * t⌋₊ N : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1)

/-- Definitional expansion of `unitCellMidpoint`. -/
lemma unitCellMidpoint_def (N : ℕ) (t : ℝ) :
    unitCellMidpoint N t =
      (((min ⌊((N : ℝ) + 1) * t⌋₊ N : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1) := by rfl

private lemma measurable_unitCellMidpoint (N : ℕ) : Measurable (unitCellMidpoint N) :=
  (measurable_of_countable (fun k : ℕ ↦ (((min k N : ℕ) : ℝ) + 1 / 2) / ((N : ℝ) + 1))).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

/-- Every cell midpoint `unitCellMidpoint N t` lies in `[0, 1]`. -/
theorem unitCellMidpoint_mem_Icc (N : ℕ) (t : ℝ) : unitCellMidpoint N t ∈ Icc (0 : ℝ) 1 := by
  rw [unitCellMidpoint_def, mem_Icc]
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hle : ((min ⌊((N : ℝ) + 1) * t⌋₊ N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.min_le_right _ N
  exact ⟨div_nonneg (by positivity) hM.le, (div_le_one hM).mpr (by linarith)⟩

/-- On each open mesh cell `(x_e, x_{e+1})`, `unitCellMidpoint N` equals `(x_e + x_{e+1}) / 2`. -/
theorem unitCellMidpoint_eq_on_cell (N : ℕ) (e : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Ioo (Real.uniformMeshNode 0 1 (N + 1) e.1)
      (Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1))) :
    unitCellMidpoint N t =
      (Real.uniformMeshNode 0 1 (N + 1) e.1 + Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1)) / 2 := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hxL : Real.uniformMeshNode 0 1 (N + 1) e.1 = (e.1 : ℝ) / ((N : ℝ) + 1) := by
    rw [Real.uniformMeshNode_def, Real.uniformMeshStep_def]; simp [div_eq_mul_inv]
  have hxR : Real.uniformMeshNode 0 1 (N + 1) (e.1 + 1) = ((e.1 : ℝ) + 1) / ((N : ℝ) + 1) := by
    rw [Real.uniformMeshNode_def, Real.uniformMeshStep_def]; simp [Nat.cast_add, div_eq_mul_inv]
  rw [mem_Ioo, hxL, hxR] at ht
  have h1 : (e.1 : ℝ) < t * ((N : ℝ) + 1) := (div_lt_iff₀ hM).mp ht.1
  have h2 : t * ((N : ℝ) + 1) < (e.1 : ℝ) + 1 := (lt_div_iff₀ hM).mp ht.2
  have hfl : ⌊((N : ℝ) + 1) * t⌋₊ = e.1 :=
    (Nat.floor_eq_iff (by nlinarith [Nat.cast_nonneg (α := ℝ) e.1])).mpr
      ⟨by nlinarith, by nlinarith⟩
  rw [unitCellMidpoint_def, hfl, Nat.min_eq_left (Nat.lt_succ_iff.mp e.isLt), hxL, hxR]
  field_simp [hM.ne']; ring

/-- Uniform midpoint approximation error `|t - m_e| \le 1 / (2 (N + 1))` on `(0, 1)`. -/
theorem abs_sub_unitCellMidpoint_le (N : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |t - unitCellMidpoint N t| ≤ 1 / (2 * ((N : ℝ) + 1)) := by
  let M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  have hMt : 0 ≤ M * t := mul_nonneg hM.le ht.1.le
  have hkN : ⌊M * t⌋₊ < N + 1 :=
    (Nat.floor_lt hMt).mpr (by simpa [M] using mul_lt_mul_of_pos_left ht.2 hM)
  have hmin : min ⌊M * t⌋₊ N = ⌊M * t⌋₊ := Nat.min_eq_left (Nat.lt_succ_iff.mp hkN)
  have h1 : (⌊M * t⌋₊ : ℝ) ≤ M * t := Nat.floor_le hMt
  have h2 : M * t ≤ (⌊M * t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one (M * t)).le
  rw [unitCellMidpoint_def, show ((N : ℝ) + 1) * t = M * t from rfl, hmin]
  have hdiff : t - ((⌊M * t⌋₊ : ℝ) + 1 / 2) / M = (M * t - ((⌊M * t⌋₊ : ℝ) + 1 / 2)) / M := by
    field_simp [hM.ne']
  rw [hdiff, abs_div, abs_of_pos hM, div_le_iff₀ hM,
    show (1 / (2 * ((N : ℝ) + 1))) * M = 1 / 2 by dsimp only [M]; field_simp [hM.ne'], abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Smooth variable 1D diffusion `a(x) = (1 + x_0^2) I_1` on `\R^1`. -/
noncomputable def unitVarDiffusion (x : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 + (x 0) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Definitional expansion of `unitVarDiffusion`. -/
lemma unitVarDiffusion_def (x : EuclideanSpace ℝ (Fin 1)) :
    unitVarDiffusion x = (1 + (x 0) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Smooth variable positive 1D reaction `c(x) = 1 + x_0` on `\R^1`. -/
def unitVarReaction (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 + x 0

/-- Definitional expansion of `unitVarReaction`. -/
lemma unitVarReaction_def (x : EuclideanSpace ℝ (Fin 1)) : unitVarReaction x = 1 + x 0 := by rfl

/-- Cellwise midpoint-evaluated 1D diffusion `(1 + m_e^2) I_1`. -/
noncomputable def unitVarDiffusionMid (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  (1 + (unitCellMidpoint N (x 0)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Definitional expansion of `unitVarDiffusionMid`. -/
lemma unitVarDiffusionMid_def (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    unitVarDiffusionMid N x =
      (1 + (unitCellMidpoint N (x 0)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Cellwise midpoint-evaluated 1D reaction `1 + m_e`. -/
noncomputable def unitVarReactionMid (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + unitCellMidpoint N (x 0)

/-- Definitional expansion of `unitVarReactionMid`. -/
lemma unitVarReactionMid_def (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    unitVarReactionMid N x = 1 + unitCellMidpoint N (x 0) := by rfl

private lemma uniformlyEllipticOn_unitVarDiffusion :
    TauCeti.PDE.UniformlyEllipticOn
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) unitVarDiffusion 1 2 :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))
    (fun x ↦ 1 + (x 0) ^ 2) one_pos (by norm_num) fun {x} hx ↦ by
      have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
      exact ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [hx'.1, hx'.2]⟩

private lemma uniformlyEllipticOn_unitVarDiffusionMid (N : ℕ) :
    TauCeti.PDE.UniformlyEllipticOn
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) (unitVarDiffusionMid N) 1 2 :=
  TauCeti.PDE.uniformlyEllipticOn_smul_one (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))
    (fun x ↦ 1 + (unitCellMidpoint N (x 0)) ^ 2) one_pos (by norm_num) fun {x} _ ↦ by
      have hm := unitCellMidpoint_mem_Icc N (x 0)
      exact ⟨by nlinarith [sq_nonneg (unitCellMidpoint N (x 0))], by nlinarith [hm.1, hm.2]⟩

private lemma aestronglyMeasurable_unitVarDiffusion :
    AEStronglyMeasurable unitVarDiffusion
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  (((continuous_const.add ((PiLp.continuous_apply 2 _ (0 : Fin 1)).pow 2)).measurable
    |>.stronglyMeasurable).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).aestronglyMeasurable

private lemma aestronglyMeasurable_unitVarDiffusionMid (N : ℕ) :
    AEStronglyMeasurable (unitVarDiffusionMid N)
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  (((measurable_const.add (((measurable_unitCellMidpoint N).comp
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable).pow_const 2)).stronglyMeasurable).smul_const
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).aestronglyMeasurable

private lemma aestronglyMeasurable_unitVarReaction :
    AEStronglyMeasurable unitVarReaction
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  ((continuous_const.add (PiLp.continuous_apply 2 _ (0 : Fin 1))).measurable).aestronglyMeasurable

private lemma aestronglyMeasurable_unitVarReactionMid (N : ℕ) :
    AEStronglyMeasurable (unitVarReactionMid N)
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  (measurable_const.add ((measurable_unitCellMidpoint N).comp
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable)).aestronglyMeasurable

private lemma memLp_unitVarCoeff :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (unitVarDiffusion x)
      ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x) (unitVarReaction x)) ⊤
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := unitIntervalOpen)
    (b := (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) (Lam := 2) (beta := 0)
    (gamma := 2) (by norm_num) aestronglyMeasurable_unitVarDiffusion aestronglyMeasurable_const
    aestronglyMeasurable_unitVarReaction
    (fun _ hx eta xi ↦ uniformlyEllipticOn_unitVarDiffusion.upper_bound hx eta xi)
    (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) fun x hx ↦ by
      have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
      rw [unitVarReaction_def, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx'.1])]
      linarith [hx'.2]

private lemma memLp_unitVarCoeffMid (N : ℕ) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (unitVarDiffusionMid N x)
      ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x) (unitVarReactionMid N x)) ⊤
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := unitIntervalOpen)
    (b := (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) (Lam := 2) (beta := 0)
    (gamma := 2) (by norm_num) (aestronglyMeasurable_unitVarDiffusionMid N)
    aestronglyMeasurable_const (aestronglyMeasurable_unitVarReactionMid N)
    (fun _ hx eta xi ↦ (uniformlyEllipticOn_unitVarDiffusionMid N).upper_bound hx eta xi)
    (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero]) fun x _ ↦ by
      have hm := unitCellMidpoint_mem_Icc N (x 0)
      rw [unitVarReactionMid_def, Real.norm_eq_abs, abs_of_nonneg (by linarith [hm.1])]
      linarith [hm.2]

/-- Discrete bilinear form `B_h` on `W^{1,2}(0, 1)` induced by cellwise midpoint quadrature. -/
noncomputable def unitMidpointBilinearForm (N : ℕ) :
    TauCeti.W1p volume unitIntervalOpen 2 →ₗ[ℝ] TauCeti.W1p volume unitIntervalOpen 2 →ₗ[ℝ] ℝ :=
  energyFormH1LM (memLp_unitVarCoeffMid N)

/-- Evaluation of `unitMidpointBilinearForm`. -/
@[simp]
theorem unitMidpointBilinearForm_apply (N : ℕ) (u v : TauCeti.W1p volume unitIntervalOpen 2) :
    unitMidpointBilinearForm N u v =
      TauCeti.PDE.energyFormH1 (unitVarDiffusionMid N) 0 (unitVarReactionMid N) u v :=
  energyFormH1LM_apply (memLp_unitVarCoeffMid N) u v

/-- Uniform discrete `H^1(0, 1)` coercivity with `\tilde{\alpha} = 1 / 2` on
`unitIntervalLagrangeFE N`. -/
theorem isDiscreteEllipticCoercive_unitMidpointBilinearForm (N : ℕ) :
    IsDiscreteEllipticCoercive isBounded_unitIntervalOpen (unitIntervalLagrangeFE N)
      (hasLipschitzBasisOn_unitIntervalLagrangeFE N) (unitMidpointBilinearForm N) (1 / 2) := by
  rw [isDiscreteEllipticCoercive_iff]
  refine ⟨by norm_num, fun v _ ↦ ?_⟩
  rw [unitMidpointBilinearForm_apply]
  have hlow :=
    TauCeti.PDE.UniformlyEllipticOn.min_mul_norm_sq_le_energyFormH1_self_of_mass_lower_bound
      (b := (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
      (uniformlyEllipticOn_unitVarDiffusionMid N) (aestronglyMeasurable_unitVarDiffusionMid N)
      aestronglyMeasurable_const (aestronglyMeasurable_unitVarReactionMid N)
      (beta := 0) (gamma := 2) (delta := 1) (fun _ _ ↦ by rw [Pi.zero_apply, norm_zero])
      (fun x _ ↦ by
        have hm := unitCellMidpoint_mem_Icc N (x 0)
        rw [unitVarReactionMid_def, Real.norm_eq_abs, abs_of_nonneg (by linarith [hm.1])]
        linarith [hm.2])
      (fun x _ ↦ by linarith [(unitCellMidpoint_mem_Icc N (x 0)).1, unitVarReactionMid_def N x]) v
  rwa [show min ((1 : ℝ) / 2) (1 - 0 ^ 2 / (2 * 1)) = 1 / 2 by norm_num] at hlow

/-- Quantitative `O(h)` midpoint-quadrature error estimate on `W^{1,2}(0, 1)`. -/
theorem abs_energyFormH1_sub_unitMidpointBilinearForm_le (N : ℕ)
    (u w : TauCeti.W1p volume unitIntervalOpen 2) :
    |TauCeti.PDE.energyFormH1 unitVarDiffusion 0 unitVarReaction u w -
        unitMidpointBilinearForm N u w| ≤
      (3 / (2 * ((N : ℝ) + 1))) * (‖u‖ * ‖w‖) := by
  rw [unitMidpointBilinearForm_apply,
    ← TauCeti.PDE.energyFormH1_sub memLp_unitVarCoeff (memLp_unitVarCoeffMid N) u w]
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hbound := TauCeti.PDE.norm_energyFormH1_le_of_bounds
    (mu := volume) (Omega := unitIntervalOpen)
    (a := unitVarDiffusion - unitVarDiffusionMid N)
    (b := (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) - 0)
    (c := unitVarReaction - unitVarReactionMid N)
    (Lam := 1 / ((N : ℝ) + 1)) (beta := 0) (gamma := 1 / (2 * ((N : ℝ) + 1))) (by positivity)
    (by
      filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx eta xi
      have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
      have hm := unitCellMidpoint_mem_Icc N (x 0)
      have hmid := abs_sub_unitCellMidpoint_le N hx'
      have hscal : |(x 0) ^ 2 - (unitCellMidpoint N (x 0)) ^ 2| ≤ 1 / ((N : ℝ) + 1) := by
        calc |(x 0) ^ 2 - (unitCellMidpoint N (x 0)) ^ 2|
            = |x 0 + unitCellMidpoint N (x 0)| * |x 0 - unitCellMidpoint N (x 0)| := by
              rw [← abs_mul]; congr 1; ring
          _ ≤ 2 * (1 / (2 * ((N : ℝ) + 1))) :=
              mul_le_mul (abs_le.mpr ⟨by linarith [hx'.1, hm.1], by linarith [hx'.2, hm.2]⟩)
                hmid (abs_nonneg _) (by norm_num)
          _ = 1 / ((N : ℝ) + 1) := by field_simp [hM.ne']
      have hmat : (unitVarDiffusion - unitVarDiffusionMid N) x =
          ((x 0) ^ 2 - (unitCellMidpoint N (x 0)) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; simp [unitVarDiffusion_def, unitVarDiffusionMid_def]; ring
      rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
      have hdot : |dotProduct eta.ofLp xi.ofLp| ≤ ‖eta‖ * ‖xi‖ := by
        rw [dotProduct, Fin.sum_univ_one]
        have he : ‖eta‖ = |eta 0| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
            Real.sqrt_sq_eq_abs]
        have hx1 : ‖xi‖ = |xi 0| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
            Real.sqrt_sq_eq_abs]
        rw [he, hx1, ← abs_mul]
      exact (mul_le_mul hscal hdot (abs_nonneg _) (by positivity)).trans_eq (by ring))
    (Filter.Eventually.of_forall fun _ ↦ by simp)
    (by
      filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx
      simpa [unitVarReaction_def, unitVarReactionMid_def, Real.norm_eq_abs] using
        abs_sub_unitCellMidpoint_le N hx)
    u w
  rw [Real.norm_eq_abs] at hbound
  exact hbound.trans_eq (by field_simp [hM.ne']; ring)

/-- Concrete 1D uniform Strang quadrature consistency with `O(h)` rate
`\eta_\ell = 3 / (2 ((\ell + 1) + 1))` on `unitIntervalLagrangeFE (\ell + 1)`. -/
theorem isUniformStrangQuadratureConsistent_unitMidpoint :
    IsUniformStrangQuadratureConsistent isBounded_unitIntervalOpen
      (fun ℓ ↦ unitIntervalLagrangeFE (ℓ + 1))
      (fun ℓ ↦ hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
      unitVarDiffusion unitVarReaction (fun ℓ ↦ unitMidpointBilinearForm (ℓ + 1))
      (fun ℓ ↦ 3 / (2 * (((ℓ + 1 : ℕ) : ℝ) + 1))) := by
  rw [isUniformStrangQuadratureConsistent_iff]
  refine ⟨?_, fun ℓ u _ w _ ↦ ?_⟩
  · have hsub : Filter.Tendsto (fun ℓ : ℕ ↦ (3 / 2 : ℝ) * (1 / (((ℓ + 1 : ℕ) : ℝ) + 1)))
        Filter.atTop (𝓝 ((3 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
    rw [mul_zero] at hsub
    exact hsub.congr fun ℓ ↦ by
      have hpos : (((ℓ + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
  · exact (abs_energyFormH1_sub_unitMidpointBilinearForm_le (ℓ + 1) u w).trans_eq (by ring)

/-- Remark `\label{gen_ell_conv}` diagonal quadrature consistency (`L1348`) for 1D midpoint
quadrature. -/
theorem hasEllipticQuadratureDiagConsistency_unitMidpoint :
    HasEllipticQuadratureDiagConsistency isBounded_unitIntervalOpen
      (fun ℓ ↦ unitIntervalLagrangeFE (ℓ + 1))
      (fun ℓ ↦ hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
      unitVarDiffusion unitVarReaction (fun ℓ ↦ unitMidpointBilinearForm (ℓ + 1)) :=
  isUniformStrangQuadratureConsistent_unitMidpoint
    |>.isUniformDiagQuadratureConsistent
    |>.hasEllipticQuadratureDiagConsistency

/-- Section 1.6 `IsDiscreteEllipticConsistent` (`\eqref{genEll_quadr_ass}`, second line) for 1D
midpoint quadrature along any bounded-interpolant function `g`. -/
theorem isDiscreteEllipticConsistent_unitMidpoint
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} {M : ℝ}
    (hg : ∀ ℓ, ‖(unitIntervalLagrangeFE (ℓ + 1)).interpW1p isBounded_unitIntervalOpen
      (hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1)) g‖ ≤ M) :
    ∃ hcoeff, IsDiscreteEllipticConsistent isBounded_unitIntervalOpen
      (fun ℓ ↦ unitIntervalLagrangeFE (ℓ + 1))
      (fun ℓ ↦ hasLipschitzBasisOn_unitIntervalLagrangeFE (ℓ + 1))
      (energyFormH1LM (a := unitVarDiffusion) (c := unitVarReaction) hcoeff)
      (fun ℓ ↦ unitMidpointBilinearForm (ℓ + 1)) g :=
  ⟨memLp_unitVarCoeff,
    isUniformStrangQuadratureConsistent_unitMidpoint.isDiscreteEllipticConsistent
      memLp_unitVarCoeff hg⟩

end ConcreteQuadratureWitness

end Papers.arxiv_2409_08362
