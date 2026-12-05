module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Ivan Angulo Olivares, Burak Kocuk,
   Diego Moran Ramirez, "Generator Subadditive Functions for Mixed-Integer Programs",
   arXiv:2410.21467, https://arxiv.org/abs/2410.21467, DOI:
   https://doi.org/10.1007/s11590-025-02211-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21467.LagrangianAndGenerators
public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Numerical Second-Order Cone Mixed-Integer Illustration (Section 4.1)

Formalization of Section 4.1 (`main.tex:1253-1337` and
`figure.tex`, `arXiv:2410.21467`): 3D Lorentz-cone MIP data and RHS
sets, conic duals and integer hull at `b = 5`, generator `exampleGenFun10445` across all five
regimes with errata counterexamples, and continuous relaxation `exampleRelaxedGenFun10445`.
-/

public section
namespace Papers.arxiv_2410_21467
open Matrix

section ProblemData
/-- The 3-dimensional Lorentz second-order cone `{(x, y) ∈ ℝ × ℝ² | ‖y‖₂ ≤ x}`. -/
noncomputable def lorentzCone2 : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
  ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))
@[simp, grind =] lemma mem_lorentzCone2_iff {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))} :
    z ∈ lorentzCone2 ↔ ‖z.snd‖ ≤ z.fst := by rfl
private noncomputable def splitLorentz3CLM :
    EuclideanSpace ℝ (Fin (1 + 2)) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun z := WithLp.toLp 2 (z.ofLp (Fin.castAdd 2 0),
    toEucl fun j : Fin 2 ↦ z.ofLp (Fin.natAdd 1 j))
  map_add' _ _ := (WithLp.equiv 2 _).injective (Prod.ext rfl (by ext j; rfl))
  map_smul' _ _ := (WithLp.equiv 2 _).injective (Prod.ext rfl (by ext j; rfl))
  cont := (WithLp.homeomorphProd 2 _ _).symm.continuous.comp <|
    (PiLp.continuous_apply 2 _ (Fin.castAdd 2 0)).prodMk <|
      (PiLp.homeomorph 2 _).symm.continuous.comp <| continuous_pi fun j ↦
        PiLp.continuous_apply 2 _ (Fin.natAdd 1 j)

/-- The 3-dimensional Lorentz cone realized in `EuclideanSpace ℝ (Fin (1 + 2))`. -/
noncomputable def exampleCone : ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + 2))) :=
  lorentzCone2.comap splitLorentz3CLM

@[simp, grind =] lemma joinEucl_mem_exampleCone_iff {x : Fin 1 → ℝ} {y : Fin 2 → ℝ} :
    joinEucl x y ∈ exampleCone ↔ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ x 0 := by
  change splitLorentz3CLM (joinEucl x y) ∈ lorentzCone2 ↔ _
  have hfst : (splitLorentz3CLM (joinEucl x y)).fst = x 0 := Fin.append_left x y 0
  have hsnd : (splitLorentz3CLM (joinEucl x y)).snd = toEucl y := by
    ext j; exact Fin.append_right x y j
  rw [mem_lorentzCone2_iff, hfst, hsnd, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Integer constraint matrix `A = [4]` in `\label{eq:illustrationConicMIP}`. -/
def exampleA : Matrix (Fin 1) (Fin 1) ℝ := !![4]
/-- Continuous constraint matrix `G = [1  0]` in `\label{eq:illustrationConicMIP}`. -/
def exampleG : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
/-- Right-hand side vector `b = [5]` in `\label{eq:illustrationConicMIP}`. -/
def exampleB : Fin 1 → ℝ := ![5]
/-- Integer objective vector `c = [1]` in `\label{eq:illustrationConicMIP}`. -/
def exampleC : Fin 1 → ℝ := ![1]
/-- Continuous objective vector `d = [1, 1]` in `\label{eq:illustrationConicMIP}`. -/
def exampleD : Fin 2 → ℝ := ![1, 1]
/-- Mixed-integer Lorentz-cone submonoid `L³ ∩ (ℤ × ℝ²)` in Section 4.1. -/
noncomputable def exampleMonoid : AddSubmonoid ((Fin 1 → ℤ) × (Fin 2 → ℝ)) :=
  conicMixedIntMonoid exampleCone
@[simp, grind =] lemma mem_exampleMonoid_iff {p : (Fin 1 → ℤ) × (Fin 2 → ℝ)} :
    p ∈ exampleMonoid ↔ Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) ≤ (p.1 0 : ℝ) := by
  rw [exampleMonoid, mem_conicMixedIntMonoid_iff, joinEucl_mem_exampleCone_iff, intVec_apply]
private lemma constraintMap_example_apply (p : (Fin 1 → ℤ) × (Fin 2 → ℝ)) :
    constraintMap exampleA exampleG p 0 = 4 * (p.1 0 : ℝ) + p.2 0 := by
  simp [constraintMap_def, exampleA, exampleG, dotProduct, Fin.sum_univ_two]
private lemma primalObj_example_apply (p : (Fin 1 → ℤ) × (Fin 2 → ℝ)) :
    primalObj exampleC exampleD p = (p.1 0 : ℝ) + p.2 0 + p.2 1 := by
  simp [primalObj_def, exampleC, exampleD, dotProduct, Fin.sum_univ_two]; ring
private lemma lorentz_real_bounds {x y₁ y₂ : ℝ} (h : Real.sqrt (y₁ ^ 2 + y₂ ^ 2) ≤ x) :
    0 ≤ x ∧ y₁ ^ 2 + y₂ ^ 2 ≤ x ^ 2 ∧ -x ≤ y₁ ∧ y₁ ≤ x := by
  obtain ⟨hx0, hsq⟩ := Real.sqrt_le_iff.mp h
  have habs : |y₁| ≤ x := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith [sq_nonneg y₂]⟩
  rw [abs_le] at habs; exact ⟨hx0, hsq, habs.1, habs.2⟩
private lemma lorentz_zero_coords {y₁ y₂ : ℝ} (h : Real.sqrt (y₁ ^ 2 + y₂ ^ 2) ≤ (0 : ℝ)) :
    y₁ = 0 ∧ y₂ = 0 := by
  obtain ⟨_, hsq, _, _⟩ := lorentz_real_bounds h
  exact ⟨sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg y₂]) (sq_nonneg y₁)),
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg y₁]) (sq_nonneg y₂))⟩

/-- The primal feasible region of `\label{eq:illustrationConicMIP}` is `{(![1], ![1, 0])}`. -/
theorem exampleFeasibleSet_eq_singleton :
    primalFeasible exampleA exampleG exampleB exampleMonoid = {(![1], ![1, 0])} := by
  ext ⟨x, y⟩
  simp only [mem_primalFeasible_iff, mem_exampleMonoid_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨hcone, heq⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
  · have heq0 : 4 * (x 0 : ℝ) + y 0 = 5 := by
      simpa [constraintMap_example_apply, exampleB] using congrFun heq 0
    obtain ⟨_, hsq, hy_lo, hy_hi⟩ := lorentz_real_bounds hcone
    have hx_le : x 0 ≤ 1 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (x 0 : ℝ) < 2))
    have hx1 : x 0 = 1 := le_antisymm hx_le (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (x 0 : ℝ)))
    have hxr : (x 0 : ℝ) = 1 := by exact_mod_cast hx1
    have hy0 : y 0 = 1 := by linarith
    have hy1 : y 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg (y 1)))
    exact ⟨funext fun i ↦ by fin_cases i; exact hx1,
      funext fun j ↦ by fin_cases j <;> simp [hy0, hy1]⟩
  · subst hx hy; exact ⟨by norm_num, funext fun i ↦ by
      fin_cases i; norm_num [constraintMap_example_apply, exampleB]⟩

/-- The unique primal feasible point `(![1], ![1, 0])` gives `primalOptVal = 2`. -/
theorem example_optimal_value :
    primalObj exampleC exampleD (![1], ![1, 0]) = 2 ∧
      primalOptVal exampleA exampleG exampleB exampleC exampleD exampleMonoid = (2 : EReal) := by
  have hobj : primalObj exampleC exampleD (![1], ![1, 0]) = 2 := by
    rw [primalObj_example_apply]; norm_num
  refine ⟨hobj, ?_⟩
  rw [primalOptVal_def, exampleFeasibleSet_eq_singleton, Set.image_singleton, hobj, sInf_singleton]
  exact_mod_cast rfl

/-- Characterization `Ω = {0} ∪ [3, 5] ∪ [6, ∞)` (`main.tex:1261`). -/
theorem example_omegaEq_iff (ω : Fin 1 → ℝ) :
    ω ∈ OmegaEq exampleA exampleG exampleMonoid ↔
      ω 0 = 0 ∨ (3 ≤ ω 0 ∧ ω 0 ≤ 5) ∨ 6 ≤ ω 0 := by
  rw [mem_OmegaEq_iff]; refine ⟨fun ⟨⟨x, y⟩, hcone, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_exampleMonoid_iff] at hcone
    have hw : 4 * (x 0 : ℝ) + y 0 = ω 0 := by
      simpa [constraintMap_example_apply] using congrFun heq 0
    obtain ⟨hx0_r, _, hy_lo, hy_hi⟩ := lorentz_real_bounds hcone
    have hx0 : 0 ≤ x 0 := by exact_mod_cast hx0_r
    rcases (by omega : x 0 = 0 ∨ x 0 = 1 ∨ 2 ≤ x 0) with hx | hx | hx
    · obtain ⟨hy0, _⟩ := lorentz_zero_coords (by simpa [hx] using hcone)
      exact Or.inl (by simp [← hw, hx, hy0])
    · have hxr : (x 0 : ℝ) = 1 := by exact_mod_cast hx
      exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · have hxr : (2 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hx
      exact Or.inr (Or.inr (by linarith))
  · rcases h with h0 | ⟨h3, h5⟩ | h6
    · exact ⟨(0, 0), exampleMonoid.zero_mem, funext fun i ↦ by fin_cases i; simp [h0]⟩
    · refine ⟨(![1], ![ω 0 - 4, 0]), ?_, funext fun i ↦ by
        fin_cases i; simp [constraintMap_example_apply]⟩
      rw [mem_exampleMonoid_iff]; refine Real.sqrt_le_iff.mpr ⟨by simp, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one]; nlinarith
    · let k : ℤ := ⌊ω 0 / 3⌋; have hk2 : (2 : ℤ) ≤ k := Int.le_floor.mpr (by linarith)
      have hkr2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk_hi : (k : ℝ) ≤ ω 0 / 3 := Int.floor_le (ω 0 / 3)
      have hk_lo : ω 0 / 3 - 1 < (k : ℝ) := Int.sub_one_lt_floor (ω 0 / 3)
      refine ⟨(![k], ![ω 0 - 4 * (k : ℝ), 0]), ?_, funext fun i ↦ by
        fin_cases i; simp [constraintMap_example_apply]⟩
      rw [mem_exampleMonoid_iff]; exact Real.sqrt_le_iff.mpr ⟨by simp; omega, by simp; nlinarith⟩

/-- Characterization `Ω^≤ = ℝ_+` (`main.tex:1261-1262`). -/
theorem example_omegaLe_iff (ω : Fin 1 → ℝ) :
    ω ∈ OmegaLe exampleA exampleG exampleMonoid ↔ 0 ≤ ω 0 := by
  rw [mem_OmegaLe_iff]
  refine ⟨fun ⟨⟨x, y⟩, hcone, hle⟩ ↦ ?_, fun hω ↦ ⟨0, exampleMonoid.zero_mem, fun i ↦ ?_⟩⟩
  · obtain ⟨hx0, _, hy_lo, _⟩ := lorentz_real_bounds (mem_exampleMonoid_iff.mp hcone)
    have h0 := hle 0; rw [constraintMap_example_apply] at h0; linarith
  · fin_cases i; simpa using hω
end ProblemData

section DualAndHull
/-- Multiplier `α = -1` is feasible for the continuous relaxation's conic dual (`main.tex:1266`). -/
theorem example_contDual_feasible_neg_one :
    WithLp.toLp 2 ((1 : ℝ) - 4 * (-1), !₂[(1 : ℝ) - (-1), 1]) ∈ lorentzCone2 := by
  rw [mem_lorentzCone2_iff, PiLp.norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; norm_num

/-- Unit-disk slice `{1} × D` generating `exampleMonoid` (`main.tex:1282`). -/
def exampleDiskGenSet : Set ((Fin 1 → ℤ) × (Fin 2 → ℝ)) :=
  { p | p.1 = ![1] ∧ p.2 0 ^ 2 + p.2 1 ^ 2 ≤ 1 }
@[simp, grind =] lemma mem_exampleDiskGenSet_iff {p : (Fin 1 → ℤ) × (Fin 2 → ℝ)} :
    p ∈ exampleDiskGenSet ↔ p.1 = ![1] ∧ p.2 0 ^ 2 + p.2 1 ^ 2 ≤ 1 := by rfl

/-- Every point `(x, y) ∈ exampleMonoid` is `0` or `(x 0).toNat` copies of a point in
`exampleDiskGenSet` (`main.tex:1282`). -/
theorem example_disk_generates_lorentz {p : (Fin 1 → ℤ) × (Fin 2 → ℝ)} (hp : p ∈ exampleMonoid) :
    p = 0 ∨ (0 < p.1 0 ∧ (![1], (p.1 0 : ℝ)⁻¹ • p.2) ∈ exampleDiskGenSet ∧
      (p.1 0).toNat • (![1], (p.1 0 : ℝ)⁻¹ • p.2) = p) := by
  rw [mem_exampleMonoid_iff] at hp; obtain ⟨hx0_r, hsq, _, _⟩ := lorentz_real_bounds hp
  have hx0 : 0 ≤ p.1 0 := by exact_mod_cast hx0_r
  rcases eq_or_lt_of_le hx0 with hx_zero | hx_pos
  · obtain ⟨hy0, hy1⟩ := lorentz_zero_coords (by simpa [← hx_zero] using hp)
    exact Or.inl (Prod.ext (funext fun i ↦ by fin_cases i; exact hx_zero.symm)
      (funext fun j ↦ by fin_cases j <;> simp [hy0, hy1]))
  · right; have hxr_pos : (0 : ℝ) < (p.1 0 : ℝ) := Int.cast_pos.mpr hx_pos
    have htoNat_int : ((p.1 0).toNat : ℤ) = p.1 0 := Int.toNat_of_nonneg hx0
    have htoNat_real : ((p.1 0).toNat : ℝ) = (p.1 0 : ℝ) := by exact_mod_cast htoNat_int
    refine ⟨hx_pos, ?_, Prod.ext (funext fun i ↦ by fin_cases i; simp [htoNat_int])
      (funext fun j ↦ by fin_cases j <;>
        simp [← Nat.cast_smul_eq_nsmul ℝ, htoNat_real, mul_inv_cancel_left₀ hxr_pos.ne'])⟩
    rw [mem_exampleDiskGenSet_iff]; refine ⟨rfl, ?_⟩; simp only [Pi.smul_apply, smul_eq_mul]
    rwa [show ((p.1 0 : ℝ)⁻¹ * p.2 0) ^ 2 + ((p.1 0 : ℝ)⁻¹ * p.2 1) ^ 2 =
      (p.2 0 ^ 2 + p.2 1 ^ 2) / (p.1 0 : ℝ) ^ 2 by ring, div_le_one (sq_pos_of_pos hxr_pos)]

/-- `{1} × D` (`exampleDiskGenSet`) is an integral generating set of `exampleMonoid`. -/
theorem isIntegralGeneratingSet_exampleDiskGenSet :
    IsIntegralGeneratingSet exampleMonoid exampleDiskGenSet := by
  rw [isIntegralGeneratingSet_iff]
  have hsub : exampleDiskGenSet ⊆ exampleMonoid := fun p hp ↦ by
    obtain ⟨hx1, hdisk⟩ := mem_exampleDiskGenSet_iff.mp hp
    rw [SetLike.mem_coe, mem_exampleMonoid_iff, hx1]; simpa using Real.sqrt_le_one.mpr hdisk
  refine ⟨hsub, le_antisymm (AddSubmonoid.closure_le.mpr hsub) fun p hp ↦ ?_⟩
  rcases example_disk_generates_lorentz hp with rfl | ⟨_, hmem, hnsmul⟩
  · exact (AddSubmonoid.closure exampleDiskGenSet).zero_mem
  · exact hnsmul ▸ nsmul_mem (AddSubmonoid.subset_closure hmem) _

/-- Integer-hull conic representation `conv(M^≤(5)) = {(x, y) ∈ L³ | x ≤ 1}` (`main.tex:1292`). -/
theorem example_convexHull_sliceLe_five :
    convexHull ℝ (embedPoint '' sliceLe exampleA exampleG exampleMonoid exampleB) =
      { z : (Fin 1 → ℝ) × (Fin 2 → ℝ) | joinEucl z.1 z.2 ∈ exampleCone ∧ z.1 0 ≤ 1 } := by
  let S := embedPoint '' sliceLe exampleA exampleG exampleMonoid exampleB
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨⟨x, y⟩, ⟨hcone, hle⟩, rfl⟩; rw [mem_exampleMonoid_iff] at hcone; dsimp only at hcone
    obtain ⟨_, _, hy_lo, _⟩ := lorentz_real_bounds hcone
    have h5 : 4 * (x 0 : ℝ) + y 0 ≤ 5 := by
      simpa [constraintMap_example_apply, exampleB] using hle 0
    have hx_le : x 0 ≤ 1 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (x 0 : ℝ) < 2))
    rw [Set.mem_ofPred_eq, embedPoint_apply]; dsimp only
    exact ⟨by rwa [joinEucl_mem_exampleCone_iff, intVec_apply],
      by rw [intVec_apply]; exact_mod_cast hx_le⟩
  · rintro z₁ ⟨hz₁K, hz₁_le⟩ z₂ ⟨hz₂K, hz₂_le⟩ a b ha hb hab
    refine ⟨?_, by simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; nlinarith⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    rw [joinEucl_add, joinEucl_smul, joinEucl_smul]; exact exampleCone.convex hz₁K hz₂K ha hb hab
  · rintro ⟨x, y⟩ ⟨hcone, hx1⟩; dsimp only at hcone hx1; rw [joinEucl_mem_exampleCone_iff] at hcone
    obtain ⟨hx0, hsq, _, _⟩ := lorentz_real_bounds hcone
    have hp0 : ((0 : Fin 1 → ℤ), (0 : Fin 2 → ℝ)) ∈
        sliceLe exampleA exampleG exampleMonoid exampleB :=
      ⟨exampleMonoid.zero_mem, fun i ↦ by fin_cases i; simp [exampleB]⟩
    let p₁ : (Fin 1 → ℤ) × (Fin 2 → ℝ) := (![1], (x 0)⁻¹ • y)
    have hdisk1 : ((x 0)⁻¹ * y 0) ^ 2 + ((x 0)⁻¹ * y 1) ^ 2 ≤ 1 := by
      rcases eq_or_lt_of_le hx0 with hx_z | hx_pos
      · simp [← hx_z]
      · rwa [show ((x 0)⁻¹ * y 0) ^ 2 + ((x 0)⁻¹ * y 1) ^ 2 = (y 0 ^ 2 + y 1 ^ 2) / x 0 ^ 2
          by ring, div_le_one (sq_pos_of_pos hx_pos)]
    have hp1 : p₁ ∈ sliceLe exampleA exampleG exampleMonoid exampleB := by
      refine ⟨by rw [mem_exampleMonoid_iff]; simpa [p₁] using Real.sqrt_le_one.mpr hdisk1,
        fun i ↦ ?_⟩
      fin_cases i; change constraintMap exampleA exampleG p₁ 0 ≤ exampleB 0
      rw [constraintMap_example_apply]; dsimp [p₁, exampleB]
      nlinarith [sq_nonneg ((x 0)⁻¹ * y 1)]
    have hcomb : (x, y) = (1 - x 0) • embedPoint (0, 0) + x 0 • embedPoint p₁ := by
      ext i
      · fin_cases i; simp [p₁]
      · rcases eq_or_lt_of_le hx0 with hx_z | hx_pos
        · obtain ⟨hy0, hy1⟩ := lorentz_zero_coords (by simpa [← hx_z] using hcone)
          fin_cases i <;> simp [p₁, ← hx_z, hy0, hy1]
        · fin_cases i <;> simp [p₁, mul_inv_cancel_left₀ hx_pos.ne']
    rw [hcomb]; exact (convex_convexHull ℝ S) (subset_convexHull ℝ S ⟨(0, 0), hp0, rfl⟩)
      (subset_convexHull ℝ S ⟨p₁, hp1, rfl⟩) (by linarith) hx0 (by ring)

/-- Dual feasibility for the bounded conic LP (`main.tex:1298-1306`). -/
def exampleBoundedDualFeasible (α β : ℝ) : Prop :=
  0 ≤ β ∧ WithLp.toLp 2 (1 - (4 * α - β), !₂[1 - α, 1]) ∈ lorentzCone2
@[simp, grind =] lemma exampleBoundedDualFeasible_iff {α β : ℝ} :
    exampleBoundedDualFeasible α β ↔
      0 ≤ β ∧ WithLp.toLp 2 (1 - (4 * α - β), !₂[1 - α, 1]) ∈ lorentzCone2 := by rfl
private lemma exampleBoundedDualFeasible_iff_ineq {α β : ℝ} :
    exampleBoundedDualFeasible α β ↔ 0 ≤ β ∧ Real.sqrt ((1 - α) ^ 2 + 1) ≤ 1 - 4 * α + β := by
  rw [exampleBoundedDualFeasible_iff, mem_lorentzCone2_iff, PiLp.norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, one_pow]
  exact and_congr_right fun _ ↦ by rw [show 1 - (4 * α - β) = 1 - 4 * α + β by ring]

/-- Strict upper bound `5 α - β < 2` for every dual-feasible `(α, β)` (`main.tex:1298-1308`). -/
theorem example_bounded_conicDual_lt_two {α β : ℝ} (h : exampleBoundedDualFeasible α β) :
    5 * α - β < 2 := by
  rw [exampleBoundedDualFeasible_iff_ineq] at h
  rcases lt_or_ge (α - 1) 0 with hneg | hnn
  · linarith [hneg.trans_le (Real.sqrt_nonneg ((1 - α) ^ 2 + 1)), h.2]
  · linarith [(Real.lt_sqrt hnn).mpr (by nlinarith : (α - 1) ^ 2 < (1 - α) ^ 2 + 1), h.2]

/-- The conic dual of the bounded conic LP (`main.tex:1298-1306`) has supremum `2`. -/
theorem example_bounded_conicDual_sSup_eq_two :
    sSup { v : ℝ | ∃ α β : ℝ, exampleBoundedDualFeasible α β ∧ v = 5 * α - β } = 2 := by
  let D := { v : ℝ | ∃ α β : ℝ, exampleBoundedDualFeasible α β ∧ v = 5 * α - β }
  have h0_mem : (2 - Real.sqrt 2 : ℝ) ∈ D := ⟨1, 3 + Real.sqrt 2,
    exampleBoundedDualFeasible_iff_ineq.mpr ⟨by positivity, by norm_num⟩, by ring⟩
  have hup : ∀ v ∈ D, v ≤ 2 := by
    rintro _ ⟨α, β, hfeas, rfl⟩; exact (example_bounded_conicDual_lt_two hfeas).le
  refine le_antisymm (csSup_le ⟨_, h0_mem⟩ hup) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  let α : ℝ := 1 + 1 / ε; let s : ℝ := Real.sqrt ((1 - α) ^ 2 + 1); let β : ℝ := 4 * α - 1 + s
  have hα_sub : α - 1 = 1 / ε := by dsimp [α]; ring
  have hfeas : exampleBoundedDualFeasible α β := exampleBoundedDualFeasible_iff_ineq.mpr
    ⟨by dsimp [β]; rw [show 4 * α - 1 = 3 + 4 * (α - 1) by ring, hα_sub]; positivity,
     by dsimp [β, s]; linarith⟩
  have hs_sq : s ^ 2 = (α - 1) ^ 2 + 1 := by dsimp [s]; rw [Real.sq_sqrt (by positivity)]; ring
  have hs_pos : 0 < s + (α - 1) := by rw [hα_sub]; positivity
  have hgap : s - (α - 1) = 1 / (s + (α - 1)) := (eq_div_iff hs_pos.ne').mpr (by nlinarith)
  have hlt_eps : 1 / (s + (α - 1)) < ε := by
    have h2 : 1 / ε < s + (α - 1) := by
      linarith [Real.sqrt_pos.mpr (by positivity : 0 < (1 - α) ^ 2 + 1)]
    rw [div_lt_iff₀ hs_pos]
    have hmul := mul_lt_mul_of_pos_left h2 hε; rwa [one_div, mul_inv_cancel₀ hε.ne'] at hmul
  linarith [show 5 * α - β = 2 - (s - (α - 1)) by dsimp [β]; ring,
    le_csSup ⟨2, hup⟩ (⟨α, β, hfeas, rfl⟩ : 5 * α - β ∈ D)]

/-- At `α = 10445` (`main.tex:1308`), the best dual value is `10446 - √(10444^2 + 1) < 2`. -/
theorem example_bounded_conicDual_at_10445 :
    IsGreatest { v : ℝ | ∃ β : ℝ, exampleBoundedDualFeasible 10445 β ∧ v = 5 * 10445 - β }
      (10446 - Real.sqrt (10444 ^ 2 + 1)) := by
  have hsq : ((1 : ℝ) - 10445) ^ 2 + 1 = 10444 ^ 2 + 1 := by norm_num
  refine ⟨⟨41779 + Real.sqrt (10444 ^ 2 + 1), ?_, by ring⟩, ?_⟩
  · rw [exampleBoundedDualFeasible_iff_ineq, hsq]; exact ⟨by positivity, by linarith⟩
  · rintro _ ⟨β, hfeas, rfl⟩
    rw [exampleBoundedDualFeasible_iff_ineq, hsq] at hfeas; linarith [hfeas.2]
end DualAndHull

section GeneratorEvaluation
/-- Dual multiplier `α₀ = [10445]` in `\label{eq:genFunction}` (`main.tex:1308-1313`). -/
def exampleAlpha0 : Fin 1 → ℝ := ![10445]
/-- Exact transition threshold `ω₀ = 4 + 10444 / √(10444^2 + 1)` on `[3, 6)`. -/
noncomputable def exampleOmega0 : ℝ := 4 + 10444 / Real.sqrt (10444 ^ 2 + 1)
private lemma c0_bounds :
    0 < Real.sqrt (10444 ^ 2 + 1) ∧ Real.sqrt (10444 ^ 2 + 1) ^ 2 = 10444 ^ 2 + 1 ∧
      10444 < Real.sqrt (10444 ^ 2 + 1) ∧ Real.sqrt (10444 ^ 2 + 1) < 10445 ∧
      (49 / 10 : ℝ) < exampleOmega0 ∧ exampleOmega0 < 5 := by
  have hpos : 0 < Real.sqrt (10444 ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hgt : 10444 < Real.sqrt (10444 ^ 2 + 1) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlt : Real.sqrt (10444 ^ 2 + 1) < 10445 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hdiv : (9 / 10 : ℝ) < 10444 / Real.sqrt (10444 ^ 2 + 1) := (lt_div_iff₀ hpos).mpr
    ((mul_lt_mul_of_pos_left hlt (by norm_num)).trans (by norm_num))
  exact ⟨hpos, Real.sq_sqrt (by positivity), hgt, hlt, by dsimp [exampleOmega0]; linarith,
    by dsimp [exampleOmega0]; linarith [(div_lt_one hpos).mpr hgt]⟩
private lemma sqrt6_bounds :
    0 < Real.sqrt 6 ∧ Real.sqrt 6 ^ 2 = 6 ∧ (12 / 5 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 :=
  ⟨Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num),
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Generator subadditive function `F_{10445}(ω)` via `generatorReal` (`main.tex:1312`). -/
noncomputable def exampleGenFun10445 (ω : ℝ) : ℝ :=
  generatorReal exampleA exampleG exampleC exampleD exampleMonoid exampleAlpha0 ![ω]
/-- Continuous relaxation of `sliceLe` at scalar RHS `ω` (`main.tex:1331-1333`). -/
def exampleContSliceLe (ω : ℝ) : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  { z | joinEucl z.1 z.2 ∈ exampleCone ∧ exampleA *ᵥ z.1 + exampleG *ᵥ z.2 ≤ ![ω] }
@[simp, grind =] lemma mem_exampleContSliceLe_iff {ω : ℝ} {z : (Fin 1 → ℝ) × (Fin 2 → ℝ)} :
    z ∈ exampleContSliceLe ω ↔
      Real.sqrt (z.2 0 ^ 2 + z.2 1 ^ 2) ≤ z.1 0 ∧ 4 * z.1 0 + z.2 0 ≤ ω := by
  rw [exampleContSliceLe, Set.mem_ofPred_eq, joinEucl_mem_exampleCone_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · simpa [exampleA, exampleG, dotProduct, Fin.sum_univ_two] using h 0
  · fin_cases i; simpa [exampleA, exampleG, dotProduct, Fin.sum_univ_two] using h
private lemma convex_exampleContSliceLe (ω : ℝ) : Convex ℝ (exampleContSliceLe ω) := by
  rintro z₁ hz₁ z₂ hz₂ a b ha hb hab; rw [mem_exampleContSliceLe_iff] at hz₁ hz₂ ⊢
  have hK : joinEucl (a • z₁ + b • z₂).1 (a • z₁ + b • z₂).2 ∈ exampleCone := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    rw [joinEucl_add, joinEucl_smul, joinEucl_smul]
    exact exampleCone.convex (joinEucl_mem_exampleCone_iff.mpr hz₁.1)
      (joinEucl_mem_exampleCone_iff.mpr hz₂.1) ha hb hab
  refine ⟨joinEucl_mem_exampleCone_iff.mp hK, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hz₁.2 ha
  have h2 := mul_le_mul_of_nonneg_left hz₂.2 hb
  have hω : a * ω + b * ω = ω := by rw [← add_mul, hab, one_mul]
  linarith
private lemma embedPoint_mem_contSliceLe {ω : Fin 1 → ℝ} {p : (Fin 1 → ℤ) × (Fin 2 → ℝ)}
    (hp : p ∈ sliceLe exampleA exampleG exampleMonoid ω) :
    embedPoint p ∈ exampleContSliceLe (ω 0) := by
  rw [mem_exampleContSliceLe_iff, embedPoint_def]; dsimp only [intVec_apply]
  exact ⟨mem_exampleMonoid_iff.mp hp.1, by simpa [constraintMap_example_apply] using hp.2 0⟩

/-- Continuous-relaxation generator under-approximation `F'_{10445}(ω)` (`main.tex:1331-1333`). -/
noncomputable def exampleRelaxedGenFun10445 (ω : ℝ) : ℝ :=
  dotProduct exampleAlpha0 ![ω] -
    sSup ((fun z : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦
      dotProduct (exampleAᵀ *ᵥ exampleAlpha0 - exampleC) z.1 +
        dotProduct (exampleGᵀ *ᵥ exampleAlpha0 - exampleD) z.2) '' exampleContSliceLe ω)
private def innerObj (z : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ℝ := 41779 * z.1 0 + 10444 * z.2 0 - z.2 1
private lemma innerObj_comb (z₁ z₂ : (Fin 1 → ℝ) × (Fin 2 → ℝ)) (a b : ℝ) :
    innerObj (a • z₁ + b • z₂) = a * innerObj z₁ + b * innerObj z₂ := by
  simp only [innerObj, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring
private lemma innerLin_cont_eq (z : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    dotProduct (exampleAᵀ *ᵥ exampleAlpha0 - exampleC) z.1 +
      dotProduct (exampleGᵀ *ᵥ exampleAlpha0 - exampleD) z.2 = innerObj z := by
  simp [innerObj, exampleA, exampleG, exampleC, exampleD, exampleAlpha0, dotProduct,
    Fin.sum_univ_two]; ring
private lemma innerLin_int_eq (p : (Fin 1 → ℤ) × (Fin 2 → ℝ)) :
    dotProduct (exampleAᵀ *ᵥ exampleAlpha0 - exampleC) (intVec p.1) +
      dotProduct (exampleGᵀ *ᵥ exampleAlpha0 - exampleD) p.2 =
      41779 * (p.1 0 : ℝ) + 10444 * p.2 0 - p.2 1 := by
  simpa [innerObj, embedPoint_def] using innerLin_cont_eq (embedPoint p)
private lemma cont_inner_upper_bound {ω : ℝ} {z : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (hz : z ∈ exampleContSliceLe ω) : innerObj z ≤ ((626688 + 8 * Real.sqrt 6) / 60) * ω := by
  obtain ⟨hcone, hlin⟩ := mem_exampleContSliceLe_iff.mp hz
  obtain ⟨hx0, hsq, _, _⟩ := lorentz_real_bounds hcone
  obtain ⟨hs6_pos, hs6_sq, _, _⟩ := sqrt6_bounds
  set a0 : ℝ := (3 + 8 * Real.sqrt 6) / 15; set a1 : ℝ := (12 + 2 * Real.sqrt 6) / 15
  have ha0_nn : 0 ≤ a0 := by dsimp [a0]; positivity
  have hlorentz_id : a0 ^ 2 = a1 ^ 2 + 1 := by dsimp [a0, a1]; nlinarith [hs6_sq]
  have hcs_sq : (-a1 * z.2 0 - z.2 1) ^ 2 ≤ (a0 * z.1 0) ^ 2 := by
    nlinarith [sq_nonneg (z.2 0 - a1 * z.2 1), hlorentz_id, hsq]
  have hcs : -a1 * z.2 0 - z.2 1 ≤ a0 * z.1 0 :=
    (le_abs_self _).trans ((sq_le_sq.mp hcs_sq).trans_eq (abs_of_nonneg (mul_nonneg ha0_nn hx0)))
  set lam : ℝ := (626688 + 8 * Real.sqrt 6) / 60
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
  have hdecomp : lam * ω - innerObj z =
      lam * (ω - (4 * z.1 0 + z.2 0)) + (a0 * z.1 0 - (-a1 * z.2 0 - z.2 1)) := by
    dsimp [lam, a0, a1, innerObj]; ring
  nlinarith
private noncomputable def contOptPoint (ω : ℝ) : (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
  (![((16 + Real.sqrt 6) / 60) * ω],
    ![((-4 - 4 * Real.sqrt 6) / 60) * ω, -(5 * Real.sqrt 6 / 60) * ω])
private lemma contOptPoint_mem_and_val {ω : ℝ} (hω : 0 ≤ ω) :
    contOptPoint ω ∈ exampleContSliceLe ω ∧
      innerObj (contOptPoint ω) = ((626688 + 8 * Real.sqrt 6) / 60) * ω := by
  obtain ⟨hs6_pos, hs6_sq, _, _⟩ := sqrt6_bounds
  refine ⟨mem_exampleContSliceLe_iff.mpr ⟨?_, by simp [contOptPoint]; linarith⟩,
    by simp [innerObj, contOptPoint]; ring⟩
  simp only [contOptPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hs6_sq]⟩
private lemma inner_sSup_ereal_eq_real {ω : Fin 1 → ℝ} (hω : 0 ≤ ω 0) :
    sSup ((fun p : (Fin 1 → ℤ) × (Fin 2 → ℝ) ↦
      ((dotProduct (exampleAᵀ *ᵥ exampleAlpha0 - exampleC) (intVec p.1) +
        dotProduct (exampleGᵀ *ᵥ exampleAlpha0 - exampleD) p.2 : ℝ) : EReal)) ''
          sliceLe exampleA exampleG exampleMonoid ω) =
      ((sSup ((fun p : (Fin 1 → ℤ) × (Fin 2 → ℝ) ↦
        41779 * (p.1 0 : ℝ) + 10444 * p.2 0 - p.2 1) ''
          sliceLe exampleA exampleG exampleMonoid ω) : ℝ) : EReal) := by
  let f : (Fin 1 → ℤ) × (Fin 2 → ℝ) → ℝ := fun p ↦ 41779 * (p.1 0 : ℝ) + 10444 * p.2 0 - p.2 1
  let S := sliceLe exampleA exampleG exampleMonoid ω
  have h0_S : ((0 : Fin 1 → ℤ), (0 : Fin 2 → ℝ)) ∈ S :=
    ⟨exampleMonoid.zero_mem, fun i ↦ by fin_cases i; simpa using hω⟩
  have hne : (f '' S).Nonempty := ⟨f (0, 0), (0, 0), h0_S, rfl⟩
  have hbdd : BddAbove (f '' S) := ⟨((626688 + 8 * Real.sqrt 6) / 60) * ω 0,
    by rintro _ ⟨p, hpS, rfl⟩; exact cont_inner_upper_bound (embedPoint_mem_contSliceLe hpS)⟩
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_)
  · rintro _ ⟨p, hpS, rfl⟩; rw [EReal.coe_le_coe_iff, innerLin_int_eq p]
    exact le_csSup hbdd ⟨p, hpS, rfl⟩
  · cases z using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hz (not_lt_of_ge le_top)
    | coe r =>
      obtain ⟨_, ⟨p, hpS, rfl⟩, hrp⟩ := exists_lt_of_lt_csSup hne (EReal.coe_lt_coe_iff.mp hz)
      exact (EReal.coe_le_coe_iff.mpr hrp.le).trans (le_sSup ⟨p, hpS,
        congrArg (fun t : ℝ ↦ (t : EReal)) (innerLin_int_eq p)⟩)

/-- `exampleAlpha0 = ![10445]` defines a finite-valued generator on `Ω^≤` (`main.tex:1310-1314`). -/
theorem exampleAlpha0_isWellDefinedGenerator :
    IsWellDefinedGenerator exampleA exampleG exampleC exampleD exampleMonoid exampleAlpha0 := by
  intro ω hω
  rw [generatorFun_def, inner_sSup_ereal_eq_real ((example_omegaLe_iff ω).mp hω), ← EReal.coe_sub]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- `generatorReal ... exampleAlpha0` is feasible for the subadditive dual on `Ω^≤`. -/
theorem exampleGenFun10445_dualFeasible :
    IsSubadditiveDualFeasible exampleA exampleG exampleC exampleD exampleDiskGenSet
      (OmegaLe exampleA exampleG exampleMonoid)
      (generatorReal exampleA exampleG exampleC exampleD exampleMonoid exampleAlpha0) :=
  exampleAlpha0_isWellDefinedGenerator.isSubadditiveDualFeasible
    isIntegralGeneratingSet_exampleDiskGenSet

/-- Real `sSup` representation of `F_{10445}(ω)` (`main.tex:1312-1313`) for `0 ≤ ω`. -/
theorem exampleGenFun10445_eq_sub_sSup {ω : ℝ} (hω : 0 ≤ ω) :
    exampleGenFun10445 ω = 10445 * ω -
      sSup ((fun p : (Fin 1 → ℤ) × (Fin 2 → ℝ) ↦
        41779 * (p.1 0 : ℝ) + 10444 * p.2 0 - p.2 1) ''
          sliceLe exampleA exampleG exampleMonoid ![ω]) := by
  rw [exampleGenFun10445, generatorReal_def, generatorFun_def,
    inner_sSup_ereal_eq_real (by simpa using hω), ← EReal.coe_sub, EReal.toReal_coe]
  simp [exampleAlpha0, dotProduct]

/-- Continuous-relaxation optimal `x' = ((√0.06 + 1.6) / 6) ω` (`main.tex:1324`). -/
noncomputable def exampleRelaxedOptX (ω : ℝ) : ℝ := ((Real.sqrt 0.06 + 1.6) / 6) * ω
/-- Simplified algebraic form `exampleRelaxedOptX ω = ((16 + √6) / 60) * ω`. -/
theorem exampleRelaxedOptX_eq (ω : ℝ) :
    exampleRelaxedOptX ω = ((16 + Real.sqrt 6) / 60) * ω := by
  rw [exampleRelaxedOptX, show (0.06 : ℝ) = 6 / (10 : ℝ) ^ 2 by norm_num,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; ring

/-- Closed-form evaluation `F'_{10445}(ω) = ((3 - 2 √6) / 15) ω` for `0 ≤ ω`. -/
theorem exampleRelaxedGenFun10445_eq {ω : ℝ} (hω : 0 ≤ ω) :
    exampleRelaxedGenFun10445 ω = ((3 - 2 * Real.sqrt 6) / 15) * ω := by
  let g : (Fin 1 → ℝ) × (Fin 2 → ℝ) → ℝ := fun z ↦
    dotProduct (exampleAᵀ *ᵥ exampleAlpha0 - exampleC) z.1 +
      dotProduct (exampleGᵀ *ᵥ exampleAlpha0 - exampleD) z.2
  obtain ⟨hzStar_mem, hzStar_val⟩ := contOptPoint_mem_and_val hω
  have hsup : sSup (g '' exampleContSliceLe ω) = ((626688 + 8 * Real.sqrt 6) / 60) * ω :=
    IsGreatest.csSup_eq
      ⟨⟨contOptPoint ω, hzStar_mem, by dsimp [g]; rw [innerLin_cont_eq, hzStar_val]⟩,
       by rintro _ ⟨z, hz, rfl⟩; dsimp [g]; rw [innerLin_cont_eq]; exact cont_inner_upper_bound hz⟩
  rw [exampleRelaxedGenFun10445]; change dotProduct exampleAlpha0 ![ω] - sSup (g '' _) = _
  have hdp : dotProduct exampleAlpha0 ![ω] = 10445 * ω := by simp [exampleAlpha0, dotProduct]
  rw [hdp, hsup]; ring

/-- `F'_{10445}(ω) ≤ F_{10445}(ω)` for every `0 ≤ ω` (`main.tex:1332`). -/
theorem exampleRelaxedGenFun10445_le_exampleGenFun10445 {ω : ℝ} (hω : 0 ≤ ω) :
    exampleRelaxedGenFun10445 ω ≤ exampleGenFun10445 ω := by
  rw [exampleRelaxedGenFun10445_eq hω, exampleGenFun10445_eq_sub_sSup hω]
  have h0_S : ((0 : Fin 1 → ℤ), (0 : Fin 2 → ℝ)) ∈ sliceLe exampleA exampleG exampleMonoid ![ω] :=
    ⟨exampleMonoid.zero_mem, fun i ↦ by fin_cases i; simpa using hω⟩
  have hsup_le : sSup ((fun p : (Fin 1 → ℤ) × (Fin 2 → ℝ) ↦
      41779 * (p.1 0 : ℝ) + 10444 * p.2 0 - p.2 1) ''
        sliceLe exampleA exampleG exampleMonoid ![ω]) ≤ ((626688 + 8 * Real.sqrt 6) / 60) * ω := by
    refine csSup_le ⟨_, (0, 0), h0_S, rfl⟩ ?_
    rintro _ ⟨p, hpS, rfl⟩; exact cont_inner_upper_bound (embedPoint_mem_contSliceLe hpS)
  linarith

private noncomputable def contFiberMax (ω x : ℝ) : ℝ :=
  if x * exampleOmega0 ≤ ω then (41779 + Real.sqrt (10444 ^ 2 + 1)) * x
  else 10444 * ω + 3 * x + Real.sqrt (x ^ 2 - (ω - 4 * x) ^ 2)
private lemma unit_disk_le_sqrt {u : ℝ} (hu_sq : u ^ 2 ≤ 1)
    (hu_hi : u ≤ 10444 / Real.sqrt (10444 ^ 2 + 1)) : u ≤ 10444 * Real.sqrt (1 - u ^ 2) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · linarith [Real.sqrt_nonneg (1 - u ^ 2)]
  · obtain ⟨hc₀_pos, hc₀_sq, _, _, _, _⟩ := c0_bounds
    have h1 := pow_le_pow_left₀ (mul_nonneg hu0.le hc₀_pos.le) ((le_div_iff₀ hc₀_pos).mp hu_hi) 2
    have h2 : u ^ 2 ≤ (10444 * Real.sqrt (1 - u ^ 2)) ^ 2 := by
      nlinarith [mul_pow u (Real.sqrt (10444 ^ 2 + 1)) 2, hc₀_sq,
        Real.sq_sqrt (by linarith : 0 ≤ 1 - u ^ 2)]
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 10444) (Real.sqrt_nonneg (1 - u ^ 2))]
private lemma unit_disk_max_constrained {t v₀ v₁ : ℝ} (ht_lo : -1 ≤ t)
    (ht_hi : t ≤ 10444 / Real.sqrt (10444 ^ 2 + 1)) (hd : v₀ ^ 2 + v₁ ^ 2 ≤ 1) (hv : v₀ ≤ t) :
    10444 * v₀ - v₁ ≤ 10444 * t + Real.sqrt (1 - t ^ 2) := by
  obtain ⟨hc₀_pos, _, hc₀_gt, _, _, _⟩ := c0_bounds
  have ht1 : t < 1 := lt_of_le_of_lt ht_hi ((div_lt_one hc₀_pos).mpr hc₀_gt)
  set s := Real.sqrt (1 - t ^ 2); set r := Real.sqrt (1 - v₀ ^ 2)
  have hv₁ : -v₁ ≤ r := (neg_le_abs v₁).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (by linarith)))
  rcases le_or_gt r s with hrs | hrs
  · linarith
  · have hrs_pos : 0 < r + s := by linarith [Real.sqrt_nonneg (1 - t ^ 2)]
    have hdiff : (r - s) * (r + s) = (t - v₀) * (t + v₀) := by
      nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - t ^ 2),
        Real.sq_sqrt (by linarith [sq_nonneg v₁] : 0 ≤ 1 - v₀ ^ 2)]
    have hsum : t + v₀ ≤ 10444 * (r + s) := by
      linarith [unit_disk_le_sqrt (by nlinarith) ht_hi,
        unit_disk_le_sqrt (by linarith [sq_nonneg v₁]) (hv.trans ht_hi)]
    nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hv)]
private lemma contFiberMax_upper {ω : ℝ} {z : (Fin 1 → ℝ) × (Fin 2 → ℝ)}
    (hz : z ∈ exampleContSliceLe ω) : innerObj z ≤ contFiberMax ω (z.1 0) := by
  obtain ⟨hcone, hlin⟩ := mem_exampleContSliceLe_iff.mp hz
  obtain ⟨hx0, hsq, hy_lo, _⟩ := lorentz_real_bounds hcone
  rcases eq_or_lt_of_le hx0 with hx_zero | hx_pos
  · obtain ⟨hy0, hy1⟩ := lorentz_zero_coords (by simpa [← hx_zero] using hcone)
    have hω0 : 0 ≤ ω := by linarith
    simp [innerObj, contFiberMax, ← hx_zero, hy0, hy1, hω0]
  · set v₀ : ℝ := z.2 0 / z.1 0; set v₁ : ℝ := z.2 1 / z.1 0
    have hdisk : v₀ ^ 2 + v₁ ^ 2 ≤ 1 := by
      dsimp [v₀, v₁]; rwa [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hx_pos)]
    have hscale : innerObj z = z.1 0 * (41779 + (10444 * v₀ - v₁)) := by
      dsimp [innerObj, v₀, v₁]
      linarith [div_mul_cancel₀ (z.2 0) hx_pos.ne', div_mul_cancel₀ (z.2 1) hx_pos.ne']
    rw [hscale]; dsimp [contFiberMax]; split_ifs with hcond
    · have hcs : (10444 * v₀ - v₁) ^ 2 ≤ 10444 ^ 2 + 1 := by
        nlinarith [sq_nonneg (v₀ + 10444 * v₁)]
      nlinarith [(le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt hcs))]
    · push Not at hcond; set t : ℝ := (ω - 4 * z.1 0) / z.1 0
      have ht_lo : -1 ≤ t := by dsimp [t]; rw [le_div_iff₀ hx_pos]; linarith
      have ht_hi : t ≤ 10444 / Real.sqrt (10444 ^ 2 + 1) := by
        dsimp [t]; rw [div_le_iff₀ hx_pos]; dsimp [exampleOmega0] at hcond; linarith
      have hbd := unit_disk_max_constrained ht_lo ht_hi hdisk
        (div_le_div_of_nonneg_right (by linarith) hx_pos.le)
      have hrad : z.1 0 * Real.sqrt (1 - t ^ 2) = Real.sqrt (z.1 0 ^ 2 - (ω - 4 * z.1 0) ^ 2) := by
        conv_lhs => rw [(Real.sqrt_sq hx0).symm]
        rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; dsimp [t]
        have h2 : (z.1 0) ^ 2 ≠ 0 := (sq_pos_of_pos hx_pos).ne'; field_simp
      linarith [mul_le_mul_of_nonneg_left hbd hx_pos.le,
        show z.1 0 * (41779 + (10444 * t + Real.sqrt (1 - t ^ 2))) =
          10444 * ω + 3 * z.1 0 + z.1 0 * Real.sqrt (1 - t ^ 2) by
          dsimp [t]; linarith [div_mul_cancel₀ (ω - 4 * z.1 0) hx_pos.ne']]
private lemma contFiberMax_attained {ω x : ℝ} (hx0 : 0 ≤ x) (hx3 : 3 * x ≤ ω) :
    ∃ y : Fin 2 → ℝ, (![x], y) ∈ exampleContSliceLe ω ∧
      innerObj (![x], y) = contFiberMax ω x := by
  obtain ⟨hc₀_pos, hc₀_sq, _, _, _, hω0_lt5⟩ := c0_bounds
  dsimp [contFiberMax]; split_ifs with hcond
  · set c₀ : ℝ := Real.sqrt (10444 ^ 2 + 1)
    refine ⟨![x * (10444 / c₀), -(x / c₀)], mem_exampleContSliceLe_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Real.sqrt_le_iff.mpr ⟨by simp [hx0], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (x * (10444 / c₀)) ^ 2 + (-(x / c₀)) ^ 2 = x ^ 2 * ((10444 ^ 2 + 1) / c₀ ^ 2)
        by ring, ← hc₀_sq, div_self (sq_pos_of_pos hc₀_pos).ne', mul_one]
    · simp only [Matrix.cons_val_zero]; dsimp [exampleOmega0, c₀] at hcond ⊢; linarith
    · simp only [innerObj, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h : 10444 * (x * (10444 / c₀)) - -(x / c₀) = x * (c₀ ^ 2 / c₀) := by rw [hc₀_sq]; ring
      rw [show 41779 * x + 10444 * (x * (10444 / c₀)) - -(x / c₀) =
        41779 * x + (10444 * (x * (10444 / c₀)) - -(x / c₀)) by ring, h, sq,
        mul_div_cancel_right₀ _ hc₀_pos.ne']; ring
  · push Not at hcond
    have hrad_nn : 0 ≤ x ^ 2 - (ω - 4 * x) ^ 2 := by
      have : ω < 5 * x := by nlinarith
      nlinarith
    set s : ℝ := Real.sqrt (x ^ 2 - (ω - 4 * x) ^ 2)
    have hs_sq : s ^ 2 = x ^ 2 - (ω - 4 * x) ^ 2 := Real.sq_sqrt hrad_nn
    refine ⟨![ω - 4 * x, -s], mem_exampleContSliceLe_iff.mpr ⟨?_, by simp⟩,
      by simp only [innerObj, Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩
    refine Real.sqrt_le_iff.mpr ⟨by simp [hx0], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
private lemma int_attained_in_sliceLe {ω : ℝ} {k : ℤ} (hk0 : 0 ≤ k) (hk3 : 3 * (k : ℝ) ≤ ω) :
    ∃ y : Fin 2 → ℝ, (![k], y) ∈ sliceLe exampleA exampleG exampleMonoid ![ω] ∧
      innerObj (![(k : ℝ)], y) = contFiberMax ω (k : ℝ) := by
  obtain ⟨y, hz, hv⟩ := contFiberMax_attained (by exact_mod_cast hk0) hk3
  obtain ⟨hc, hl⟩ := mem_exampleContSliceLe_iff.mp hz
  exact ⟨y, ⟨by rw [mem_exampleMonoid_iff]; simpa using hc,
    fun i ↦ by fin_cases i; simpa [constraintMap_example_apply] using hl⟩, hv⟩
private lemma contFiberMax_le_of_comb {ω u w a b : ℝ} (hω : 0 ≤ ω) (hu0 : 0 ≤ u) (hu3 : 3 * u ≤ ω)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hw : a * u + b * exampleRelaxedOptX ω = w) :
    contFiberMax ω u ≤ contFiberMax ω w := by
  obtain ⟨y, hz, hv⟩ := contFiberMax_attained hu0 hu3
  obtain ⟨hzStar_mem, hzStar_val⟩ := contOptPoint_mem_and_val hω
  have hup_comb := contFiberMax_upper (convex_exampleContSliceLe ω hz hzStar_mem ha hb hab)
  have hfst : (a • ((![u] : Fin 1 → ℝ), y) + b • contOptPoint ω).1 0 = w := by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, contOptPoint, ← exampleRelaxedOptX_eq ω, hw]
  rw [innerObj_comb, hv, hzStar_val, hfst] at hup_comb
  have h1 : contFiberMax ω u = a * contFiberMax ω u + b * contFiberMax ω u := by
    rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left (hv ▸ cont_inner_upper_bound hz) hb]
private lemma contFiberMax_mono_left {ω x₁ x₂ : ℝ} (hω : 0 ≤ ω) (hx₁0 : 0 ≤ x₁)
    (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ exampleRelaxedOptX ω) :
    contFiberMax ω x₁ ≤ contFiberMax ω x₂ := by
  obtain ⟨_, _, _, hs6_lt⟩ := sqrt6_bounds
  have hopt3 : 3 * exampleRelaxedOptX ω ≤ ω := by rw [exampleRelaxedOptX_eq]; nlinarith
  rcases eq_or_lt_of_le (hx₁₂.trans hx₂) with h_eq | h_lt
  · rw [show x₁ = x₂ from le_antisymm hx₁₂ (by linarith)]
  · have hd : 0 < exampleRelaxedOptX ω - x₁ := sub_pos.mpr h_lt
    exact contFiberMax_le_of_comb hω hx₁0 (by linarith) (div_nonneg (sub_nonneg.mpr hx₂) hd.le)
      (div_nonneg (sub_nonneg.mpr hx₁₂) hd.le)
      (by rw [← add_div, sub_add_sub_cancel, div_self hd.ne']) (by field_simp; ring)
private lemma contFiberMax_anti_right {ω x₁ x₂ : ℝ} (hω : 0 ≤ ω)
    (hx₁ : exampleRelaxedOptX ω ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂3 : 3 * x₂ ≤ ω) :
    contFiberMax ω x₂ ≤ contFiberMax ω x₁ := by
  obtain ⟨hs6_pos, _, _, _⟩ := sqrt6_bounds
  have hopt_nn : 0 ≤ exampleRelaxedOptX ω := by rw [exampleRelaxedOptX_eq]; positivity
  rcases eq_or_lt_of_le (hx₁.trans hx₁₂) with h_eq | h_lt
  · rw [show x₁ = x₂ from le_antisymm hx₁₂ (by linarith)]
  · have hd : 0 < x₂ - exampleRelaxedOptX ω := sub_pos.mpr h_lt
    exact contFiberMax_le_of_comb hω (by linarith) hx₂3 (div_nonneg (sub_nonneg.mpr hx₁) hd.le)
      (div_nonneg (sub_nonneg.mpr hx₁₂) hd.le)
      (by rw [← add_div, add_comm, sub_add_sub_cancel, div_self hd.ne']) (by field_simp; ring)
private lemma sliceLe_eq_singleton_zero_of_lt_three {ω : ℝ} (h0 : 0 ≤ ω) (h3 : ω < 3) :
    sliceLe exampleA exampleG exampleMonoid ![ω] = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [mem_sliceLe_iff, mem_exampleMonoid_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨hcone, hle⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
  · obtain ⟨hx0_r, _, hy_lo, _⟩ := lorentz_real_bounds hcone
    have hle0 : 4 * (x 0 : ℝ) + y 0 ≤ ω := by simpa [constraintMap_example_apply] using hle 0
    have hx_le : x 0 ≤ 0 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (x 0 : ℝ) < 1))
    have hx_eq : x 0 = 0 := le_antisymm hx_le (by exact_mod_cast hx0_r)
    obtain ⟨hy0, hy1⟩ := lorentz_zero_coords (by simpa [hx_eq] using hcone)
    exact ⟨funext fun i ↦ by fin_cases i; exact hx_eq,
      funext fun j ↦ by fin_cases j <;> simp [hy0, hy1]⟩
  · subst hx hy; exact ⟨by simp, fun i ↦ by fin_cases i; simpa using h0⟩

/-- Closed-form evaluation `F_{10445}(0) = 0` (`main.tex:1316`). -/
theorem exampleGenFun10445_zero : exampleGenFun10445 0 = 0 := by
  rw [exampleGenFun10445_eq_sub_sSup le_rfl,
    sliceLe_eq_singleton_zero_of_lt_three le_rfl (by norm_num)]; simp
/-- Closed-form evaluation `F_{10445}(ω) = 10445 ω` for `0 < ω < 3` (`main.tex:1318`). -/
theorem exampleGenFun10445_of_pos_lt_three {ω : ℝ} (h0 : 0 < ω) (h3 : ω < 3) :
    exampleGenFun10445 ω = 10445 * ω := by
  rw [exampleGenFun10445_eq_sub_sSup h0.le, sliceLe_eq_singleton_zero_of_lt_three h0.le h3]; simp
/-- Strict inequality `F'_{10445}(ω) < F_{10445}(ω)` on `(0, 3)` (`main.tex:1332`). -/
theorem exampleRelaxedGenFun10445_lt_exampleGenFun10445_of_pos_lt_three {ω : ℝ}
    (h0 : 0 < ω) (h3 : ω < 3) : exampleRelaxedGenFun10445 ω < exampleGenFun10445 ω := by
  rw [exampleRelaxedGenFun10445_eq h0.le, exampleGenFun10445_of_pos_lt_three h0 h3]
  obtain ⟨_, _, hs6_gt, _⟩ := sqrt6_bounds; nlinarith

private lemma exampleGenFun10445_eq_sub_contFiberMax_one {ω : ℝ} (h3 : 3 ≤ ω) (h6 : ω < 6) :
    exampleGenFun10445 ω = 10445 * ω - contFiberMax ω 1 := by
  rw [exampleGenFun10445_eq_sub_sSup (by linarith)]
  let f : (Fin 1 → ℤ) × (Fin 2 → ℝ) → ℝ := fun p ↦ 41779 * (p.1 0 : ℝ) + 10444 * p.2 0 - p.2 1
  let S := sliceLe exampleA exampleG exampleMonoid ![ω]
  have h0_le : 0 ≤ contFiberMax ω 1 := by
    have hup := contFiberMax_upper (z := (![1], ![-1, 0]))
      (mem_exampleContSliceLe_iff.mpr ⟨by norm_num, by simp; linarith⟩)
    simp only [innerObj, Matrix.cons_val_zero, Matrix.cons_val_one] at hup; linarith
  have hbdd : ∀ r ∈ f '' S, r ≤ contFiberMax ω 1 := by
    rintro _ ⟨⟨x, y⟩, hpS, rfl⟩; have hpM := mem_exampleMonoid_iff.mp hpS.1
    obtain ⟨hx0_r, _, hy_lo, _⟩ := lorentz_real_bounds hpM
    have hle0 : 4 * (x 0 : ℝ) + y 0 ≤ ω := by simpa [constraintMap_example_apply] using hpS.2 0
    have hx_le1 : x 0 ≤ 1 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (x 0 : ℝ) < 2))
    have hx0 : 0 ≤ x 0 := by exact_mod_cast hx0_r
    rcases (by omega : x 0 = 0 ∨ x 0 = 1) with hx | hx
    · obtain ⟨hy0, hy1⟩ := lorentz_zero_coords (by simpa [hx] using hpM)
      dsimp [f]; rw [hx, hy0, hy1]; simp [h0_le]
    · have hup := contFiberMax_upper (embedPoint_mem_contSliceLe hpS)
      rw [embedPoint_def] at hup
      simpa [f, innerObj, intVec_apply, hx] using hup
  obtain ⟨y₁, hp₁, hv₁⟩ :=
    int_attained_in_sliceLe (ω := ω) (k := 1) (by norm_num) (by push_cast; linarith)
  have hmax : IsGreatest (f '' S) (contFiberMax ω 1) :=
    ⟨⟨(![1], y₁), hp₁, by simpa [f, innerObj] using hv₁⟩, hbdd⟩
  change 10445 * ω - sSup (f '' S) = 10445 * ω - contFiberMax ω 1
  rw [hmax.csSup_eq]

/-- Closed-form evaluation `F_{10445}(ω) = -3 + ω - √(1 - (ω - 4)^2)` on `[3, ω₀]`. -/
theorem exampleGenFun10445_of_three_le_le_threshold {ω : ℝ} (h3 : 3 ≤ ω) (hth : ω ≤ exampleOmega0) :
    exampleGenFun10445 ω = -3 + ω - Real.sqrt (1 - (ω - 4) ^ 2) := by
  obtain ⟨hc₀_pos, hc₀_sq, _, _, _, hω0_lt5⟩ := c0_bounds
  rw [exampleGenFun10445_eq_sub_contFiberMax_one h3 (by linarith)]
  rcases lt_or_eq_of_le hth with hlt | rfl
  · have hcond : ¬ ((1 : ℝ) * exampleOmega0 ≤ ω) := by linarith
    simp only [contFiberMax, hcond, ↓reduceIte, one_pow, mul_one]; ring
  · have hcond : (1 : ℝ) * exampleOmega0 ≤ exampleOmega0 := by linarith
    simp only [contFiberMax, hcond, ↓reduceIte, mul_one]; set c₀ : ℝ := Real.sqrt (10444 ^ 2 + 1)
    have hrad : 1 - (exampleOmega0 - 4) ^ 2 = (1 / c₀) ^ 2 := by
      dsimp [exampleOmega0, c₀]; have hne : c₀ ^ 2 ≠ 0 := (sq_pos_of_pos hc₀_pos).ne'
      field_simp; linarith
    rw [hrad, Real.sqrt_sq (by positivity)]; dsimp [exampleOmega0, c₀]
    have hne : c₀ ≠ 0 := hc₀_pos.ne'; field_simp; nlinarith [hc₀_sq]

/-- Closed-form evaluation `F_{10445}(ω) = 10445 ω - (41779 + √(10444^2 + 1))` on `[ω₀, 6)`. -/
theorem exampleGenFun10445_of_threshold_le_lt_six {ω : ℝ} (hth : exampleOmega0 ≤ ω) (h6 : ω < 6) :
    exampleGenFun10445 ω = 10445 * ω - (41779 + Real.sqrt (10444 ^ 2 + 1)) := by
  obtain ⟨_, _, _, _, hω0_gt, _⟩ := c0_bounds
  rw [exampleGenFun10445_eq_sub_contFiberMax_one (by linarith) h6]
  have hcond : (1 : ℝ) * exampleOmega0 ≤ ω := by linarith
  simp only [contFiberMax, hcond, ↓reduceIte, mul_one]

/-- Counterexample showing `F_{10445}(5) < 2`, refuting the literal endpoint `ω = 5` in
`main.tex:1320`. -/
theorem erratum_exampleGenFun10445_five_lt_two : exampleGenFun10445 5 < 2 := by
  obtain ⟨_, _, hc₀_gt, _, _, hω0_lt5⟩ := c0_bounds
  rw [exampleGenFun10445_of_threshold_le_lt_six hω0_lt5.le (by norm_num)]; linarith

/-- Active-constraint candidate branch `-3 k + ω - √(k^2 - (ω - 4 k)^2)` (`main.tex:1327`). -/
noncomputable def exampleActiveBranch (ω : ℝ) (k : ℤ) : ℝ :=
  -3 * (k : ℝ) + ω - Real.sqrt ((k : ℝ) ^ 2 - (ω - 4 * (k : ℝ)) ^ 2)

/-- Closed-form evaluation of `F_{10445}(ω)` for all `6 ≤ ω` (`main.tex:1324-1328`, `figure.tex`),
with clamped integer candidates `xLo = max 2 ⌊x'⌋` and `xHi = min ⌊ω / 3⌋ ⌈x'⌉`. -/
theorem exampleGenFun10445_of_six_le {ω : ℝ} (h6 : 6 ≤ ω) :
    let xLo : ℤ := max 2 ⌊exampleRelaxedOptX ω⌋
    let xHi : ℤ := min ⌊ω / 3⌋ ⌈exampleRelaxedOptX ω⌉
    0 ≤ (xLo : ℝ) ^ 2 - (ω - 4 * (xLo : ℝ)) ^ 2 ∧
      0 ≤ (xHi : ℝ) ^ 2 - (ω - 4 * (xHi : ℝ)) ^ 2 ∧
      exampleGenFun10445 ω = min (exampleActiveBranch ω xHi) (exampleActiveBranch ω xLo) := by
  intro xLo xHi; obtain ⟨_, _, hs6_gt, hs6_lt⟩ := sqrt6_bounds
  obtain ⟨_, _, _, hc₀_lt, hω0_gt, hω0_lt5⟩ := c0_bounds
  have hopt_lo : (23 / 75 : ℝ) * ω < exampleRelaxedOptX ω := by
    rw [exampleRelaxedOptX_eq]; nlinarith
  have hopt_hi : exampleRelaxedOptX ω < ω / 3 := by rw [exampleRelaxedOptX_eq]; nlinarith
  have hxLo_ge2 : (2 : ℤ) ≤ xLo := le_max_left _ _
  have h2_cl : (2 : ℤ) ≤ ⌈exampleRelaxedOptX ω⌉ := Int.le_ceil_iff.mpr (by push_cast; linarith)
  have hxLo_le_xHi : xLo ≤ xHi := max_le (le_min (Int.le_floor.mpr (by linarith)) h2_cl)
    (le_min (Int.floor_mono hopt_hi.le)
      ((Int.cast_le (R := ℝ)).mp ((Int.floor_le (exampleRelaxedOptX ω)).trans (Int.le_ceil _))))
  have hxHi_fl : xHi ≤ ⌊ω / 3⌋ := min_le_left _ _
  have hxLo_le_r : (xLo : ℝ) ≤ (xHi : ℝ) := (Int.cast_le (R := ℝ)).mpr hxLo_le_xHi
  have hxHi3 : 3 * (xHi : ℝ) ≤ ω := by
    linarith [((Int.cast_le (R := ℝ)).mpr hxHi_fl).trans (Int.floor_le (ω / 3))]
  have hxLo3 : 3 * (xLo : ℝ) ≤ ω := by linarith
  have hω_lt_xLo : ω < (xLo : ℝ) * exampleOmega0 := by
    by_cases hfl2 : (2 : ℤ) ≤ ⌊exampleRelaxedOptX ω⌋
    · have hxLo_eq : xLo = ⌊exampleRelaxedOptX ω⌋ := max_eq_right hfl2
      have hlt_add1 : exampleRelaxedOptX ω < (xLo : ℝ) + 1 := hxLo_eq ▸ Int.lt_floor_add_one _
      have hxLo_r2 : (2 : ℝ) ≤ (xLo : ℝ) := by exact_mod_cast hxLo_ge2
      nlinarith
    · push Not at hfl2
      have hopt_lt2 : exampleRelaxedOptX ω < ((2 : ℤ) : ℝ) := Int.floor_lt.mp (by omega)
      rw [show xLo = 2 from max_eq_left (by omega)]; push_cast at hopt_lt2 ⊢; nlinarith
  have hω_lt_xHi : ω < (xHi : ℝ) * exampleOmega0 := by nlinarith
  refine ⟨by have : ω < 5 * (xLo : ℝ) := by nlinarith
             nlinarith,
          by have : ω < 5 * (xHi : ℝ) := by nlinarith
             nlinarith, ?_⟩
  rw [exampleGenFun10445_eq_sub_sSup (by linarith)]
  let f : (Fin 1 → ℤ) × (Fin 2 → ℝ) → ℝ := fun p ↦ 41779 * (p.1 0 : ℝ) + 10444 * p.2 0 - p.2 1
  let S := sliceLe exampleA exampleG exampleMonoid ![ω]
  let M_val := max (contFiberMax ω (xHi : ℝ)) (contFiberMax ω (xLo : ℝ))
  have hbdd : ∀ r ∈ f '' S, r ≤ M_val := by
    rintro _ ⟨⟨x, y⟩, hpS, rfl⟩; have hpM := mem_exampleMonoid_iff.mp hpS.1
    obtain ⟨hx0_r, hsq_xy, hy_lo, hy_hi⟩ := lorentz_real_bounds hpM
    have hle0 : 4 * (x 0 : ℝ) + y 0 ≤ ω := by simpa [constraintMap_example_apply] using hpS.2 0
    rcases le_or_gt (x 0) 1 with hx1 | hx2
    · have hxr1 : (x 0 : ℝ) ≤ 1 := by exact_mod_cast hx1
      have hy1_lo : -1 ≤ y 1 := by nlinarith [sq_nonneg (y 0)]
      have hf_le : f (x, y) ≤ 52224 := by dsimp [f]; linarith
      have hc2 : 62670 ≤ contFiberMax ω (xLo : ℝ) := by
        have hxLo_r2 : (2 : ℝ) ≤ (xLo : ℝ) := by exact_mod_cast hxLo_ge2
        have hmem_z : ((![(xLo : ℝ)], ![-(xLo : ℝ), 0]) : (Fin 1 → ℝ) × (Fin 2 → ℝ)) ∈
            exampleContSliceLe ω :=
          mem_exampleContSliceLe_iff.mpr ⟨by simp only [Matrix.cons_val_zero,
              Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              add_zero, even_two, Even.neg_pow,
              Real.sqrt_sq (by linarith : (0 : ℝ) ≤ xLo)]; rfl,
            by simp; linarith⟩
        have hup := contFiberMax_upper hmem_z
        simp only [innerObj, Matrix.cons_val_zero, Matrix.cons_val_one] at hup
        linarith
      exact hf_le.trans ((by norm_num : (52224 : ℝ) ≤ 62670).trans (hc2.trans (le_max_right _ _)))
    · have hup := contFiberMax_upper (embedPoint_mem_contSliceLe hpS)
      rw [embedPoint_def] at hup
      refine (by simpa [f, innerObj, intVec_apply] using hup :
        f (x, y) ≤ contFiberMax ω (x 0 : ℝ)).trans ?_
      rcases le_or_gt (x 0 : ℝ) (exampleRelaxedOptX ω) with hleft | hright
      · have hx_fl : x 0 ≤ ⌊exampleRelaxedOptX ω⌋ := Int.le_floor.mpr hleft
        have hxLo_eq : xLo = ⌊exampleRelaxedOptX ω⌋ := max_eq_right (by omega)
        exact (contFiberMax_mono_left (by linarith) hx0_r
          (by rw [hxLo_eq]; exact_mod_cast hx_fl) (hxLo_eq ▸ Int.floor_le _)).trans
          (le_max_right _ _)
      · have hceil_le : ⌈exampleRelaxedOptX ω⌉ ≤ x 0 := Int.ceil_le.mpr hright.le
        have hxHi_eq : xHi = ⌈exampleRelaxedOptX ω⌉ :=
          min_eq_right (hceil_le.trans (Int.le_floor.mpr (by linarith)))
        exact (contFiberMax_anti_right (by linarith) (hxHi_eq ▸ Int.le_ceil _)
          (by rw [hxHi_eq]; exact_mod_cast hceil_le) (by linarith)).trans (le_max_left _ _)
  obtain ⟨yLo, hpLo, hvLo⟩ := int_attained_in_sliceLe (by omega : 0 ≤ xLo) hxLo3
  obtain ⟨yHi, hpHi, hvHi⟩ := int_attained_in_sliceLe (by omega : 0 ≤ xHi) hxHi3
  have hM_mem : M_val ∈ f '' S := by
    dsimp only [M_val]
    rcases max_choice (contFiberMax ω (xHi : ℝ)) (contFiberMax ω (xLo : ℝ)) with h | h <;> rw [h]
    · exact ⟨(![xHi], yHi), hpHi, by simpa [f, innerObj] using hvHi⟩
    · exact ⟨(![xLo], yLo), hpLo, by simpa [f, innerObj] using hvLo⟩
  have hbr (k : ℤ) (hk : ω < (k : ℝ) * exampleOmega0) :
      10445 * ω - contFiberMax ω (k : ℝ) = exampleActiveBranch ω k := by
    have hcond : ¬ ((k : ℝ) * exampleOmega0 ≤ ω) := by linarith
    simp only [contFiberMax, hcond, ↓reduceIte, exampleActiveBranch]; ring
  change 10445 * ω - sSup (f '' S) = min (exampleActiveBranch ω xHi) (exampleActiveBranch ω xLo)
  rw [IsGreatest.csSup_eq ⟨hM_mem, hbdd⟩, ← hbr xHi hω_lt_xHi, ← hbr xLo hω_lt_xLo]; dsimp [M_val]
  rcases le_total (contFiberMax ω (xHi : ℝ)) (contFiberMax ω (xLo : ℝ)) with hle | hle
  · rw [max_eq_right hle, min_eq_right (by linarith)]
  · rw [max_eq_left hle, min_eq_left (by linarith)]

/-- Whenever `2 ≤ ⌊x'⌋` and `3 ⌈x'⌉ ≤ ω`, the clamped formula simplifies to `min` over `⌈x'⌉` and
`⌊x'⌋` (`main.tex:1327` with `\max` corrected to `min`). -/
theorem exampleGenFun10445_of_six_le_interior {ω : ℝ} (h6 : 6 ≤ ω)
    (hfl : 2 ≤ ⌊exampleRelaxedOptX ω⌋) (hceil : 3 * (⌈exampleRelaxedOptX ω⌉ : ℝ) ≤ ω) :
    exampleGenFun10445 ω =
      min (exampleActiveBranch ω ⌈exampleRelaxedOptX ω⌉)
        (exampleActiveBranch ω ⌊exampleRelaxedOptX ω⌋) := by
  simpa [max_eq_right hfl, min_eq_right (Int.le_floor.mpr (by linarith) :
    ⌈exampleRelaxedOptX ω⌉ ≤ ⌊ω / 3⌋)] using (exampleGenFun10445_of_six_le h6).2.2

/-- Counterexample at `ω = 13` (`figure.tex` `(13.0, -1.6457513...)`) showing
`F_{10445}(13) = 1 - √7` whereas the printed `\max` in `main.tex:1327` evaluates to `4 - √8`. -/
theorem erratum_exampleGenFun10445_printed_max_false_at_13 :
    ⌊exampleRelaxedOptX 13⌋ = 3 ∧ ⌈exampleRelaxedOptX 13⌉ = 4 ∧
      exampleGenFun10445 13 = 1 - Real.sqrt 7 ∧
      exampleGenFun10445 13 <
        max (exampleActiveBranch 13 ⌈exampleRelaxedOptX 13⌉)
          (exampleActiveBranch 13 ⌊exampleRelaxedOptX 13⌋) := by
  obtain ⟨hs6_pos, hs6_sq, _, _⟩ := sqrt6_bounds
  have h13_s6 : 13 * Real.sqrt 6 < 32 := by nlinarith [hs6_sq]
  have hopt_gt3 : (3 : ℝ) < exampleRelaxedOptX 13 := by rw [exampleRelaxedOptX_eq]; linarith
  have hopt_lt4 : exampleRelaxedOptX 13 < 4 := by rw [exampleRelaxedOptX_eq]; linarith
  have hfl : ⌊exampleRelaxedOptX 13⌋ = 3 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hcl : ⌈exampleRelaxedOptX 13⌉ = 4 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hbr4 : exampleActiveBranch 13 4 = 1 - Real.sqrt 7 := by dsimp [exampleActiveBranch]; norm_num
  have hbr3 : exampleActiveBranch 13 3 = 4 - Real.sqrt 8 := by dsimp [exampleActiveBranch]; norm_num
  have hs7_gt2 : (2 : ℝ) < Real.sqrt 7 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs8_lt3 : Real.sqrt 8 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hval : exampleGenFun10445 13 = 1 - Real.sqrt 7 := by
    rw [exampleGenFun10445_of_six_le_interior (by norm_num) (by rw [hfl]; norm_num)
      (by rw [hcl]; norm_num), hcl, hfl, hbr4, hbr3]; exact min_eq_left (by linarith)
  refine ⟨hfl, hcl, hval, ?_⟩
  rw [hval, hcl, hfl, hbr4, hbr3, max_eq_right (by linarith)]; linarith
end GeneratorEvaluation
end Papers.arxiv_2410_21467
