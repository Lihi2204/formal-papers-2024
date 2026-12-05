module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, Vyacheslav
   Kungurtsev, "Mini-batch stochastic subgradient for functional constrained optimization",
   arXiv:2401.10616v1, https://arxiv.org/abs/2401.10616, DOI:
   https://doi.org/10.1080/02331934.2023.2189015. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10616.Defs
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Constants, Polyak Hyperplane Projection, and Proximal Descent (Lemma 4.1)

Formalization of the stochastic reformulation constants, Polyak hyperplane projection identity
(`β = 1`), structural convexity/closedness and trajectory-conditioning helpers, and Lemma 4.1
(`spg_basic_descent`) of *Mini-batch stochastic subgradient for functional constrained
optimization* (`arXiv:2401.10616v1`, Section 4), proved under standard Lean axioms.

## Main declarations

- `stochGradSqFactor`, `stochGradB`, `stochGradL`, `stochConstrB`, `stochHolderConst`,
  `stochHolderConstSq`, `stochConstrB_pos`.
- `polyak_step_eq_hyperplane_proj`, `sspZ_eq_hyperplane_proj`, `sspU_apply`, `sspZ_apply`.
- `convexOn_objFun`, `isClosed_feasibleSet`, `convex_feasibleSet`, `isClosed_optimalSet`,
  `convex_optimalSet`.
- `spg_basic_descent` (Lemma 4.1).

## Source correspondence

- `minibatch_subgradient2022.tex`, Section 4, lines 430–482
  (Algorithm 1 Polyak hyperplane projection at `\beta = 1` and Lemma 4.1).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_10616

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

public section

/-! ### 1. Stochastic Problem Constants & Structural Helpers -/

/-- Expected normalized squared Euclidean norm `(1 / N) 𝔼[∑_i ζ_i^2]` of the objective sampling
vector. -/
noncomputable def stochGradSqFactor {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) (zeta : Ω₁ → Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∫ ω₁, (∑ i : Fin N, (zeta ω₁ i) ^ 2) ∂P₁

/-- Definitional unfolding of `stochGradSqFactor`. -/
theorem stochGradSqFactor_def {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) (zeta : Ω₁ → Fin N → ℝ) :
    stochGradSqFactor P₁ zeta =
      (1 / (N : ℝ)) * ∫ ω₁, (∑ i : Fin N, (zeta ω₁ i) ^ 2) ∂P₁ := by rfl

/-- Stochastic gradient noise constant `B_cal = √((1 / N) 𝔼[‖ζ‖^2]) B`. -/
noncomputable def stochGradB {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) (zeta : Ω₁ → Fin N → ℝ) (B : ℝ) : ℝ :=
  Real.sqrt (stochGradSqFactor P₁ zeta) * B

/-- Definitional unfolding of `stochGradB`. -/
theorem stochGradB_def {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) (zeta : Ω₁ → Fin N → ℝ) (B : ℝ) :
    stochGradB P₁ zeta B = Real.sqrt (stochGradSqFactor P₁ zeta) * B := by rfl

/-- Stochastic gradient growth constant `L_cal = ((1 / N) 𝔼[‖ζ‖^2]) L`. -/
noncomputable def stochGradL {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) (zeta : Ω₁ → Fin N → ℝ) (L : ℝ) : ℝ :=
  stochGradSqFactor P₁ zeta * L

/-- Definitional unfolding of `stochGradL`. -/
theorem stochGradL_def {N : ℕ} {Ω₁ : Type*} [MeasurableSpace Ω₁]
    (P₁ : Measure Ω₁) (zeta : Ω₁ → Fin N → ℝ) (L : ℝ) :
    stochGradL P₁ zeta L = stochGradSqFactor P₁ zeta * L := by rfl

/-- Stochastic constraint subgradient bound `B_h_cal = ξ̄ max_{j = 1 : m} B_j`. -/
noncomputable def stochConstrB {m : ℕ} (B_h : Fin m → ℝ) (xiBar : ℝ) : ℝ :=
  xiBar * ⨆ j : Fin m, B_h j

/-- Definitional unfolding of `stochConstrB`. -/
theorem stochConstrB_def {m : ℕ} (B_h : Fin m → ℝ) (xiBar : ℝ) :
    stochConstrB B_h xiBar = xiBar * ⨆ j : Fin m, B_h j := by rfl

/-- Second-moment stochastic Hölderian constant `c = c̄ / min_j 𝔼[(ξ^j)^2]`, which equals
`c̄ m / τ₂` for `{0, 1}`-valued partition and `τ₂`-nice samplings and holds for all admissible
`IsPositiveConstrSample` distributions. -/
noncomputable def stochHolderConst {m : ℕ} {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (P₂ : Measure Ω₂) (xi : Ω₂ → Fin m → ℝ) (cbar : ℝ) : ℝ :=
  cbar / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂

/-- Definitional unfolding of `stochHolderConst`. -/
theorem stochHolderConst_def {m : ℕ} {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (P₂ : Measure Ω₂) (xi : Ω₂ → Fin m → ℝ) (cbar : ℝ) :
    stochHolderConst P₂ xi cbar = cbar / ⨅ j : Fin m, ∫ ω₂, (xi ω₂ j) ^ 2 ∂P₂ := by rfl

/-- First-moment-squared stochastic Hölderian constant `c_sq = c̄ / (min_j 𝔼[ξ^j])^2`. -/
noncomputable def stochHolderConstSq {m : ℕ} {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (P₂ : Measure Ω₂) (xi : Ω₂ → Fin m → ℝ) (cbar : ℝ) : ℝ :=
  cbar / (⨅ j : Fin m, ∫ ω₂, xi ω₂ j ∂P₂) ^ 2

/-- Definitional unfolding of `stochHolderConstSq`. -/
theorem stochHolderConstSq_def {m : ℕ} {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (P₂ : Measure Ω₂) (xi : Ω₂ → Fin m → ℝ) (cbar : ℝ) :
    stochHolderConstSq P₂ xi cbar = cbar / (⨅ j : Fin m, ∫ ω₂, xi ω₂ j ∂P₂) ^ 2 := by rfl

/-! ### 2. Polyak Hyperplane Projection Identity (`β = 1`) -/

/-- When `β = 1` and the sampled constraint violation `hval = stochConstr h xi v` is strictly
positive, the Polyak subgradient update `v - (hval / ‖dh‖^2) • dh` equals the Euclidean metric
projection of `v` onto the linearized halfspace `{z | hval + ⟪dh, z - v⟫_ℝ ≤ 0}`. -/
theorem polyak_step_eq_hyperplane_proj {n m : ℕ} (h : Fin m → Vec n → ℝ)
    (xi : Fin m → ℝ) (v dh : Vec n) (hhval : 0 < stochConstr h xi v) :
    let hval := stochConstr h xi v
    v - (hval / ‖dh‖ ^ 2) • dh =
      Optimization.metricProj {z : Vec n | hval + ⟪dh, z - v⟫_ℝ ≤ 0} v := by
  intro hval
  set H : Set (Vec n) := {z : Vec n | hval + ⟪dh, z - v⟫_ℝ ≤ 0}
  by_cases hdh : dh = 0
  · have hemp : H = ∅ := by
      ext z
      simp only [H, Set.mem_ofPred_eq, hdh, inner_zero_left, add_zero, Set.mem_empty_iff_false,
        iff_false, not_le]
      exact hhval
    have hnot : ¬ (H.Nonempty ∧ IsClosed H ∧ Convex ℝ H) := by
      rw [hemp]
      rintro ⟨⟨_, hx⟩, _⟩
      exact hx
    rw [hdh, smul_zero, sub_zero, Optimization.metricProj_of_not hnot]
  · have hdh_pos : 0 < ‖dh‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdh)
    set p : Vec n := v - (hval / ‖dh‖ ^ 2) • dh
    have hp_mem : p ∈ H := by
      simp only [H, p, Set.mem_ofPred_eq, sub_sub_cancel_left, inner_neg_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ hval hdh_pos.ne', add_neg_cancel]
    have hclosed : IsClosed H := by
      have hcont : Continuous (fun z : Vec n ↦ hval + ⟪dh, z - v⟫_ℝ) :=
        continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
      exact isClosed_le hcont continuous_const
    have hconv : Convex ℝ H := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      simp only [H, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
      have hlin : a • z₁ + b • z₂ - v = a • (z₁ - v) + b • (z₂ - v) := by
        calc a • z₁ + b • z₂ - v = a • z₁ + b • z₂ - (a + b) • v := by rw [hab, one_smul]
          _ = a • (z₁ - v) + b • (z₂ - v) := by module
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      nlinarith
    rw [Optimization.eq_metricProj_iff ⟨p, hp_mem⟩ hclosed hconv]
    refine ⟨hp_mem, fun z hz ↦ ?_⟩
    have hvp : v - p = (hval / ‖dh‖ ^ 2) • dh := by simp [p]
    have hzp : z - p = (z - v) + (hval / ‖dh‖ ^ 2) • dh := by simp [p]; abel
    rw [hvp, hzp, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ hval hdh_pos.ne']
    have hz' : ⟪dh, z - v⟫_ℝ + hval ≤ 0 := by
      simp only [H, Set.mem_ofPred_eq] at hz
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hhval.le hdh_pos.le) hz'

/-- Explicit proximal formula for `sspU` at step `k`. -/
theorem sspU_apply {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspU Y f g h zeta xi α β x₀ ω k =
      realProx (stochComponent g (zeta (ω k).1)) (α k)
        (sspIter Y f g h zeta xi α β x₀ ω k -
          α k • canonicalSubgrad (stochComponent f (zeta (ω k).1))
            (sspIter Y f g h zeta xi α β x₀ ω k)) := by
  rw [sspU_def, sspStep_def]

/-- Explicit Polyak step formula for `sspZ` at step `k`. -/
theorem sspZ_apply {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ) :
    sspZ Y f g h zeta xi α β x₀ ω k =
      let v_k := sspV Y f g h zeta xi α β x₀ ω k
      let hval := stochConstr h (xi (ω k).2) v_k
      let dh := canonicalSubgrad (stochConstr h (xi (ω k).2)) v_k
      if hval ≤ 0 then v_k else v_k - (β * hval / ‖dh‖ ^ 2) • dh := by
  rw [sspZ_def, sspV_def, sspStep_def]

/-- Trajectory specialization of `polyak_step_eq_hyperplane_proj`: when `β = 1` and
`stochConstr h (xi (ω k).2) (sspV ... ω k) > 0`, `sspZ ... 1 x₀ ω k` is the metric projection of
`v_k` onto the linearized constraint halfspace. -/
theorem sspZ_eq_hyperplane_proj {n N m : ℕ} {Ω₁ Ω₂ : Type*} (Y : Set (Vec n))
    (f g : Fin N → Vec n → ℝ) (h : Fin m → Vec n → ℝ)
    (zeta : Ω₁ → Fin N → ℝ) (xi : Ω₂ → Fin m → ℝ)
    (α : ℕ → ℝ) (x₀ : Vec n) (ω : ℕ → Ω₁ × Ω₂) (k : ℕ)
    (hhval : 0 < stochConstr h (xi (ω k).2) (sspV Y f g h zeta xi α 1 x₀ ω k)) :
    let v_k := sspV Y f g h zeta xi α 1 x₀ ω k
    let hval := stochConstr h (xi (ω k).2) v_k
    let dh := canonicalSubgrad (stochConstr h (xi (ω k).2)) v_k
    sspZ Y f g h zeta xi α 1 x₀ ω k =
      Optimization.metricProj {z : Vec n | hval + ⟪dh, z - v_k⟫_ℝ ≤ 0} v_k := by
  intro v_k hval dh
  rw [sspZ_apply]
  change (if hval ≤ 0 then v_k else v_k - (1 * hval / ‖dh‖ ^ 2) • dh) = _
  rw [ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr hhval hle).elim), one_mul]
  exact polyak_step_eq_hyperplane_proj h (xi (ω k).2) v_k dh hhval

/-! ### 3. Proximal-Subgradient Descent Recursion (Lemma 4.1) -/

/-- Convexity of `objFun f g` on `Set.univ` when all `f i` and `g i` are convex. -/
theorem convexOn_objFun {n N : ℕ} {f g : Fin N → Vec n → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) (hg : ∀ i, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (objFun f g) := by
  have hsum : ConvexOn ℝ Set.univ (fun x ↦ ∑ i : Fin N, (1 : ℝ) * (f i x + g i x)) :=
    Optimization.convexOn_finset_sum_mul convex_univ Finset.univ (fun _ _ ↦ zero_le_one)
      (fun i _ ↦ (hf i).add (hg i))
  have h1 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  convert hsum.smul h1 using 1
  ext x
  simp [objFun_apply]

/-- Closedness of `feasibleSet Y h` for closed `Y` and convex constraints `h j`. -/
theorem isClosed_feasibleSet {n m : ℕ} {Y : Set (Vec n)} (hY : IsClosed Y)
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j)) :
    IsClosed (feasibleSet Y h) := by
  have heq : feasibleSet Y h = Y ∩ ⋂ j : Fin m, {x : Vec n | h j x ≤ 0} := by
    ext x
    simp [mem_feasibleSet_iff]
  rw [heq]
  exact hY.inter (isClosed_iInter fun j ↦
    isClosed_le (ConvexOn.locallyLipschitz (hh j)).continuous continuous_const)

/-- Convexity of `feasibleSet Y h` for convex `Y` and convex constraints `h j`. -/
theorem convex_feasibleSet {n m : ℕ} {Y : Set (Vec n)} (hY : Convex ℝ Y)
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j)) :
    Convex ℝ (feasibleSet Y h) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSet_iff] at hx hy ⊢
  refine ⟨hY hx.1 hy.1 ha hb hab, fun j ↦ ?_⟩
  have hj := @(hh j).2 x trivial y trivial a b ha hb hab
  simp only [smul_eq_mul] at hj
  nlinarith [hx.2 j, hy.2 j]

/-- Closedness of `optimalSet Y f g h Fstar` when `Y` is closed and an optimal solution exists. -/
theorem isClosed_optimalSet {n N m : ℕ} {Y : Set (Vec n)} (hY : IsClosed Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar : ℝ} {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) :
    IsClosed (optimalSet Y f g h Fstar) := by
  rw [mem_optimalSet_iff, isOptimalSol_iff] at hxStar
  have heq : optimalSet Y f g h Fstar =
      feasibleSet Y h ∩ {x : Vec n | objFun f g x ≤ Fstar} := by
    ext x
    simp only [mem_optimalSet_iff, isOptimalSol_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, heq, _⟩ ↦ ⟨hx, heq.le⟩,
      fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm hle (hxStar.2.2 x hx), hxStar.2.2⟩⟩
  rw [heq]
  exact (isClosed_feasibleSet hY hh).inter
    (isClosed_le (ConvexOn.locallyLipschitz (convexOn_objFun hf hg)).continuous continuous_const)

/-- Convexity of `optimalSet Y f g h Fstar` when `Y` is convex and an optimal solution exists. -/
theorem convex_optimalSet {n N m : ℕ} {Y : Set (Vec n)} (hY : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar : ℝ} {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar) :
    Convex ℝ (optimalSet Y f g h Fstar) := by
  rw [mem_optimalSet_iff, isOptimalSol_iff] at hxStar
  intro x hx y hy a b ha hb hab
  rw [mem_optimalSet_iff, isOptimalSol_iff] at hx hy ⊢
  have hfeas : a • x + b • y ∈ feasibleSet Y h :=
    convex_feasibleSet hY hh hx.1 hy.1 ha hb hab
  refine ⟨hfeas, le_antisymm ?_ (hxStar.2.2 _ hfeas), hxStar.2.2⟩
  have hconv := @(convexOn_objFun hf hg).2 x trivial y trivial a b ha hb hab
  simp only [smul_eq_mul, hx.2.1, hy.2.1] at hconv
  rw [← add_mul, hab, one_mul] at hconv
  exact hconv

private lemma convexOn_stochComponent {n N : ℕ} {φ : Fin N → Vec n → ℝ}
    (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i)) {ζ : Fin N → ℝ} (hζ : ∀ i, 0 ≤ ζ i) :
    ConvexOn ℝ Set.univ (stochComponent φ ζ) := by
  have hsum : ConvexOn ℝ Set.univ (fun x ↦ ∑ i : Fin N, ζ i * φ i x) :=
    Optimization.convexOn_finset_sum_mul convex_univ Finset.univ (fun i _ ↦ hζ i)
      (fun i _ ↦ hφ i)
  have h1 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  convert hsum.smul h1 using 1
  ext x
  simp [stochComponent_apply]

/-- Any function on trajectories depending only on the first `M` steps is integrable on finite
product spaces. -/
theorem integrable_trajMeasure_of_prefix {Ω₁ Ω₂ E : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (M : ℕ) {Φ : (ℕ → Ω₁ × Ω₂) → E}
    (hcongr : ∀ ω ω' : ℕ → Ω₁ × Ω₂, (∀ t < M, ω t = ω' t) → Φ ω = Φ ω') :
    Integrable Φ (trajMeasure P₁ P₂) := by
  have hne₁ : Nonempty Ω₁ := Measure.nonempty_of_neZero P₁
  have hne₂ : Nonempty Ω₂ := Measure.nonempty_of_neZero P₂
  obtain ⟨d₁⟩ := hne₁
  obtain ⟨d₂⟩ := hne₂
  let r : (ℕ → Ω₁ × Ω₂) → (Fin M → Ω₁ × Ω₂) := fun ω t ↦ ω t.1
  let s : (Fin M → Ω₁ × Ω₂) → (ℕ → Ω₁ × Ω₂) :=
    fun y t ↦ if ht : t < M then y ⟨t, ht⟩ else (d₁, d₂)
  have hcomp : Φ = (Φ ∘ s) ∘ r := by
    ext ω
    exact hcongr ω (s (r ω)) fun t ht ↦ by
      dsimp only [s, r]
      rw [dite_eq_left_of_eq_true (eq_true ht)]
  have hr_meas : Measurable r := Measurable.of_eval fun t : Fin M ↦ measurable_pi_apply t.1
  have hΦs_meas : Measurable (Φ ∘ s) := Measurable.of_discrete
  have hmeas : Measurable Φ := by
    rw [hcomp]
    exact hΦs_meas.comp hr_meas
  let _ : Fintype (Fin M → Ω₁ × Ω₂) := Fintype.ofFinite _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : Fin M → Ω₁ × Ω₂, ‖Φ (s y)‖ ≤ C :=
    ⟨∑ y : Fin M → Ω₁ × Ω₂, ‖Φ (s y)‖,
      fun y ↦ Finset.single_le_sum (fun z _ ↦ norm_nonneg (Φ (s z))) (Finset.mem_univ y)⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω ↦ ?_)
  have heq : Φ ω = Φ (s (r ω)) := congrFun hcomp ω
  rw [heq]
  exact hC (r ω)

private lemma proximal_subgrad_step_bound {n : ℕ} {f_ζ g_ζ : Vec n → ℝ}
    (hf_ζ : ConvexOn ℝ Set.univ f_ζ) (hg_ζ : ConvexOn ℝ Set.univ g_ζ)
    {α_k : ℝ} (hα : 0 < α_k) (x xbar sg_ζ : Vec n)
    (hsg : sg_ζ ∈ Optimization.hilbertSubdiff g_ζ x) :
    let df_ζ := canonicalSubgrad f_ζ x
    let u := realProx g_ζ α_k (x - α_k • df_ζ)
    ‖u - xbar‖ ^ 2 ≤
      ‖x - xbar‖ ^ 2 - 2 * α_k * ((f_ζ x + g_ζ x) - (f_ζ xbar + g_ζ xbar)) +
        α_k ^ 2 * ‖df_ζ + sg_ζ‖ ^ 2 := by
  intro df_ζ u
  have hdf : df_ζ ∈ Optimization.hilbertSubdiff f_ζ x :=
    canonicalSubgrad_mem_hilbertSubdiff hf_ζ x
  have hprox : (1 / α_k) • ((x - α_k • df_ζ) - u) ∈ Optimization.hilbertSubdiff g_ζ u :=
    smul_sub_realProx_mem_hilbertSubdiff hg_ζ hα (x - α_k • df_ζ)
  rw [Optimization.mem_hilbertSubdiff_iff] at hdf hsg hprox
  have h1 := hdf xbar
  have h2 := hsg u
  have h3 := hprox xbar
  rw [real_inner_smul_left] at h3
  have h3' : ⟪(x - α_k • df_ζ) - u, xbar - u⟫_ℝ ≤ α_k * (g_ζ xbar - g_ζ u) := by
    have hmul := mul_le_mul_of_nonneg_left h3 hα.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hα.ne', one_mul] at hmul
    linarith
  have hpol : ‖u - xbar‖ ^ 2 =
      ‖(x - α_k • df_ζ) - xbar‖ ^ 2 - ‖(x - α_k • df_ζ) - u‖ ^ 2 +
        2 * ⟪(x - α_k • df_ζ) - u, xbar - u⟫_ℝ := by
    have hsub := norm_sub_sq_real ((x - α_k • df_ζ) - u) (xbar - u)
    have ha : (x - α_k • df_ζ) - u - (xbar - u) = (x - α_k • df_ζ) - xbar := by abel
    rw [ha, norm_sub_rev xbar u] at hsub
    linarith
  have hexp1 : ‖(x - α_k • df_ζ) - xbar‖ ^ 2 =
      ‖x - xbar‖ ^ 2 - 2 * α_k * ⟪df_ζ, x - xbar⟫_ℝ + α_k ^ 2 * ‖df_ζ‖ ^ 2 := by
    have hsub := norm_sub_sq_real (x - xbar) (α_k • df_ζ)
    have hb : (x - xbar) - α_k • df_ζ = (x - α_k • df_ζ) - xbar := by abel
    rw [hb, real_inner_smul_right, real_inner_comm df_ζ (x - xbar), norm_smul,
      Real.norm_of_nonneg hα.le, mul_pow] at hsub
    linarith
  have hexp2 : ‖(x - α_k • df_ζ) - u‖ ^ 2 =
      ‖u - x‖ ^ 2 + 2 * α_k * ⟪df_ζ, u - x⟫_ℝ + α_k ^ 2 * ‖df_ζ‖ ^ 2 := by
    have hadd := norm_add_sq_real (u - x) (α_k • df_ζ)
    have hc : (u - x) + α_k • df_ζ = u - (x - α_k • df_ζ) := by abel
    rw [hc, norm_sub_rev u (x - α_k • df_ζ), real_inner_smul_right,
      real_inner_comm df_ζ (u - x), norm_smul, Real.norm_of_nonneg hα.le, mul_pow] at hadd
    linarith
  have hcomp_sq : -‖u - x‖ ^ 2 - 2 * α_k * ⟪df_ζ + sg_ζ, u - x⟫_ℝ =
      α_k ^ 2 * ‖df_ζ + sg_ζ‖ ^ 2 - ‖(u - x) + α_k • (df_ζ + sg_ζ)‖ ^ 2 := by
    have hnorm := norm_add_sq_real (u - x) (α_k • (df_ζ + sg_ζ))
    rw [real_inner_smul_right, real_inner_comm (df_ζ + sg_ζ) (u - x), norm_smul,
      Real.norm_of_nonneg hα.le, mul_pow] at hnorm
    linarith
  have hinner_df : ⟪df_ζ, xbar - x⟫_ℝ = -⟪df_ζ, x - xbar⟫_ℝ := by
    rw [← neg_sub x xbar, inner_neg_right]
  have hinner_sum : ⟪df_ζ + sg_ζ, u - x⟫_ℝ = ⟪df_ζ, u - x⟫_ℝ + ⟪sg_ζ, u - x⟫_ℝ :=
    inner_add_left df_ζ sg_ζ (u - x)
  have hsq_nonneg : 0 ≤ ‖(u - x) + α_k • (df_ζ + sg_ζ)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Extension of a finite length-`M` trajectory prefix by a constant default pair `(d₁, d₂)`. -/
def extTraj {Ω₁ Ω₂ : Type*} (d₁ : Ω₁) (d₂ : Ω₂) (M : ℕ)
    (y : Fin M → Ω₁ × Ω₂) (t : ℕ) : Ω₁ × Ω₂ :=
  if ht : t < M then y ⟨t, ht⟩ else (d₁, d₂)

/-- Evaluation of `extTraj` on `Fin.snoc` strictly before the final index `s`. -/
theorem extTraj_snoc_lt {Ω₁ Ω₂ : Type*} (d₁ : Ω₁) (d₂ : Ω₂) {s : ℕ}
    (ω_prev : Fin s → Ω₁ × Ω₂) (z : Ω₁ × Ω₂) {t : ℕ} (ht : t < s) :
    extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev z) t = ω_prev ⟨t, ht⟩ := by
  dsimp only [extTraj]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt ht))]
  have hcast : (⟨t, Nat.lt_succ_of_lt ht⟩ : Fin (s + 1)) = (⟨t, ht⟩ : Fin s).castSucc := rfl
  rw [hcast, Fin.snoc_castSucc]

/-- Evaluation of `extTraj` on `Fin.snoc` at the final index `s`. -/
@[simp] theorem extTraj_snoc_self {Ω₁ Ω₂ : Type*} (d₁ : Ω₁) (d₂ : Ω₂) {s : ℕ}
    (ω_prev : Fin s → Ω₁ × Ω₂) (z : Ω₁ × Ω₂) :
    extTraj d₁ d₂ (s + 1) (Fin.snoc ω_prev z) s = z := by
  dsimp only [extTraj]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self s))]
  exact Fin.snoc_last (α := fun _ ↦ Ω₁ × Ω₂) z ω_prev

/-- One-step conditioning identity on `trajMeasure P₁ P₂` for prefix-determined functionals. -/
theorem integral_trajMeasure_ext_step {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (d₁ : Ω₁) (d₂ : Ω₂) (k : ℕ) {Φ : (ℕ → Ω₁ × Ω₂) → ℝ}
    (hcongr : ∀ ω ω' : ℕ → Ω₁ × Ω₂, (∀ t < k + 1, ω t = ω' t) → Φ ω = Φ ω') :
    ∫ ω, Φ ω ∂(trajMeasure P₁ P₂) =
      ∫ ω_prev : Fin k → Ω₁ × Ω₂, ∫ z : Ω₁ × Ω₂,
        Φ (extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev z))
        ∂(P₁.prod P₂) ∂(Measure.pi fun _ : Fin k ↦ P₁.prod P₂) := by
  have h1 : (fun ω ↦ Φ ω) =
      fun ω ↦ Φ (extTraj d₁ d₂ (k + 1) (fun t : Fin (k + 1) ↦ ω t.1)) := by
    ext ω
    exact hcongr ω _ fun t ht ↦ by
      dsimp only [extTraj]
      rw [dite_eq_left_of_eq_true (eq_true ht)]
  rw [h1]
  exact integral_trajMeasure_step P₁ P₂ k (fun y ↦ Φ (extTraj d₁ d₂ (k + 1) y))

/-- Positivity of `stochConstrB B_h xiBar` under bounded constraint subgradients and positive
sampling. -/
theorem stochConstrB_pos {n m : ℕ} [NeZero m] {Ω₂ : Type*}
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} {h : Fin m → Vec n → ℝ} {B_h : Fin m → ℝ}
    (hbdd_h : HasBoundedConstrSubgrad Y h B_h) {xi : Ω₂ → Fin m → ℝ} {xiBar : ℝ}
    (hxi : IsPositiveConstrSample P₂ xi xiBar) : 0 < stochConstrB B_h xiBar := by
  rw [stochConstrB_def]
  have hxi' := isPositiveConstrSample_def P₂ xi xiBar ▸ hxi
  have hbdd_h' := hasBoundedConstrSubgrad_def Y h B_h ▸ hbdd_h
  let _ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  have hxiBar_pos : 0 < xiBar := by
    have hint_le : ∫ ω₂, xi ω₂ 0 ∂P₂ ≤ ∫ _ : Ω₂, xiBar ∂P₂ :=
      integral_mono (μ := P₂) Integrable.of_finite Integrable.of_finite fun ω₂ ↦ (hxi'.1 ω₂ 0).2
    have hconst : ∫ _ : Ω₂, xiBar ∂P₂ = xiBar := by simp
    linarith [hxi'.2 0]
  exact mul_pos hxiBar_pos (lt_of_lt_of_le (hbdd_h' 0).1 (le_ciSup (Finite.bddAbove_range B_h) 0))

/-- Expected proximal-subgradient descent recursion for the projected iterate `v_k` under convex
components `f_i`, `g_i`, `h_j`, `HasBoundedObjGrad Y f g Fstar B L`, `IsUnbiasedObjSample P₁ zeta`,
closed convex domain `Y` with `x₀ ∈ Y`, `xStar ∈ optimalSet Y f g h Fstar`, and `α k > 0`, with
constants `B_cal = stochGradB P₁ zeta B` and `L_cal = stochGradL P₁ zeta L`. -/
theorem spg_basic_descent {n N m : ℕ} {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : Set (Vec n)} (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {f g : Fin N → Vec n → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    {h : Fin m → Vec n → ℝ} (hh : ∀ j, ConvexOn ℝ Set.univ (h j))
    {Fstar B L : ℝ} (hbdd : HasBoundedObjGrad Y f g Fstar B L)
    {zeta : Ω₁ → Fin N → ℝ} (hzeta : IsUnbiasedObjSample P₁ zeta)
    (xi : Ω₂ → Fin m → ℝ) {α : ℕ → ℝ} (β : ℝ) {x₀ : Vec n} (hx₀ : x₀ ∈ Y)
    {xStar : Vec n} (hxStar : xStar ∈ optimalSet Y f g h Fstar)
    (k : ℕ) (hα : 0 < α k) :
    let Xstar := optimalSet Y f g h Fstar
    let μ := trajMeasure P₁ P₂
    let L_cal := stochGradL P₁ zeta L
    let B_cal := stochGradB P₁ zeta B
    ∫ ω, ‖sspV Y f g h zeta xi α β x₀ ω k -
        Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ ω k)‖ ^ 2 ∂μ ≤
      ∫ ω, ‖sspIter Y f g h zeta xi α β x₀ ω k -
          Optimization.metricProj Xstar (sspIter Y f g h zeta xi α β x₀ ω k)‖ ^ 2 ∂μ -
        α k * (2 - α k * L_cal) *
          ∫ ω, (objFun f g (sspIter Y f g h zeta xi α β x₀ ω k) - Fstar) ∂μ +
        (α k) ^ 2 * B_cal ^ 2 := by
  intro Xstar μ L_cal B_cal
  rw [hasBoundedObjGrad_def] at hbdd
  rw [isUnbiasedObjSample_def] at hzeta
  have hXstar_ne : Xstar.Nonempty := ⟨xStar, hxStar⟩
  have hXstar_closed : IsClosed Xstar := isClosed_optimalSet hY_closed hf hg hh hxStar
  have hXstar_conv : Convex ℝ Xstar := convex_optimalSet hY_conv hf hg hh hxStar
  obtain ⟨d₁⟩ : Nonempty Ω₁ := Measure.nonempty_of_neZero P₁
  obtain ⟨d₂⟩ : Nonempty Ω₂ := Measure.nonempty_of_neZero P₂
  let _ : Fintype Ω₁ := Fintype.ofFinite Ω₁
  let _ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  have hX_snoc (ω_prev : Fin k → Ω₁ × Ω₂) (z : Ω₁ × Ω₂) :
      sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev z)) k =
        sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ k ω_prev) k :=
    sspIter_congr_prefix Y f g h zeta xi α β x₀ k fun t ht ↦ by
      dsimp only [extTraj]
      rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt ht)),
        dite_eq_left_of_eq_true (eq_true ht)]
      exact Fin.snoc_castSucc (α := fun _ ↦ Ω₁ × Ω₂) z ω_prev ⟨t, ht⟩
  rw [integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ k (fun ω ω' hω ↦ by
      rw [sspV_congr_prefix Y f g h zeta xi α β x₀ k fun t ht ↦ hω t (Nat.lt_succ_of_le ht)]),
    integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ k (fun ω ω' hω ↦ by
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ k fun t ht ↦ hω t (Nat.lt_succ_of_lt ht)]),
    integral_trajMeasure_ext_step P₁ P₂ d₁ d₂ k (fun ω ω' hω ↦ by
      rw [sspIter_congr_prefix Y f g h zeta xi α β x₀ k fun t ht ↦ hω t (Nat.lt_succ_of_lt ht)])]
  let ν := Measure.pi fun _ : Fin k ↦ P₁.prod P₂
  let ΨL : (Fin (k + 1) → Ω₁ × Ω₂) → ℝ := fun y ↦
    ‖sspV Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (k + 1) y) k -
      Optimization.metricProj Xstar (sspV Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (k + 1) y) k)‖ ^ 2
  let ΨD : (Fin (k + 1) → Ω₁ × Ω₂) → ℝ := fun y ↦
    ‖sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (k + 1) y) k -
      Optimization.metricProj Xstar
        (sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (k + 1) y) k)‖ ^ 2
  let ΨF : (Fin (k + 1) → Ω₁ × Ω₂) → ℝ := fun y ↦
    objFun f g (sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (k + 1) y) k) - Fstar
  change (∫ ω_prev, ∫ z, ΨL (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν) ≤
    (∫ ω_prev, ∫ z, ΨD (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν) -
      α k * (2 - α k * L_cal) * (∫ ω_prev, ∫ z, ΨF (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ∂ν) +
      (α k) ^ 2 * B_cal ^ 2
  have hstep (ω_prev : Fin k → Ω₁ × Ω₂) :
      ∫ z : Ω₁ × Ω₂, ΨL (Fin.snoc ω_prev z) ∂(P₁.prod P₂) ≤
        (∫ z : Ω₁ × Ω₂, ΨD (Fin.snoc ω_prev z) ∂(P₁.prod P₂)) -
          α k * (2 - α k * L_cal) *
            (∫ z : Ω₁ × Ω₂, ΨF (Fin.snoc ω_prev z) ∂(P₁.prod P₂)) +
          (α k) ^ 2 * B_cal ^ 2 := by
    set x_k := sspIter Y f g h zeta xi α β x₀ (extTraj d₁ d₂ k ω_prev) k
    have hx_k : x_k ∈ Y :=
      sspIter_mem hY_closed hY_conv f g h zeta xi α β hx₀ (extTraj d₁ d₂ k ω_prev) k
    set xbar_k := Optimization.metricProj Xstar x_k
    have hxbar_opt : xbar_k ∈ Xstar :=
      Optimization.metricProj_mem hXstar_ne hXstar_closed hXstar_conv x_k
    have hxbar_Y : xbar_k ∈ Y :=
      feasibleSet_subset_domain Y h (optimalSet_subset_feasibleSet Y f g h Fstar hxbar_opt)
    have hxbar_val : objFun f g xbar_k = Fstar := (mem_optimalSet_iff.mp hxbar_opt).2.1
    have hD_eval : ∫ z : Ω₁ × Ω₂, ΨD (Fin.snoc ω_prev z) ∂(P₁.prod P₂) = ‖x_k - xbar_k‖ ^ 2 := by
      simp [ΨD, x_k, xbar_k, hX_snoc]
    have hF_eval : ∫ z : Ω₁ × Ω₂, ΨF (Fin.snoc ω_prev z) ∂(P₁.prod P₂) =
        objFun f g x_k - Fstar := by
      simp [ΨF, x_k, hX_snoc]
    rw [hD_eval, hF_eval]
    have hpointwise (z : Ω₁ × Ω₂) :
        ΨL (Fin.snoc ω_prev z) ≤
          ‖x_k - xbar_k‖ ^ 2 -
            2 * α k * (stochObj f g (zeta z.1) x_k - stochObj f g (zeta z.1) xbar_k) +
            (α k) ^ 2 * (((1 / (N : ℝ)) * ∑ i : Fin N, (zeta z.1 i) ^ 2) *
              (B ^ 2 + L * (objFun f g x_k - Fstar))) := by
      set ζ := zeta z.1
      have hζ_nn : ∀ i, 0 ≤ ζ i := hzeta.1 z.1
      have hN_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      have hf_ζ : ConvexOn ℝ Set.univ (stochComponent f ζ) := convexOn_stochComponent hf hζ_nn
      have hg_ζ : ConvexOn ℝ Set.univ (stochComponent g ζ) := convexOn_stochComponent hg hζ_nn
      set df_ζ := canonicalSubgrad (stochComponent f ζ) x_k
      have hdf_mem : df_ζ ∈ TauCeti.subdifferential (innerₗ (Vec n))
          (fun x ↦ ((∑ i : Fin N, ((1 / (N : ℝ)) * ζ i) * f i x : ℝ) : EReal)) x_k := by
        have hmem := canonicalSubgrad_mem_hilbertSubdiff hf_ζ x_k
        rw [Optimization.hilbertSubdiff_def] at hmem
        have hfun : (fun x : Vec n ↦ (stochComponent f ζ x : EReal)) =
            (fun x : Vec n ↦ ((∑ i : Fin N, ((1 / (N : ℝ)) * ζ i) * f i x : ℝ) : EReal)) := by
          funext x; congr 1; simp [stochComponent_apply, Finset.mul_sum, mul_assoc]
        rwa [hfun] at hmem
      rw [Optimization.subdifferential_innerₗ_sum_mul_of_finiteDimensional
        (fun i ↦ mul_nonneg hN_nn (hζ_nn i)) hf x_k] at hdf_mem
      obtain ⟨df, hdf_i, hdf_eq⟩ := hdf_mem
      have hdf_i' : ∀ i, df i ∈ Optimization.hilbertSubdiff (f i) x_k := fun i ↦ by
        rw [Optimization.hilbertSubdiff_def]; exact hdf_i i
      let dg : Fin N → Vec n := fun i ↦ canonicalSubgrad (g i) x_k
      have hdg_i : ∀ i, dg i ∈ Optimization.hilbertSubdiff (g i) x_k :=
        fun i ↦ canonicalSubgrad_mem_hilbertSubdiff (hg i) x_k
      let sg_ζ : Vec n := ∑ i : Fin N, ((1 / (N : ℝ)) * ζ i) • dg i
      have hsg_mem : sg_ζ ∈ Optimization.hilbertSubdiff (stochComponent g ζ) x_k := by
        rw [Optimization.mem_hilbertSubdiff_iff]
        intro y
        have hinner_sum : ⟪sg_ζ, y - x_k⟫_ℝ =
            ∑ i : Fin N, ((1 / (N : ℝ)) * ζ i) * ⟪dg i, y - x_k⟫_ℝ := by
          simp only [sg_ζ, sum_inner, real_inner_smul_left]
        rw [stochComponent_apply, stochComponent_apply, hinner_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := (Optimization.mem_hilbertSubdiff_iff.mp (hdg_i i)) y
        have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg hN_nn (hζ_nn i))
        linarith [mul_assoc (1 / (N : ℝ)) (ζ i) (g i x_k), mul_assoc (1 / (N : ℝ)) (ζ i) (g i y)]
      have hgrad_sq : ‖df_ζ + sg_ζ‖ ^ 2 ≤
          ((1 / (N : ℝ)) * ∑ i : Fin N, (ζ i) ^ 2) *
            (B ^ 2 + L * (objFun f g x_k - Fstar)) := by
        have hsum_eq : df_ζ + sg_ζ = ∑ i : Fin N, ((1 / (N : ℝ)) * ζ i) • (df i + dg i) := by
          rw [hdf_eq, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (smul_add _ _ _).symm
        have htri : ‖df_ζ + sg_ζ‖ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ζ i * ‖df i + dg i‖ := by
          rw [hsum_eq, Finset.mul_sum]
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hN_nn (hζ_nn i)), mul_assoc]
        have hsq1 : ‖df_ζ + sg_ζ‖ ^ 2 ≤
            (1 / (N : ℝ)) ^ 2 * (∑ i : Fin N, ζ i * ‖df i + dg i‖) ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ζ (fun i ↦ ‖df i + dg i‖)
        calc ‖df_ζ + sg_ζ‖ ^ 2
            ≤ (1 / (N : ℝ)) ^ 2 * ((∑ i : Fin N, (ζ i) ^ 2) *
                (∑ i : Fin N, ‖df i + dg i‖ ^ 2)) :=
              hsq1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
          _ = ((1 / (N : ℝ)) * ∑ i : Fin N, (ζ i) ^ 2) *
                ((1 / (N : ℝ)) * ∑ i : Fin N, ‖df i + dg i‖ ^ 2) := by ring
          _ ≤ ((1 / (N : ℝ)) * ∑ i : Fin N, (ζ i) ^ 2) *
                (B ^ 2 + L * (objFun f g x_k - Fstar)) :=
              mul_le_mul_of_nonneg_left (hbdd.2.2 x_k hx_k df dg hdf_i' hdg_i)
                (mul_nonneg hN_nn (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      have hu_eq : sspU Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev z)) k =
          realProx (stochComponent g ζ) (α k) (x_k - α k • df_ζ) := by
        rw [sspU_apply, hX_snoc]
        have hlast : (extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev z) k).1 = z.1 := by
          simp [extTraj, Fin.snoc]
        rw [hlast]
      set v_z := sspV Y f g h zeta xi α β x₀ (extTraj d₁ d₂ (k + 1) (Fin.snoc ω_prev z)) k
      have hv_eq : v_z =
          Optimization.metricProj Y (realProx (stochComponent g ζ) (α k) (x_k - α k • df_ζ)) := by
        dsimp only [v_z]; rw [sspV_eq_metricProj, hu_eq]
      have hv_proj_le : ‖v_z - Optimization.metricProj Xstar v_z‖ ^ 2 ≤ ‖v_z - xbar_k‖ ^ 2 := by
        have hdist : Metric.infDist v_z Xstar ≤ ‖v_z - xbar_k‖ := by
          rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hxbar_opt
        rw [infDist_eq_norm_sub_metricProj hXstar_ne hXstar_closed hXstar_conv] at hdist
        exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
      have hv_nonexp : ‖v_z - xbar_k‖ ^ 2 ≤
          ‖realProx (stochComponent g ζ) (α k) (x_k - α k • df_ζ) - xbar_k‖ ^ 2 := by
        have hstep_proj := Optimization.norm_projSubgradStep_sub_le (X := Y) 0 0
          (realProx (stochComponent g ζ) (α k) (x_k - α k • df_ζ)) hxbar_Y
        rw [Optimization.projSubgradStep_zero_step, ← hv_eq, zero_smul, sub_zero] at hstep_proj
        exact pow_le_pow_left₀ (norm_nonneg _) hstep_proj 2
      have hprox_bd := proximal_subgrad_step_bound hf_ζ hg_ζ hα x_k xbar_k sg_ζ hsg_mem
      dsimp only [ΨL]
      calc ‖v_z - Optimization.metricProj Xstar v_z‖ ^ 2
          ≤ ‖realProx (stochComponent g ζ) (α k) (x_k - α k • df_ζ) - xbar_k‖ ^ 2 :=
            hv_proj_le.trans hv_nonexp
        _ ≤ ‖x_k - xbar_k‖ ^ 2 -
              2 * α k * (stochObj f g ζ x_k - stochObj f g ζ xbar_k) +
              (α k) ^ 2 * ‖df_ζ + sg_ζ‖ ^ 2 := by
            simpa only [stochObj_apply] using hprox_bd
        _ ≤ ‖x_k - xbar_k‖ ^ 2 -
              2 * α k * (stochObj f g ζ x_k - stochObj f g ζ xbar_k) +
              (α k) ^ 2 * (((1 / (N : ℝ)) * ∑ i : Fin N, (ζ i) ^ 2) *
                (B ^ 2 + L * (objFun f g x_k - Fstar))) := by
            linarith [mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg (α k))]
    have hint_le := integral_mono (μ := P₁.prod P₂) Integrable.of_finite Integrable.of_finite
      hpointwise
    have hunbiased (y : Vec n) :
        ∫ z : Ω₁ × Ω₂, stochObj f g (zeta z.1) y ∂(P₁.prod P₂) = objFun f g y := by
      rw [MeasureTheory.integral_prod _ Integrable.of_finite]
      simp_rw [show ∀ ω₁ : Ω₁, ∫ _ : Ω₂, stochObj f g (zeta ω₁) y ∂P₂ =
          stochObj f g (zeta ω₁) y by intro; simp, stochObj_apply, stochComponent_apply]
      have hlin (φ : Fin N → Vec n → ℝ) :
          ∫ ω₁ : Ω₁, (1 / (N : ℝ)) * ∑ i : Fin N, zeta ω₁ i * φ i y ∂P₁ =
            (1 / (N : ℝ)) * ∑ i : Fin N, φ i y := by
        rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_mul_const, hzeta.2 i, one_mul]
      rw [integral_add Integrable.of_finite Integrable.of_finite, hlin f, hlin g, ← mul_add,
        ← Finset.sum_add_distrib, objFun_apply]
    have hsq_factor :
        ∫ z : Ω₁ × Ω₂, ((1 / (N : ℝ)) * ∑ i : Fin N, (zeta z.1 i) ^ 2) ∂(P₁.prod P₂) =
          stochGradSqFactor P₁ zeta := by
      rw [MeasureTheory.integral_prod _ Integrable.of_finite]
      simp_rw [show ∀ ω₁ : Ω₁, ∫ _ : Ω₂, ((1 / (N : ℝ)) * ∑ i : Fin N, (zeta ω₁ i) ^ 2) ∂P₂ =
          (1 / (N : ℝ)) * ∑ i : Fin N, (zeta ω₁ i) ^ 2 by intro; simp]
      rw [integral_const_mul, stochGradSqFactor_def]
    have hfactor_nn : 0 ≤ stochGradSqFactor P₁ zeta :=
      stochGradSqFactor_def P₁ zeta ▸ mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hB_sq : B_cal ^ 2 = stochGradSqFactor P₁ zeta * B ^ 2 := by
      dsimp only [B_cal]; rw [stochGradB_def, mul_pow, Real.sq_sqrt hfactor_nn]
    have hL_eq : L_cal = stochGradSqFactor P₁ zeta * L := stochGradL_def P₁ zeta L
    have hrhs_eval :
        ∫ z : Ω₁ × Ω₂, (‖x_k - xbar_k‖ ^ 2 -
          2 * α k * (stochObj f g (zeta z.1) x_k - stochObj f g (zeta z.1) xbar_k) +
          (α k) ^ 2 * (((1 / (N : ℝ)) * ∑ i : Fin N, (zeta z.1 i) ^ 2) *
            (B ^ 2 + L * (objFun f g x_k - Fstar)))) ∂(P₁.prod P₂) =
          ‖x_k - xbar_k‖ ^ 2 -
            α k * (2 - α k * L_cal) * (objFun f g x_k - Fstar) +
            (α k) ^ 2 * B_cal ^ 2 := by
      have hc1 : ∫ _ : Ω₁ × Ω₂, ‖x_k - xbar_k‖ ^ 2 ∂(P₁.prod P₂) = ‖x_k - xbar_k‖ ^ 2 := by simp
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite,
        hc1, integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
        hunbiased x_k, hunbiased xbar_k, hxbar_val,
        integral_const_mul, integral_mul_const, hsq_factor, hB_sq, hL_eq]
      ring
    exact hint_le.trans_eq hrhs_eval
  have hint_outer := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite hstep
  have hc2 : ∫ _ : Fin k → Ω₁ × Ω₂, (α k) ^ 2 * B_cal ^ 2 ∂ν = (α k) ^ 2 * B_cal ^ 2 := by simp
  rwa [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, hc2] at hint_outer


end

end Papers.arxiv_2401_10616
