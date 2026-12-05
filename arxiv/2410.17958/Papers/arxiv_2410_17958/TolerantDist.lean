module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.NazarovConcentration
public import Papers.arxiv_2410_17958.PrelimsHaar
public import Papers.arxiv_2410_17958.Yao

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.McDiarmid.Independent

/-!
# Section 5 (Part 1): $\mathcal{D}_{\mathrm{yes}} / \mathcal{D}_{\mathrm{no}}$ Construction and
Distance to Convexity

This module formalizes §5.1–§5.2 of `arXiv:2410.17958` (`sections/tolerant.tex` and
`sections/anindya-distance-to-convexity.tex`):

* **§5.1 Setup & $\mathcal{D}_{\mathrm{yes}} / \mathcal{D}_{\mathrm{no}}$ (`tolerant.tex:10-298`)**:
  `TolerantSample`, `fairCoin1`, `fairCoinMeasure`, `tolerantMeasure`, `tolControl`, `tolAction`,
  `tolUnitVec`, `tolerantTop`, `tolerantMiddle`, `tolerantBottom`, `tolerantCurb`,
  `tolerantGapWidth`, `tolerantShell`, `flapSupport` (**Notation 23**, `notation:flap-count`),
  `tolerantYesSet`, and `tolerantNoSet`.
* **§5.2 Distance to Convexity (`anindya-distance-to-convexity.tex:3-172`)**:
  - **Proposition 21 (`prop:tolerant-yes-distance`)**: `tolerantEps1`, `prop_tolerant_yes_distance`
  - **Proposition 22 (`prop:tolerant-no-distance`)**: `tolerantEps2`, `prop_tolerant_no_distance`
  - **Parameter separation (`eq:constants`, `eq:make-me-constant`)**: both per-$n$ separation at
    $c_1 = 1/100$ (`tolerantEps_gap_paper_constants`) and uniform $n$-independent separation
    `0 < tolerantConstEps1 < tolerantConstEps2 < 1 / 2` (`tolerantConstEps_bounds`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Fair Bernoulli product measure and
$\mathcal{D}_{\mathrm{yes}} / \mathcal{D}_{\mathrm{no}}$ sample space -/

/-- Fair Bernoulli probability measure on `Bool` (`1/2` on `false`, `1/2` on `true`). -/
@[expose]
noncomputable def fairCoin1 : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance isProbabilityMeasure_fairCoin1 : IsProbabilityMeasure fairCoin1 where
  measure_univ := by
    simp only [fairCoin1, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1

theorem fairCoin1_real_singleton (b : Bool) : fairCoin1.real {b} = 1 / 2 := by
  cases b <;>
    simp [fairCoin1, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Uniform subset law on `Fin N → Bool` (`tolerant.tex:59`). -/
@[expose]
noncomputable def fairCoinMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ : Fin N ↦ fairCoin1

theorem fairCoinMeasure_eq_pi (N : ℕ) :
    fairCoinMeasure N = Measure.pi fun _ : Fin N ↦ fairCoin1 :=
  rfl

instance isProbabilityMeasure_fairCoinMeasure (N : ℕ) :
    IsProbabilityMeasure (fairCoinMeasure N) := by
  dsimp [fairCoinMeasure]
  infer_instance

/-- Coordinate-wise conditional bit-flip `(fun i ↦ xor (flips i) (P i))` preserves
`fairCoinMeasure N`. -/
theorem measurePreserving_xor_fairCoinMeasure {N : ℕ} (flips : Fin N → Bool) :
    MeasurePreserving (fun P : Fin N → Bool ↦ fun i ↦ xor (flips i) (P i))
      (fairCoinMeasure N) (fairCoinMeasure N) := by
  have h1 : ∀ b : Bool, MeasurePreserving (fun x : Bool ↦ xor b x) fairCoin1 fairCoin1 :=
    fun b ↦ by
      classical
      have hm : Measurable (fun x : Bool ↦ xor b x) := measurable_of_countable _
      refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
      cases b
      · have hid : (fun x : Bool ↦ xor false x) = id := funext fun x ↦ by cases x <;> rfl
        rw [hid, Measure.map_id]
      · rw [Measure.map_apply hm hs]
        have hsp : MeasurableSet ((fun x : Bool ↦ xor true x) ⁻¹' s) := hm hs
        simp only [fairCoin1, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hsp, smul_eq_mul]
        have hind_f (t : Set Bool) :
            t.indicator (1 : Bool → ℝ≥0∞) false = if false ∈ t then 1 else 0 := rfl
        have hind_t (t : Set Bool) :
            t.indicator (1 : Bool → ℝ≥0∞) true = if true ∈ t then 1 else 0 := rfl
        have hpre_f : false ∈ (fun x : Bool ↦ xor true x) ⁻¹' s ↔ true ∈ s := Iff.rfl
        have hpre_t : true ∈ (fun x : Bool ↦ xor true x) ⁻¹' s ↔ false ∈ s := Iff.rfl
        rw [hind_f, hind_t, hind_f, hind_t]
        simp only [hpre_f, hpre_t]
        by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
          simp only [hf, ht, ↓reduceIte] <;> ac_rfl
  exact measurePreserving_pi _ _ fun i ↦ h1 (flips i)

/-- Joint sample space `(U, g, P)` for $\mathcal{D}_{\mathrm{yes}}$ and $\mathcal{D}_{\mathrm{no}}$
on $\mathbb{R}^{n+1}$ (`tolerant.tex:285`). -/
abbrev TolerantSample (n N : ℕ) : Type :=
  OrthogonalGroup (n + 1) × (Fin N → Euc n) × (Fin N → Bool)

/-- Probability distribution over `(U, g, P)` shared by $\mathcal{D}_{\mathrm{yes}}$ and
$\mathcal{D}_{\mathrm{no}}$ (`tolerant.tex:16-60, 285`). -/
@[expose]
noncomputable def tolerantMeasure (n N : ℕ) : Measure (TolerantSample n N) :=
  (haarOrthogonal (n + 1)).prod ((nazarovDraw n N).prod (fairCoinMeasure N))

theorem tolerantMeasure_eq_prod (n N : ℕ) :
    tolerantMeasure n N =
      (haarOrthogonal (n + 1)).prod ((nazarovDraw n N).prod (fairCoinMeasure N)) :=
  rfl

instance isProbabilityMeasure_tolerantMeasure (n N : ℕ) :
    IsProbabilityMeasure (tolerantMeasure n N) := by
  dsimp [tolerantMeasure]
  infer_instance

/-! ### Control subspace $\boldsymbol{C} \cong \mathbb{R}^n$ and 1D action subspace
$\boldsymbol{A} \cong \mathbb{R}$ -/

/-- Coordinates of $x \in \mathbb{R}^{n+1}$ in the $n$-dimensional control subspace $C$ (first $n$
coordinates of $U^{-1} x$). -/
@[expose]
noncomputable def tolControl {n : ℕ} (U : OrthogonalGroup (n + 1)) : Euc (n + 1) →ₗ[ℝ] Euc n :=
  (projFirstLM (Nat.le_succ n)).comp (orthAct U).symm.toLinearMap

/-- Scalar coordinate $x_A \in \mathbb{R}$ along the 1D action subspace $A$ (last coordinate of
$U^{-1} x$, `tolerant.tex:23`). -/
@[expose]
noncomputable def tolAction {n : ℕ} (U : OrthogonalGroup (n + 1)) : Euc (n + 1) →ₗ[ℝ] ℝ where
  toFun x := ((orthAct U).symm x).ofLp (Fin.last n)
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Unit spanning vector $v \in \mathbb{S}^n$ of the 1D action subspace $A$ (`tolerant.tex:18`). -/
@[expose]
noncomputable def tolUnitVec {n : ℕ} (U : OrthogonalGroup (n + 1)) : Euc (n + 1) :=
  orthAct U (EuclideanSpace.single (Fin.last n) 1)

theorem tolUnitVec_eq_orthAct {n : ℕ} (U : OrthogonalGroup (n + 1)) :
    tolUnitVec U = orthAct U (EuclideanSpace.single (Fin.last n) 1) :=
  rfl

@[simp]
theorem norm_tolUnitVec {n : ℕ} (U : OrthogonalGroup (n + 1)) : ‖tolUnitVec U‖ = 1 := by
  simp [tolUnitVec]

/-- Isometric reconstruction `tolEmbed U xC t = xC_lifted + t • tolUnitVec U`
on $\mathbb{R}^{n+1}$. -/
@[expose]
noncomputable def tolEmbed {n : ℕ} (U : OrthogonalGroup (n + 1)) (xC : Euc n) (t : ℝ) :
    Euc (n + 1) :=
  orthAct U (WithLp.toLp 2 fun k : Fin (n + 1) ↦
    if hk : k.1 < n then xC.ofLp ⟨k.1, hk⟩ else t)

theorem tolEmbed_eq_orthAct {n : ℕ} (U : OrthogonalGroup (n + 1)) (xC : Euc n) (t : ℝ) :
    tolEmbed U xC t =
      orthAct U (WithLp.toLp 2 fun k : Fin (n + 1) ↦
        if hk : k.1 < n then xC.ofLp ⟨k.1, hk⟩ else t) :=
  rfl

@[simp]
theorem tolControl_tolEmbed {n : ℕ} (U : OrthogonalGroup (n + 1)) (xC : Euc n) (t : ℝ) :
    tolControl U (tolEmbed U xC t) = xC := by
  rw [tolControl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, tolEmbed, (orthAct U).symm_apply_apply]
  ext i
  simp [projFirstLM_apply, projFirst_ofLp]

@[simp]
theorem tolAction_tolEmbed {n : ℕ} (U : OrthogonalGroup (n + 1)) (xC : Euc n) (t : ℝ) :
    tolAction U (tolEmbed U xC t) = t := by
  rw [tolAction, LinearMap.coe_mk, AddHom.coe_mk, tolEmbed, (orthAct U).symm_apply_apply]
  simp

@[simp]
theorem tolEmbed_tolControl_tolAction {n : ℕ} (U : OrthogonalGroup (n + 1)) (x : Euc (n + 1)) :
    tolEmbed U (tolControl U x) (tolAction U x) = x := by
  apply (orthAct U).symm.injective
  rw [tolEmbed, (orthAct U).symm_apply_apply]
  ext k
  rcases Nat.lt_or_eq_of_le (Fin.is_le k) with hk | hk
  · simp [tolControl, projFirstLM_apply, projFirst_ofLp, orthAct_symm, hk]
  · have hlast : k = Fin.last n := Fin.ext hk
    subst hlast
    simp [tolAction, orthAct_symm]

theorem norm_sq_eq_tolControl_add_tolAction {n : ℕ} (U : OrthogonalGroup (n + 1))
    (x : Euc (n + 1)) :
    ‖x‖ ^ 2 = ‖tolControl U x‖ ^ 2 + (tolAction U x) ^ 2 := by
  set w := (orthAct U).symm x
  have hw : ‖x‖ = ‖w‖ := ((orthAct U).symm.norm_map x).symm
  rw [hw, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Fin.sum_univ_castSucc]
  simp only [tolControl, tolAction, projFirstLM_apply, projFirst_ofLp, w, orthAct_symm,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, Real.norm_eq_abs, sq_abs]
  congr 1

theorem tolAction_eq_inner_tolUnitVec {n : ℕ} (U : OrthogonalGroup (n + 1)) (x : Euc (n + 1)) :
    tolAction U x = ⟪tolUnitVec U, x⟫ := by
  rw [tolUnitVec, ← (orthAct U).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    EuclideanSpace.inner_single_left]
  simp [tolAction, orthAct_symm]

@[fun_prop]
theorem continuous_tolControl_uncurry (n : ℕ) :
    Continuous fun p : OrthogonalGroup (n + 1) × Euc (n + 1) ↦ tolControl p.1 p.2 := by
  have hsymm : Continuous fun p : OrthogonalGroup (n + 1) × Euc (n + 1) ↦
      (orthAct p.1).symm p.2 := by
    have heq : (fun p : OrthogonalGroup (n + 1) × Euc (n + 1) ↦ (orthAct p.1).symm p.2) =
        fun p ↦ orthAct p.1⁻¹ p.2 := funext fun p ↦ by rw [orthAct_symm]
    rw [heq]
    exact (continuous_orthAct_uncurry (n + 1)).comp (continuous_fst.inv.prodMk continuous_snd)
  exact (continuous_projFirst (Nat.le_succ n)).comp hsymm

@[fun_prop]
theorem continuous_tolAction_uncurry (n : ℕ) :
    Continuous fun p : OrthogonalGroup (n + 1) × Euc (n + 1) ↦ tolAction p.1 p.2 := by
  have heq : (fun p : OrthogonalGroup (n + 1) × Euc (n + 1) ↦ tolAction p.1 p.2) =
      fun p ↦ ⟪orthAct p.1 (EuclideanSpace.single (Fin.last n) 1), p.2⟫ :=
    funext fun p ↦ tolAction_eq_inner_tolUnitVec p.1 p.2
  rw [heq]
  exact Continuous.inner
    ((continuous_orthAct_uncurry (n + 1)).comp (continuous_fst.prodMk continuous_const))
    continuous_snd

/-- For any fixed $U \in O(n + 1)$, `(tolControl U, tolAction U)` pushes `gaussianMeasure (n + 1)`
to `(gaussianMeasure n).prod (gaussianReal 0 1)`. -/
theorem measurePreserving_tolControl_prod_tolAction {n : ℕ} (U : OrthogonalGroup (n + 1)) :
    MeasurePreserving (fun x : Euc (n + 1) ↦ (tolControl U x, tolAction U x))
      (gaussianMeasure (n + 1)) ((gaussianMeasure n).prod (gaussianReal 0 1)) := by
  let e1 : Euc (n + 1 - n) → ℝ := fun z ↦ z.ofLp ⟨0, by omega⟩
  have he1_eq : e1 = fun z ↦ ⟪EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), z⟫ := by
    funext z
    simp [e1, EuclideanSpace.inner_single_left]
  have he1_mp : MeasurePreserving e1 (gaussianMeasure (n + 1 - n)) (gaussianReal 0 1) := by
    refine ⟨by rw [he1_eq]; fun_prop, ?_⟩
    rw [he1_eq, gaussianMeasure_eq_stdGaussian, stdGaussian_map_inner]
    simp
  let splitStd : Euc (n + 1) → Euc n × Euc (n + 1 - n) := fun w ↦
    (projFirst (Nat.le_succ n) w,
      WithLp.toLp 2 fun j : Fin (n + 1 - n) ↦ w.ofLp ⟨n + j.1, by omega⟩)
  have hm_split : Measurable splitStd := by
    refine Measurable.prodMk (measurable_projFirst (Nat.le_succ n)) ?_
    let L : Euc (n + 1) →ₗ[ℝ] Euc (n + 1 - n) :=
      { toFun := fun w ↦ WithLp.toLp 2 fun j : Fin (n + 1 - n) ↦ w.ofLp ⟨n + j.1, by omega⟩
        map_add' := fun x y ↦ by ext j; simp
        map_smul' := fun r x ↦ by ext j; simp }
    exact L.continuous_of_finiteDimensional.measurable
  have hsplit_mp : MeasurePreserving splitStd (gaussianMeasure (n + 1))
      ((gaussianMeasure n).prod (gaussianMeasure (n + 1 - n))) := by
    have hemb := measurePreserving_splitGaussian (Nat.le_succ n)
    refine ⟨hm_split, ?_⟩
    have hinv : splitStd ∘ (fun p : Euc n × Euc (n + 1 - n) ↦
        embedSlice (Nat.le_succ n) p.1 p.2) = id := by
      funext p
      ext i
      · simp [splitStd, embedSlice_ofLp]
      · simp [splitStd, embedSlice_ofLp]
    rw [← hemb.map_eq, Measure.map_map hm_split hemb.measurable, hinv, Measure.map_id]
  have hcomp : (fun x : Euc (n + 1) ↦ (tolControl U x, tolAction U x)) =
      Prod.map id e1 ∘ splitStd ∘ orthAct U⁻¹ := by
    funext x
    ext i
    · simp [splitStd, tolControl, projFirstLM_apply, orthAct_symm]
    · simp only [splitStd, e1, tolAction, orthAct_symm, Function.comp_apply, Prod.map_snd,
        LinearMap.coe_mk, AddHom.coe_mk]
      rfl
  rw [hcomp]
  exact ((MeasurePreserving.id (gaussianMeasure n)).prod he1_mp).comp
    (hsplit_mp.comp (measurePreserving_orthAct_gaussian U⁻¹))

/-! ### Action intervals `Top`, `Middle`, `Bottom`, `Curb`, and shell `Shell_{n+1}` -/

/-- Symmetry of the standard Gaussian quantile: $\Phi^{-1}(1 - \alpha) = -\Phi^{-1}(\alpha)$ for
$\alpha \in (0, 1)$. -/
theorem gaussianQuantile_one_sub {α : ℝ} (hα : α ∈ Ioo 0 1) :
    gaussianQuantile (1 - α) = -gaussianQuantile α := by
  have h1α : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  apply (strictMono_cdf_gaussianReal 0 one_ne_zero).injective
  rw [cdf_gaussianQuantile h1α, cdf_gaussianReal_neg one_ne_zero, cdf_gaussianQuantile hα]

/-- Region $\mathrm{Top} := (-\infty, \Phi^{-1}((1 - 2c_2)/3))$
(`anindya-indistinguishability.tex:22`). -/
@[expose]
noncomputable def tolerantTop (c₂ : ℝ) : Set ℝ :=
  Iio (gaussianQuantile ((1 - 2 * c₂) / 3))

theorem mem_tolerantTop_iff {c₂ t : ℝ} :
    t ∈ tolerantTop c₂ ↔ t < gaussianQuantile ((1 - 2 * c₂) / 3) :=
  Iff.rfl

/-- Region $\mathrm{Middle} := (\Phi^{-1}((1 + c_2)/3), \Phi^{-1}((2 - c_2)/3))$
(`tolerant.tex:294`,
`anindya-indistinguishability.tex:23`). -/
@[expose]
noncomputable def tolerantMiddle (c₂ : ℝ) : Set ℝ :=
  Ioo (gaussianQuantile ((1 + c₂) / 3)) (gaussianQuantile ((2 - c₂) / 3))

theorem mem_tolerantMiddle_iff {c₂ t : ℝ} :
    t ∈ tolerantMiddle c₂ ↔
      gaussianQuantile ((1 + c₂) / 3) < t ∧ t < gaussianQuantile ((2 - c₂) / 3) :=
  Iff.rfl

/-- Region $\mathrm{Bottom} := (\Phi^{-1}((2 + 2c_2)/3), \infty)$
(`anindya-indistinguishability.tex:24`). -/
@[expose]
noncomputable def tolerantBottom (c₂ : ℝ) : Set ℝ :=
  Ioi (gaussianQuantile ((2 + 2 * c₂) / 3))

theorem mem_tolerantBottom_iff {c₂ t : ℝ} :
    t ∈ tolerantBottom c₂ ↔ gaussianQuantile ((2 + 2 * c₂) / 3) < t :=
  Iff.rfl

/-- Region $\mathrm{Curb}$ (`tolerant.tex:42-46`). -/
@[expose]
noncomputable def tolerantCurb (c₂ : ℝ) : Set ℝ :=
  Icc (gaussianQuantile ((1 - 2 * c₂) / 3)) (gaussianQuantile ((1 + c₂) / 3)) ∪
    Icc (gaussianQuantile ((2 - c₂) / 3)) (gaussianQuantile ((2 + 2 * c₂) / 3))

/-- Curb interval width $\rho(c_2) := \Phi^{-1}((1 + c_2)/3) - \Phi^{-1}((1 - 2c_2)/3)$
(`anindya-indistinguishability.tex:95`). -/
@[expose]
noncomputable def tolerantGapWidth (c₂ : ℝ) : ℝ :=
  gaussianQuantile ((1 + c₂) / 3) - gaussianQuantile ((1 - 2 * c₂) / 3)

theorem tolerantQuantile_order {c₂ : ℝ} (hc0 : 0 < c₂) (hc1 : c₂ < 1 / 2) :
    gaussianQuantile ((1 - 2 * c₂) / 3) < gaussianQuantile ((1 + c₂) / 3) ∧
    gaussianQuantile ((1 + c₂) / 3) < 0 ∧
    gaussianQuantile ((2 - c₂) / 3) = -gaussianQuantile ((1 + c₂) / 3) ∧
    gaussianQuantile ((2 + 2 * c₂) / 3) = -gaussianQuantile ((1 - 2 * c₂) / 3) ∧
    0 < tolerantGapWidth c₂ := by
  have h1 : (1 - 2 * c₂) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 : (1 + c₂) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt1 : gaussianQuantile ((1 - 2 * c₂) / 3) < gaussianQuantile ((1 + c₂) / 3) :=
    strictMonoOn_gaussianQuantile h1 h2 (by linarith)
  have hlt0 : gaussianQuantile ((1 + c₂) / 3) < 0 := by
    rw [← gaussianQuantile_half]
    exact strictMonoOn_gaussianQuantile h2 ⟨by norm_num, by norm_num⟩ (by linarith)
  have hsym1 : gaussianQuantile ((2 - c₂) / 3) = -gaussianQuantile ((1 + c₂) / 3) := by
    rw [show (2 - c₂) / 3 = 1 - (1 + c₂) / 3 by ring, gaussianQuantile_one_sub h2]
  have hsym2 : gaussianQuantile ((2 + 2 * c₂) / 3) = -gaussianQuantile ((1 - 2 * c₂) / 3) := by
    rw [show (2 + 2 * c₂) / 3 = 1 - (1 - 2 * c₂) / 3 by ring, gaussianQuantile_one_sub h1]
  exact ⟨hlt1, hlt0, hsym1, hsym2, sub_pos.2 hlt1⟩

theorem tolerantRegions_partition {c₂ : ℝ} (hc0 : 0 < c₂) (hc1 : c₂ < 1 / 2) (t : ℝ) :
    t ∈ tolerantCurb c₂ ↔
      ¬ (t ∈ tolerantTop c₂ ∨ t ∈ tolerantMiddle c₂ ∨ t ∈ tolerantBottom c₂) := by
  obtain ⟨hq12, hq20, hsym1, hsym2, _⟩ := tolerantQuantile_order hc0 hc1
  dsimp [tolerantCurb, tolerantTop, tolerantMiddle, tolerantBottom]
  rw [hsym1, hsym2]
  simp only [mem_union, mem_Icc, mem_Iio, mem_Ioo, mem_Ioi, not_or, not_lt, not_and_or]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, Or.inl (by linarith), by linarith⟩
    · exact ⟨by linarith, Or.inr h1, h2⟩
  · rintro ⟨hge1, hmid, hle4⟩
    rcases hmid with hle2 | hge3
    · exact Or.inl ⟨hge1, hle2⟩
    · exact Or.inr ⟨hge3, hle4⟩

/-- Exact univariate Gaussian measures of `Top`, `Middle`, `Bottom`, and `Curb`. -/
theorem gaussianReal_tolerantRegions {c₂ : ℝ} (hc0 : 0 < c₂) (hc1 : c₂ < 1 / 2) :
    (gaussianReal 0 1).real (tolerantTop c₂) = (1 - 2 * c₂) / 3 ∧
    (gaussianReal 0 1).real (tolerantMiddle c₂) = (1 - 2 * c₂) / 3 ∧
    (gaussianReal 0 1).real (tolerantBottom c₂) = (1 - 2 * c₂) / 3 ∧
    (gaussianReal 0 1).real (tolerantCurb c₂) = 2 * c₂ := by
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  obtain ⟨hq12, hq20, hsym1, hsym2, _⟩ := tolerantQuantile_order hc0 hc1
  have ha1 : (1 - 2 * c₂) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha2 : (1 + c₂) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha3 : (2 - c₂) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ha4 : (2 + 2 * c₂) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hIio_eq : ∀ z : ℝ, (gaussianReal 0 1).real (Iio z) = cdf (gaussianReal 0 1) z := fun z ↦ by
    have hz0 : (gaussianReal 0 1).real {z} = 0 := by simp [measureReal_def]
    rw [cdf_eq_real, ← Iio_union_right,
      measureReal_union (Set.disjoint_singleton_right.2 (lt_irrefl z))
      (measurableSet_singleton z), hz0, add_zero]
  have hTop : (gaussianReal 0 1).real (tolerantTop c₂) = (1 - 2 * c₂) / 3 := by
    rw [tolerantTop, hIio_eq, cdf_gaussianQuantile ha1]
  have hBot : (gaussianReal 0 1).real (tolerantBottom c₂) = (1 - 2 * c₂) / 3 := by
    rw [tolerantBottom, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      cdf_gaussianQuantile ha4]
    ring
  have hMid : (gaussianReal 0 1).real (tolerantMiddle c₂) = (1 - 2 * c₂) / 3 := by
    dsimp [tolerantMiddle]
    have hlt23 : gaussianQuantile ((1 + c₂) / 3) < gaussianQuantile ((2 - c₂) / 3) := by linarith
    have hun : Iic (gaussianQuantile ((1 + c₂) / 3)) ∪
        Ioo (gaussianQuantile ((1 + c₂) / 3)) (gaussianQuantile ((2 - c₂) / 3)) =
        Iio (gaussianQuantile ((2 - c₂) / 3)) := Iic_union_Ioo_eq_Iio hlt23
    have hd : Disjoint (Iic (gaussianQuantile ((1 + c₂) / 3)))
        (Ioo (gaussianQuantile ((1 + c₂) / 3)) (gaussianQuantile ((2 - c₂) / 3))) :=
      Set.disjoint_left.2 fun x hx1 hx2 ↦ not_lt.2 hx1 hx2.1
    have htr := congrArg (gaussianReal 0 1).real hun
    rw [measureReal_union hd measurableSet_Ioo, ← cdf_eq_real, hIio_eq,
      cdf_gaussianQuantile ha2, cdf_gaussianQuantile ha3] at htr
    linarith
  have hCurb : (gaussianReal 0 1).real (tolerantCurb c₂) = 2 * c₂ := by
    have hcompl : tolerantCurb c₂ = (tolerantTop c₂ ∪ tolerantMiddle c₂ ∪ tolerantBottom c₂)ᶜ := by
      ext t
      simp only [mem_compl_iff, mem_union]
      rw [or_assoc]
      exact tolerantRegions_partition hc0 hc1 t
    have hd_TM : Disjoint (tolerantTop c₂) (tolerantMiddle c₂) :=
      Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        dsimp [tolerantTop, tolerantMiddle] at hx1 hx2
        simp only [mem_Iio, mem_Ioo] at hx1 hx2
        linarith
    have hd_TMB : Disjoint (tolerantTop c₂ ∪ tolerantMiddle c₂) (tolerantBottom c₂) :=
      Set.disjoint_left.2 fun x hx1 hx2 ↦ by
        dsimp [tolerantTop, tolerantMiddle, tolerantBottom] at hx1 hx2
        simp only [mem_union, mem_Iio, mem_Ioo, mem_Ioi] at hx1 hx2
        rw [hsym1] at hx1
        rw [hsym2] at hx2
        rcases hx1 with h | ⟨_, h⟩ <;> linarith
    have hm_union : MeasurableSet (tolerantTop c₂ ∪ tolerantMiddle c₂ ∪ tolerantBottom c₂) :=
      (measurableSet_Iio.union measurableSet_Ioo).union measurableSet_Ioi
    have hm_B : MeasurableSet (tolerantBottom c₂) := measurableSet_Ioi
    have hm_M : MeasurableSet (tolerantMiddle c₂) := measurableSet_Ioo
    rw [hcompl, probReal_compl_eq_one_sub hm_union,
      measureReal_union hd_TMB hm_B, measureReal_union hd_TM hm_M,
      hTop, hMid, hBot]
    ring
  exact ⟨hTop, hMid, hBot, hCurb⟩

/-- Any two points lying in distinct regions among `Top`, `Middle`, `Bottom` are separated by at
least $\rho(c_2) = \mathrm{tolerantGapWidth}\ c_2$ (`eq:diamond`,
`anindya-indistinguishability.tex:100-102`). -/
theorem tolerantGapWidth_le_abs_sub {c₂ : ℝ} (hc0 : 0 < c₂) (hc1 : c₂ < 1 / 2) {s t : ℝ}
    (hsep : (s ∈ tolerantTop c₂ ∧ (t ∈ tolerantMiddle c₂ ∨ t ∈ tolerantBottom c₂)) ∨
      (s ∈ tolerantMiddle c₂ ∧ (t ∈ tolerantTop c₂ ∨ t ∈ tolerantBottom c₂)) ∨
      (s ∈ tolerantBottom c₂ ∧ (t ∈ tolerantTop c₂ ∨ t ∈ tolerantMiddle c₂))) :
    tolerantGapWidth c₂ ≤ |s - t| := by
  obtain ⟨hq12, hq20, hsym1, hsym2, _⟩ := tolerantQuantile_order hc0 hc1
  dsimp [tolerantTop, tolerantMiddle, tolerantBottom, tolerantGapWidth] at hsep ⊢
  simp only [mem_Iio, mem_Ioo, mem_Ioi] at hsep
  rw [hsym1, hsym2] at hsep
  rcases hsep with ⟨hs, ht | ht⟩ | ⟨⟨hs1, hs2⟩, ht | ht⟩ | ⟨hs, ht | ⟨ht1, ht2⟩⟩ <;>
    rw [le_abs]
  · right; linarith
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith
  · left; linarith

/-- Spherical shell $\mathrm{Shell}_{n+1} := \{x \in \mathbb{R}^{n+1} : \|x\| \in I\}$ where
$I = [\sqrt{n+1} - \sqrt{2\ln(2/\tau)}, \sqrt{n+1} + \sqrt{2\ln(2/\tau)}]$
(`tolerant.tex:50-58`). -/
@[expose]
def tolerantShell (n : ℕ) (τ : ℝ) : Set (Euc (n + 1)) :=
  {x | √((n + 1 : ℕ) : ℝ) - √(2 * Real.log (2 / τ)) ≤ ‖x‖ ∧
    ‖x‖ ≤ √((n + 1 : ℕ) : ℝ) + √(2 * Real.log (2 / τ))}

theorem measurableSet_tolerantShell (n : ℕ) (τ : ℝ) : MeasurableSet (tolerantShell n τ) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- Under $x \sim N(0, I_{n+1})$, $\Pr[x \notin \mathrm{Shell}_{n+1}] \le \tau$ once
$\sqrt{n + 1} \ge 4 \sqrt{2 \ln(2 / \tau)}$ (`tolerant.tex:53`). -/
theorem prob_compl_tolerantShell_le {n : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hn : 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ)) :
    (gaussianMeasure (n + 1)).real (tolerantShell n τ)ᶜ ≤ τ := by
  set m : ℕ := n + 1
  have hm1 : 1 ≤ m := Nat.succ_pos n
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  set t : ℝ := Real.log (2 / τ)
  have ht_pos : 0 < t := Real.log_pos (by rw [one_lt_div hτ0]; linarith)
  set s : ℝ := √(2 * t)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hexp_t : Real.exp (-t) = τ / 2 := by
    dsimp [t]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let Low : Set (Euc m) := {x | ‖x‖ ^ 2 - (m : ℝ) ≤ -2 * √((m : ℝ) * t)}
  let High : Set (Euc m) := {x | 2 * √((m : ℝ) * t) + 2 * t ≤ ‖x‖ ^ 2 - (m : ℝ)}
  have hsub : (tolerantShell n τ)ᶜ ⊆ Low ∪ High := fun x hx ↦ by
    simp only [tolerantShell, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hx
    have hs2 : s ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
    have hsm2 : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have hmt : √(2 : ℝ) * √((m : ℝ) * t) = √(m : ℝ) * s := by
      dsimp [s]
      rw [← Real.sqrt_mul two_pos.le, ← Real.sqrt_mul hm_pos.le]
      congr 1; ring
    have hsq2 : √(2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    rcases hx with hlt | hgt
    · left
      change ‖x‖ ^ 2 - (m : ℝ) ≤ -2 * √((m : ℝ) * t)
      have hsq := mul_self_le_mul_self (norm_nonneg x) hlt.le
      -- `(√m - s)^2 = m - 2 s √m + s^2`, and `s ≤ √m / 4` implies `2 s √m - s^2 ≥ (7/4) s √m ≥ 2
      -- √(m t)`!
      have hs_le : s ≤ √(m : ℝ) / 4 := by dsimp [s, t]; linarith
      have h1 : ‖x‖ ^ 2 ≤ (m : ℝ) - 2 * √(m : ℝ) * s + s ^ 2 := by nlinarith [hsm2]
      have h2 : s ^ 2 ≤ (1 / 4) * √(m : ℝ) * s := by nlinarith
      have h3 : 2 * √((m : ℝ) * t) ≤ (3 / 2) * √(m : ℝ) * s := by
        have hsq2_lb : (4 / 3 : ℝ) ≤ √(2 : ℝ) := by
          rw [Real.le_sqrt (by norm_num) two_pos.le]; norm_num
        nlinarith [hmt, Real.sqrt_nonneg ((m : ℝ) * t)]
      linarith
    · right
      change 2 * √((m : ℝ) * t) + 2 * t ≤ ‖x‖ ^ 2 - (m : ℝ)
      have hsq := mul_self_lt_mul_self (by positivity) hgt
      have h1 : (m : ℝ) + 2 * √(m : ℝ) * s + s ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hsm2]
      have h2 : √((m : ℝ) * t) ≤ √(m : ℝ) * s := by
        have hsq2_ge1 : (1 : ℝ) ≤ √(2 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
        nlinarith [hmt, Real.sqrt_nonneg ((m : ℝ) * t)]
      linarith
  have hlaw : (gaussianMeasure m).map (fun x : Euc m ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure m := by
    rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
      finrank_euclideanSpace_fin]
  have hbL : (gaussianMeasure m).real Low ≤ τ / 2 := by
    have hpre : Low = (fun x : Euc m ↦ ‖x‖ ^ 2) ⁻¹'
        {y : ℝ | y - (m : ℝ) ≤ -2 * √((m : ℝ) * t)} := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop)
      (measurableSet_le (by fun_prop) measurable_const), hlaw]
    exact (chiSquared_lower_tail hm1 ht_pos).trans_eq hexp_t
  have hbH : (gaussianMeasure m).real High ≤ τ / 2 := by
    have hpre : High = (fun x : Euc m ↦ ‖x‖ ^ 2) ⁻¹'
        {y : ℝ | 2 * √((m : ℝ) * t) + 2 * t ≤ y - (m : ℝ)} := rfl
    rw [hpre, ← map_measureReal_apply (by fun_prop)
      (measurableSet_le measurable_const (by fun_prop)), hlaw]
    exact (chiSquared_upper_tail hm1 ht_pos).trans_eq hexp_t
  calc (gaussianMeasure m).real (tolerantShell n τ)ᶜ
      ≤ (gaussianMeasure m).real Low + (gaussianMeasure m).real High :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ τ / 2 + τ / 2 := add_le_add hbL hbH
    _ = τ := add_halves τ

/-- Control-norm lower tail $\Pr_{y \sim N(0, I_n)}[\|y\| < \sqrt{n + 1} - \sqrt{2 \ln(2 / \tau)}]
\le \tau / 2$ (`anindya-distance-to-convexity.tex:87`). -/
theorem prob_norm_lt_shellLow_le {n : ℕ} (hn1 : 1 ≤ n) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 2 / Real.exp 2) (hn : 8 * √(2 * Real.log (2 / τ)) ≤ √(n : ℝ)) :
    (gaussianMeasure n).real
      {y : Euc n | ‖y‖ < √((n + 1 : ℕ) : ℝ) - √(2 * Real.log (2 / τ))} ≤ τ / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  set t : ℝ := Real.log (2 / τ)
  have ht_ge2 : 2 ≤ t := by
    dsimp [t]
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hτ0]
    linarith [(le_div_iff₀ (Real.exp_pos 2)).1 hτ1]
  set s : ℝ := √(2 * t)
  have hs_ge2 : 2 ≤ s := by
    dsimp [s]; rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hexp_t : Real.exp (-t) = τ / 2 := by
    dsimp [t]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hsub : {y : Euc n | ‖y‖ < √((n + 1 : ℕ) : ℝ) - s} ⊆
      {y : Euc n | ‖y‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} := fun y hy ↦ by
    change ‖y‖ < _ at hy
    have hsn_ge16 : 16 ≤ √(n : ℝ) := by dsimp [s, t] at hn; linarith
    have hsn1_le : √((n + 1 : ℕ) : ℝ) ≤ √(n : ℝ) + 1 / 4 := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt hn_pos.le]; push_cast; linarith
    have hy' : ‖y‖ ≤ √(n : ℝ) - (s - 1 / 4) := by linarith
    have hsq := mul_self_le_mul_self (norm_nonneg y) hy'
    have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hnt : √(2 : ℝ) * √((n : ℝ) * t) = √(n : ℝ) * s := by
      dsimp [s]; rw [← Real.sqrt_mul two_pos.le, ← Real.sqrt_mul hn_pos.le]; congr 1; ring
    have hsq2_lb : (4 / 3 : ℝ) ≤ √(2 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) two_pos.le]; norm_num
    have h1 : 2 * √((n : ℝ) * t) ≤ (3 / 2) * s * √(n : ℝ) := by
      nlinarith [hnt, Real.sqrt_nonneg ((n : ℝ) * t)]
    have hs_sub : (7 / 8 : ℝ) * s ≤ s - 1 / 4 := by linarith
    have h2 : (s - 1 / 4) ^ 2 ≤ (1 / 8) * s * √(n : ℝ) := by
      have : s ≤ (1 / 8) * √(n : ℝ) := by dsimp [s, t] at hn ⊢; linarith
      nlinarith
    change ‖y‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)
    nlinarith
  have hlaw : (gaussianMeasure n).map (fun y : Euc n ↦ ‖y‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure n := by
    rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
      finrank_euclideanSpace_fin]
  refine (measureReal_mono hsub).trans ?_
  have hpre : {y : Euc n | ‖y‖ ^ 2 - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} =
      (fun y : Euc n ↦ ‖y‖ ^ 2) ⁻¹' {z : ℝ | z - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} := rfl
  rw [hpre, ← map_measureReal_apply (by fun_prop)
    (measurableSet_le (by fun_prop) measurable_const), hlaw]
  exact (chiSquared_lower_tail hn1 (by linarith)).trans_eq hexp_t

/-! ### Notation 23 (`notation:flap-count`) and
$\mathcal{D}_{\mathrm{yes}} / \mathcal{D}_{\mathrm{no}}$ sets -/

/-- **Notation 23 (`notation:flap-count`, `anindya-indistinguishability.tex:13-17`)**:
$S_B(x) := \{\ell \in [N] : x_C \in F_\ell\}$. -/
@[expose]
noncomputable def flapSupport {n N : ℕ} (r : ℝ) (U : OrthogonalGroup (n + 1))
    (g : Fin N → Euc n) (x : Euc (n + 1)) : Finset (Fin N) :=
  @Finset.filter _ (fun ℓ : Fin N ↦ tolControl U x ∈ nazarovFlap r (g ℓ))
    (Classical.decPred _) Finset.univ

theorem flapSupport_eq_of_tolControl_eq {n N : ℕ} (r : ℝ) (U : OrthogonalGroup (n + 1))
    (g : Fin N → Euc n) {x y : Euc (n + 1)} (h : tolControl U x = tolControl U y) :
    flapSupport r U g x = flapSupport r U g y := by
  rw [flapSupport, flapSupport, h]

theorem flapSupport_eq_singleton_iff {n N : ℕ} {r : ℝ} {U : OrthogonalGroup (n + 1)}
    {g : Fin N → Euc n} {x : Euc (n + 1)} {ℓ : Fin N} :
    flapSupport r U g x = {ℓ} ↔ tolControl U x ∈ nazarovUniqueFlap r g ℓ := by
  classical
  constructor
  · intro h
    have hmem : ∀ j : Fin N, tolControl U x ∈ nazarovFlap r (g j) ↔ j = ℓ := fun j ↦ by
      have hj := Finset.ext_iff.1 h j
      simpa [flapSupport] using hj
    refine ⟨(hmem ℓ).2 rfl, fun hother ↦ ?_⟩
    obtain ⟨j, hj, hfj⟩ := Set.mem_iUnion₂.1 hother
    exact (Finset.mem_erase.1 hj).1 ((hmem j).1 hfj)
  · rintro ⟨hℓ, hno⟩
    ext j
    simp only [flapSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun hfj ↦ by
      by_contra hj
      exact hno (Set.mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, hfj⟩),
      fun hj ↦ hj ▸ hℓ⟩

/-- Yes-set $f_{\mathrm{yes}} \subseteq \mathbb{R}^{n+1}$ drawn from $\mathcal{D}_{\mathrm{yes}}$
(`tolerant.tex:64-72, 287`): equals $1$ on $\mathrm{Shell}_{n+1} \cap B$ and on
$\mathrm{Shell}_{n+1} \cap U_i \cap \{x_A \notin \mathrm{Curb}\}$ for $i \notin P$ (`P i =
  false`). -/
@[expose]
def tolerantYesSet {n N : ℕ} (r c₂ τ : ℝ) (ω : TolerantSample n N) : Set (Euc (n + 1)) :=
  {x | x ∈ tolerantShell n τ ∧
    (tolControl ω.1 x ∈ nazarovBody r ω.2.1 ∨
      ∃ i : Fin N, ω.2.2 i = false ∧ tolControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i ∧
        tolAction ω.1 x ∉ tolerantCurb c₂)}

theorem mem_tolerantYesSet_iff {n N : ℕ} {r c₂ τ : ℝ} {ω : TolerantSample n N}
    {x : Euc (n + 1)} :
    x ∈ tolerantYesSet r c₂ τ ω ↔
      x ∈ tolerantShell n τ ∧
        (tolControl ω.1 x ∈ nazarovBody r ω.2.1 ∨
          ∃ i : Fin N, ω.2.2 i = false ∧ tolControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i ∧
            tolAction ω.1 x ∉ tolerantCurb c₂) :=
  Iff.rfl

/-- No-set $f_{\mathrm{no}} \subseteq \mathbb{R}^{n+1}$ drawn from $\mathcal{D}_{\mathrm{no}}$
(`tolerant.tex:64-72, 288-295`): agrees with `tolerantYesSet` outside $0^\star / 1^\star$, while on
$\mathrm{Shell}_{n+1} \cap U_i \cap \{x_A \notin \mathrm{Curb}\}$ it sets $0^\star$ (`P i = true`)
to $\mathbf{1}[x_A \notin \mathrm{Middle}]$ and $1^\star$ (`P i = false`) to
$\mathbf{1}[x_A \in \mathrm{Middle}]$. -/
@[expose]
def tolerantNoSet {n N : ℕ} (r c₂ τ : ℝ) (ω : TolerantSample n N) : Set (Euc (n + 1)) :=
  {x | x ∈ tolerantShell n τ ∧
    (tolControl ω.1 x ∈ nazarovBody r ω.2.1 ∨
      ∃ i : Fin N, tolControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i ∧
        tolAction ω.1 x ∉ tolerantCurb c₂ ∧
        ((ω.2.2 i = true ∧ tolAction ω.1 x ∉ tolerantMiddle c₂) ∨
          (ω.2.2 i = false ∧ tolAction ω.1 x ∈ tolerantMiddle c₂)))}

theorem mem_tolerantNoSet_iff {n N : ℕ} {r c₂ τ : ℝ} {ω : TolerantSample n N}
    {x : Euc (n + 1)} :
    x ∈ tolerantNoSet r c₂ τ ω ↔
      x ∈ tolerantShell n τ ∧
        (tolControl ω.1 x ∈ nazarovBody r ω.2.1 ∨
          ∃ i : Fin N, tolControl ω.1 x ∈ nazarovUniqueFlap r ω.2.1 i ∧
            tolAction ω.1 x ∉ tolerantCurb c₂ ∧
            ((ω.2.2 i = true ∧ tolAction ω.1 x ∉ tolerantMiddle c₂) ∨
              (ω.2.2 i = false ∧ tolAction ω.1 x ∈ tolerantMiddle c₂))) :=
  Iff.rfl

theorem measurableSet_uncurry_tolerantYesSet (n N : ℕ) (r c₂ τ : ℝ) :
    MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ tolerantYesSet r c₂ τ p.1} := by
  have hmC : Continuous fun p : TolerantSample n N × Euc (n + 1) ↦ tolControl p.1.1 p.2 :=
    (continuous_tolControl_uncurry n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hmA : Continuous fun p : TolerantSample n N × Euc (n + 1) ↦ tolAction p.1.1 p.2 :=
    (continuous_tolAction_uncurry n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hSh : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ tolerantShell n τ} :=
    (measurableSet_tolerantShell n τ).preimage measurable_snd
  have hB : MeasurableSet
      {p : TolerantSample n N × Euc (n + 1) | tolControl p.1.1 p.2 ∈ nazarovBody r p.1.2.1} := by
    have heq : {p : TolerantSample n N × Euc (n + 1) |
        tolControl p.1.1 p.2 ∈ nazarovBody r p.1.2.1} =
        {p | ‖tolControl p.1.1 p.2‖ ≤ √(n : ℝ)} ∩
          ⋂ j : Fin N, {p | ⟪tolControl p.1.1 p.2, p.1.2.1 j⟫ ≤ r} := by
      ext p; simp [mem_nazarovBody_iff]
    rw [heq]
    refine (measurableSet_le (continuous_norm.comp hmC).measurable measurable_const).inter
      (MeasurableSet.iInter fun j ↦ ?_)
    have hgj : Continuous fun p : TolerantSample n N × Euc (n + 1) ↦ p.1.2.1 j :=
      (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    exact measurableSet_le (hmC.inner hgj).measurable measurable_const
  have hFlap : ∀ j : Fin N, MeasurableSet {p : TolerantSample n N × Euc (n + 1) |
      tolControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} := fun j ↦ by
    have hgj : Continuous fun p : TolerantSample n N × Euc (n + 1) ↦ p.1.2.1 j :=
      (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have heq : {p : TolerantSample n N × Euc (n + 1) |
        tolControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} =
        {p | ‖tolControl p.1.1 p.2‖ ≤ √(n : ℝ)} \
          {p | ⟪tolControl p.1.1 p.2, p.1.2.1 j⟫ ≤ r} := by
      ext p; simp [mem_nazarovFlap_iff]
    rw [heq]
    exact (measurableSet_le (continuous_norm.comp hmC).measurable measurable_const).diff
      (measurableSet_le (hmC.inner hgj).measurable measurable_const)
  have hU : ∀ i : Fin N, MeasurableSet {p : TolerantSample n N × Euc (n + 1) |
      tolControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} := fun i ↦ by
    have heq : {p : TolerantSample n N × Euc (n + 1) |
        tolControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} =
        {p | tolControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 i)} \
          ⋃ j ∈ Finset.univ.erase i, {p | tolControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} := by
      ext p; simp [mem_nazarovUniqueFlap_iff]
    rw [heq]
    exact (hFlap i).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hFlap j)
  have hCurb : MeasurableSet
      {p : TolerantSample n N × Euc (n + 1) | tolAction p.1.1 p.2 ∉ tolerantCurb c₂} :=
    ((measurableSet_Icc.union measurableSet_Icc).preimage hmA.measurable).compl
  have heq : {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ tolerantYesSet r c₂ τ p.1} =
      {p | p.2 ∈ tolerantShell n τ} ∩
        ({p | tolControl p.1.1 p.2 ∈ nazarovBody r p.1.2.1} ∪
          ⋃ i : Fin N, ({p | p.1.2.2 i = false} ∩
            {p | tolControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} ∩
            {p | tolAction p.1.1 p.2 ∉ tolerantCurb c₂})) := by
    ext p; simp [tolerantYesSet, and_or_left, and_assoc]
  rw [heq]
  refine hSh.inter (hB.union (MeasurableSet.iUnion fun i ↦ ?_))
  have hPi : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.1.2.2 i = false} :=
    (measurableSet_singleton false).preimage
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  exact (hPi.inter (hU i)).inter hCurb

theorem measurableSet_tolerantYesSet {n N : ℕ} (r c₂ τ : ℝ) (ω : TolerantSample n N) :
    MeasurableSet (tolerantYesSet r c₂ τ ω) := by
  change MeasurableSet ((fun x ↦ (ω, x)) ⁻¹'
    {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ tolerantYesSet r c₂ τ p.1})
  exact (measurableSet_uncurry_tolerantYesSet n N r c₂ τ).preimage
    (measurable_const.prodMk measurable_id)

theorem measurableSet_uncurry_tolerantNoSet (n N : ℕ) (r c₂ τ : ℝ) :
    MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ tolerantNoSet r c₂ τ p.1} := by
  have hmC : Continuous fun p : TolerantSample n N × Euc (n + 1) ↦ tolControl p.1.1 p.2 :=
    (continuous_tolControl_uncurry n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hmA : Continuous fun p : TolerantSample n N × Euc (n + 1) ↦ tolAction p.1.1 p.2 :=
    (continuous_tolAction_uncurry n).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hSh : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ tolerantShell n τ} :=
    (measurableSet_tolerantShell n τ).preimage measurable_snd
  have hB : MeasurableSet
      {p : TolerantSample n N × Euc (n + 1) | tolControl p.1.1 p.2 ∈ nazarovBody r p.1.2.1} := by
    have heq : {p : TolerantSample n N × Euc (n + 1) |
        tolControl p.1.1 p.2 ∈ nazarovBody r p.1.2.1} =
        {p | ‖tolControl p.1.1 p.2‖ ≤ √(n : ℝ)} ∩
          ⋂ j : Fin N, {p | ⟪tolControl p.1.1 p.2, p.1.2.1 j⟫ ≤ r} := by
      ext p; simp [mem_nazarovBody_iff]
    rw [heq]
    refine (measurableSet_le (continuous_norm.comp hmC).measurable measurable_const).inter
      (MeasurableSet.iInter fun j ↦ ?_)
    have hgj : Continuous fun p : TolerantSample n N × Euc (n + 1) ↦ p.1.2.1 j :=
      (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    exact measurableSet_le (hmC.inner hgj).measurable measurable_const
  have hFlap : ∀ j : Fin N, MeasurableSet {p : TolerantSample n N × Euc (n + 1) |
      tolControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} := fun j ↦ by
    have hgj : Continuous fun p : TolerantSample n N × Euc (n + 1) ↦ p.1.2.1 j :=
      (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have heq : {p : TolerantSample n N × Euc (n + 1) |
        tolControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} =
        {p | ‖tolControl p.1.1 p.2‖ ≤ √(n : ℝ)} \
          {p | ⟪tolControl p.1.1 p.2, p.1.2.1 j⟫ ≤ r} := by
      ext p; simp [mem_nazarovFlap_iff]
    rw [heq]
    exact (measurableSet_le (continuous_norm.comp hmC).measurable measurable_const).diff
      (measurableSet_le (hmC.inner hgj).measurable measurable_const)
  have hU : ∀ i : Fin N, MeasurableSet {p : TolerantSample n N × Euc (n + 1) |
      tolControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} := fun i ↦ by
    have heq : {p : TolerantSample n N × Euc (n + 1) |
        tolControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} =
        {p | tolControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 i)} \
          ⋃ j ∈ Finset.univ.erase i, {p | tolControl p.1.1 p.2 ∈ nazarovFlap r (p.1.2.1 j)} := by
      ext p; simp [mem_nazarovUniqueFlap_iff]
    rw [heq]
    exact (hFlap i).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hFlap j)
  have hCurb : MeasurableSet
      {p : TolerantSample n N × Euc (n + 1) | tolAction p.1.1 p.2 ∉ tolerantCurb c₂} :=
    ((measurableSet_Icc.union measurableSet_Icc).preimage hmA.measurable).compl
  have hMid : MeasurableSet
      {p : TolerantSample n N × Euc (n + 1) | tolAction p.1.1 p.2 ∈ tolerantMiddle c₂} :=
    measurableSet_Ioo.preimage hmA.measurable
  have heq : {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ tolerantNoSet r c₂ τ p.1} =
      {p | p.2 ∈ tolerantShell n τ} ∩
        ({p | tolControl p.1.1 p.2 ∈ nazarovBody r p.1.2.1} ∪
          ⋃ i : Fin N, ({p | tolControl p.1.1 p.2 ∈ nazarovUniqueFlap r p.1.2.1 i} ∩
            {p | tolAction p.1.1 p.2 ∉ tolerantCurb c₂} ∩
            (({p | p.1.2.2 i = true} ∩ {p | tolAction p.1.1 p.2 ∈ tolerantMiddle c₂}ᶜ) ∪
              ({p | p.1.2.2 i = false} ∩ {p | tolAction p.1.1 p.2 ∈ tolerantMiddle c₂})))) := by
    ext p; simp [tolerantNoSet, and_or_left, and_assoc]
  rw [heq]
  refine hSh.inter (hB.union (MeasurableSet.iUnion fun i ↦ ?_))
  have hPt : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.1.2.2 i = true} :=
    (measurableSet_singleton true).preimage
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hPf : MeasurableSet {p : TolerantSample n N × Euc (n + 1) | p.1.2.2 i = false} :=
    (measurableSet_singleton false).preimage
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  exact ((hU i).inter hCurb).inter ((hPt.inter hMid.compl).union (hPf.inter hMid))

theorem measurableSet_tolerantNoSet {n N : ℕ} (r c₂ τ : ℝ) (ω : TolerantSample n N) :
    MeasurableSet (tolerantNoSet r c₂ τ ω) := by
  change MeasurableSet ((fun x ↦ (ω, x)) ⁻¹'
    {p : TolerantSample n N × Euc (n + 1) | p.2 ∈ tolerantNoSet r c₂ τ p.1})
  exact (measurableSet_uncurry_tolerantNoSet n N r c₂ τ).preimage
    (measurable_const.prodMk measurable_id)

/-! ### Proposition 21 (`prop:tolerant-yes-distance`, `anindya-distance-to-convexity.tex:8-48`) -/

/-- Exact yes-distance bound $\varepsilon_1 := 2c_2 + \tau + 2 \mathbb{E}_{\boldsymbol{B} \sim
\mathrm{Naz}(r, N)}[\mathrm{Vol}(\bigcup_{|T| \ge 2} \boldsymbol{F}_T)]$
(`anindya-distance-to-convexity.tex:10-11`). -/
@[expose]
noncomputable def tolerantEps1 (n N : ℕ) (c₁ c₂ τ : ℝ) : ℝ :=
  2 * c₂ + τ + 2 * ∫ g, gaussianVol (nazarovHighDegreeFlaps (nazarovRadius n N c₁) g 2)
    ∂nazarovDraw n N

theorem tolerantEps1_eq (n N : ℕ) (c₁ c₂ τ : ℝ) :
    tolerantEps1 n N c₁ c₂ τ =
      2 * c₂ + τ + 2 * ∫ g, gaussianVol (nazarovHighDegreeFlaps (nazarovRadius n N c₁) g 2)
        ∂nazarovDraw n N :=
  rfl

private theorem distToConvex_tolerantYesSet_le {n N : ℕ} (c₁ : ℝ) {c₂ τ : ℝ} (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hn : 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ))
    (ω : TolerantSample n N) :
    distToConvex (tolerantYesSet (nazarovRadius n N c₁) c₂ τ ω) ≤
      2 * c₂ + τ + gaussianVol (nazarovHighDegreeFlaps (nazarovRadius n N c₁) ω.2.1 2) := by
  rcases ω with ⟨U, g, P⟩
  set r := nazarovRadius n N c₁
  let G' : Set (Euc (n + 1)) :=
    {x | ‖tolControl U x‖ ≤ √(n : ℝ)} ∩
      ⋂ (i : Fin N) (_ : P i = true), {x | ⟪tolControl U x, g i⟫ ≤ r}
  have hG'_conv : Convex ℝ G' := by
    have h1 : Convex ℝ {x : Euc (n + 1) | ‖tolControl U x‖ ≤ √(n : ℝ)} := by
      have hpre : {x : Euc (n + 1) | ‖tolControl U x‖ ≤ √(n : ℝ)} =
          tolControl U ⁻¹' closedBall 0 √(n : ℝ) := by ext x; simp
      rw [hpre]
      exact (convex_closedBall 0 √(n : ℝ)).linear_preimage (tolControl U)
    refine h1.inter (convex_iInter fun i ↦ convex_iInter fun _ ↦ ?_)
    let f : Euc (n + 1) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ⟪tolControl U x, g i⟫
        map_add' := fun a b ↦ by simp [inner_add_left]
        map_smul' := fun c a ↦ by simp [real_inner_smul_left] }
    exact convex_halfSpace_le f.isLinear r
  have hsub_G' : tolerantYesSet r c₂ τ (U, g, P) ⊆ G' := by
    rintro x ⟨_, hB | ⟨i, hPi, hxU, _⟩⟩
    · refine ⟨by simpa using hB.1, mem_iInter.2 fun j ↦ mem_iInter.2 fun _ ↦ ?_⟩
      simpa [mem_nazarovHalfspace_iff] using mem_iInter.1 hB.2 j
    · refine ⟨by simpa using hxU.1.1, mem_iInter.2 fun j ↦ mem_iInter.2 fun hPj ↦ ?_⟩
      have hji : j ≠ i := fun h ↦ by
        subst h
        dsimp at hPi
        rw [hPi] at hPj
        exact Bool.false_ne_true hPj
      have hnot_flap : tolControl U x ∉ nazarovFlap r (g j) := fun hfj ↦
        hxU.2 (Set.mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩, hfj⟩)
      by_contra hgt
      exact hnot_flap ⟨hxU.1.1, by simpa [mem_nazarovHalfspace_iff] using hgt⟩
  have hdiff_sub : symmDiff (tolerantYesSet r c₂ τ (U, g, P)) G' ⊆
      (tolerantShell n τ)ᶜ ∪
        (tolControl U ⁻¹' nazarovHighDegreeFlaps r g 2) ∪
        (tolAction U ⁻¹' tolerantCurb c₂) := by
    intro x hx
    rcases hx with ⟨hxY, hxG'⟩ | ⟨⟨hx_ball, hx_half⟩, hnxY⟩
    · exact False.elim (hxG' (hsub_G' hxY))
    · by_cases hxSh : x ∈ tolerantShell n τ
      · by_cases hxCurb : tolAction U x ∈ tolerantCurb c₂
        · exact Or.inr hxCurb
        · left; right
          by_cases hxB : tolControl U x ∈ nazarovBody r g
          · exfalso; exact hnxY ⟨hxSh, Or.inl hxB⟩
          · have hmem : tolControl U x ∈ closedBall 0 √(n : ℝ) \ nazarovBody r g :=
              ⟨by simpa using hx_ball, hxB⟩
            rw [(ball_diff_nazarovBody_eq_unique_union_highDegree r g).1] at hmem
            rcases hmem with hxU | hxHD
            · exfalso
              obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
              cases hPi : P i
              · exact hnxY ⟨hxSh, Or.inr ⟨i, hPi, hxi, hxCurb⟩⟩
              · have hle : ⟪tolControl U x, g i⟫ ≤ r :=
                  mem_iInter.1 (mem_iInter.1 hx_half i) hPi
                exact hxi.1.2 (by simpa [mem_nazarovHalfspace_iff] using hle)
            · exact hxHD
      · exact Or.inl (Or.inl hxSh)
  have hmp := measurePreserving_tolControl_prod_tolAction U
  have hv1 : gaussianVol (tolerantShell n τ)ᶜ ≤ τ := prob_compl_tolerantShell_le hτ0 hτ1 hn
  have hv2 : gaussianVol (tolControl U ⁻¹' nazarovHighDegreeFlaps r g 2) =
      gaussianVol (nazarovHighDegreeFlaps r g 2) := by
    have hpre : tolControl U ⁻¹' nazarovHighDegreeFlaps r g 2 =
        (fun x ↦ (tolControl U x, tolAction U x)) ⁻¹'
          (nazarovHighDegreeFlaps r g 2 ×ˢ univ) := by ext x; simp
    rw [gaussianVol_eq_measureReal, hpre,
      hmp.measureReal_preimage
        ((measurableSet_nazarovHighDegreeFlaps r g 2).prod MeasurableSet.univ).nullMeasurableSet,
      measureReal_prod_prod, probReal_univ, mul_one, gaussianVol_eq_measureReal]
  have hv3 : gaussianVol (tolAction U ⁻¹' tolerantCurb c₂) = 2 * c₂ := by
    have hpre : tolAction U ⁻¹' tolerantCurb c₂ =
        (fun x ↦ (tolControl U x, tolAction U x)) ⁻¹' (univ ×ˢ tolerantCurb c₂) := by ext x; simp
    have hcurb_m : MeasurableSet (tolerantCurb c₂) := by
      dsimp [tolerantCurb]; exact measurableSet_Icc.union measurableSet_Icc
    rw [gaussianVol_eq_measureReal, hpre,
      hmp.measureReal_preimage (MeasurableSet.univ.prod hcurb_m).nullMeasurableSet,
      measureReal_prod_prod, probReal_univ, one_mul,
      (gaussianReal_tolerantRegions hc₂0 hc₂1).2.2.2]
  have hunion_vol : gaussianVol ((tolerantShell n τ)ᶜ ∪
        (tolControl U ⁻¹' nazarovHighDegreeFlaps r g 2) ∪
        (tolAction U ⁻¹' tolerantCurb c₂)) ≤
      gaussianVol (tolerantShell n τ)ᶜ +
        gaussianVol (tolControl U ⁻¹' nazarovHighDegreeFlaps r g 2) +
        gaussianVol (tolAction U ⁻¹' tolerantCurb c₂) := by
    simp only [gaussianVol_eq_measureReal]
    linarith [measureReal_union_le (μ := gaussianMeasure (n + 1))
      ((tolerantShell n τ)ᶜ ∪ (tolControl U ⁻¹' nazarovHighDegreeFlaps r g 2))
      (tolAction U ⁻¹' tolerantCurb c₂),
      measureReal_union_le (μ := gaussianMeasure (n + 1)) (tolerantShell n τ)ᶜ
        (tolControl U ⁻¹' nazarovHighDegreeFlaps r g 2)]
  calc distToConvex (tolerantYesSet r c₂ τ (U, g, P))
      ≤ gaussianVol (symmDiff (tolerantYesSet r c₂ τ (U, g, P)) G') :=
        distToConvex_le_of_convex _ hG'_conv
    _ ≤ gaussianVol ((tolerantShell n τ)ᶜ ∪
          (tolControl U ⁻¹' nazarovHighDegreeFlaps r g 2) ∪
          (tolAction U ⁻¹' tolerantCurb c₂)) := gaussianVol_mono hdiff_sub
    _ ≤ 2 * c₂ + τ + gaussianVol (nazarovHighDegreeFlaps r g 2) := by linarith

/-- Measurable high-probability yes-event version of **Proposition 21** for direct plugging into
`yao_two_distributions`. -/
theorem exists_measurable_goodYes_tolerant {n N : ℕ} (c₁ : ℝ) {c₂ τ : ℝ} (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hn : 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ)) :
    ∃ Gyes : Set (TolerantSample n N), MeasurableSet Gyes ∧
      (1 / 2 : ℝ) ≤ (tolerantMeasure n N).real Gyes ∧
      ∀ ω ∈ Gyes, distToConvex (tolerantYesSet (nazarovRadius n N c₁) c₂ τ ω) ≤
        tolerantEps1 n N c₁ c₂ τ := by
  set r := nazarovRadius n N c₁
  set μD := ∫ g, gaussianVol (nazarovHighDegreeFlaps r g 2) ∂nazarovDraw n N
  let GoodG : Set (Fin N → Euc n) :=
    {g | gaussianVol (nazarovHighDegreeFlaps r g 2) ≤ 2 * μD}
  have hZm : Measurable fun g : Fin N → Euc n ↦ gaussianVol (nazarovHighDegreeFlaps r g 2) :=
    ENNReal.measurable_toReal.comp
      (measurable_measure_prodMk_left (measurableSet_uncurry_nazarovHighDegreeFlaps n N r 2))
  have hGoodGm : MeasurableSet GoodG := measurableSet_le hZm measurable_const
  refine ⟨univ ×ˢ (GoodG ×ˢ univ), MeasurableSet.univ.prod (hGoodGm.prod MeasurableSet.univ),
    ?_, fun ω ⟨_, hg, _⟩ ↦ ?_⟩
  · have hZ_int : Integrable (fun g ↦ gaussianVol (nazarovHighDegreeFlaps r g 2))
        (nazarovDraw n N) :=
      Integrable.of_bound hZm.aestronglyMeasurable 1 (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussianVol_nonneg _)]
        exact gaussianVol_le_one _)
    have hμD_nonneg : 0 ≤ μD := integral_nonneg fun _ ↦ gaussianVol_nonneg _
    have hGoodG_prob : (1 / 2 : ℝ) ≤ (nazarovDraw n N).real GoodG := by
      rcases eq_or_lt_of_le hμD_nonneg with h0 | hpos
      · have hae0 : ∀ᵐ g ∂nazarovDraw n N, gaussianVol (nazarovHighDegreeFlaps r g 2) = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ gaussianVol_nonneg _) hZ_int).1 h0.symm
        have hcompl0 : (nazarovDraw n N) GoodGᶜ = 0 := by
          rw [Set.compl_ofPred, ← ae_iff]
          filter_upwards [hae0] with g hg
          simp [hg, ← h0]
        rw [← compl_compl GoodG, probReal_compl_eq_one_sub hGoodGm.compl, measureReal_def,
          hcompl0, ENNReal.toReal_zero, sub_zero]
        norm_num
      · have hpt_m : ∀ g : Fin N → Euc n,
            (2 * μD) * GoodGᶜ.indicator (fun _ ↦ (1 : ℝ)) g ≤
              gaussianVol (nazarovHighDegreeFlaps r g 2) := fun g ↦ by
          by_cases hg : g ∈ GoodG
          · rw [indicator_of_notMem (not_notMem.2 hg), mul_zero]; exact gaussianVol_nonneg _
          · rw [indicator_of_mem hg, mul_one]; exact (not_le.1 hg).le
        have hmark := integral_mono
          (((integrable_const (1 : ℝ)).indicator hGoodGm.compl).const_mul _) hZ_int hpt_m
        have hind1 : GoodGᶜ.indicator (fun _ : Fin N → Euc n ↦ (1 : ℝ)) = GoodGᶜ.indicator 1 := rfl
        rw [integral_const_mul, hind1, integral_indicator_one hGoodGm.compl] at hmark
        have hc_le : (nazarovDraw n N).real GoodGᶜ ≤ 1 / 2 := by
          rw [le_div_iff₀ two_pos]
          exact le_of_mul_le_mul_left (by linarith : μD * ((nazarovDraw n N).real GoodGᶜ * 2) ≤
            μD * 1) hpos
        rw [← compl_compl GoodG, probReal_compl_eq_one_sub hGoodGm.compl]; linarith
    dsimp [tolerantMeasure]
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, one_mul,
      mul_one]
    exact hGoodG_prob
  · have hd := distToConvex_tolerantYesSet_le c₁ hc₂0 hc₂1 hτ0 hτ1 hn ω
    change gaussianVol (nazarovHighDegreeFlaps r ω.2.1 2) ≤ 2 * μD at hg
    dsimp [tolerantEps1]
    linarith

/-- **Proposition 21 (`prop:tolerant-yes-distance`, `anindya-distance-to-convexity.tex:14-48`)**:
whenever $0 < c_2 < 1/2$, $0 < \tau \le 1$, and $\sqrt{n + 1} \ge 4 \sqrt{2 \ln(2 / \tau)}$,
with probability at least $1 / 2$ over $\omega \sim \mathcal{D}_{\mathrm{yes}}$,
$\mathrm{dist}(f_{\mathrm{yes}}, \mathcal{P}_{\mathrm{conv}}) \le \varepsilon_1$. -/
theorem prop_tolerant_yes_distance {n N : ℕ} (c₁ : ℝ) {c₂ τ : ℝ} (hc₂0 : 0 < c₂)
    (hc₂1 : c₂ < 1 / 2) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hn : 4 * √(2 * Real.log (2 / τ)) ≤ √((n + 1 : ℕ) : ℝ)) :
    (1 / 2 : ℝ) ≤ (tolerantMeasure n N).real
      {ω | distToConvex (tolerantYesSet (nazarovRadius n N c₁) c₂ τ ω) ≤
        tolerantEps1 n N c₁ c₂ τ} := by
  obtain ⟨Gyes, _, hprob, hsub⟩ := exists_measurable_goodYes_tolerant c₁ hc₂0 hc₂1 hτ0 hτ1 hn
  exact hprob.trans (measureReal_mono hsub)

end Papers.arxiv_2410_17958


