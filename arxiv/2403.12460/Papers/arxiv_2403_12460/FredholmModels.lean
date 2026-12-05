module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12460.Convergence
public import Papers.arxiv_2403_12460.DiscrepancyPrinciple
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Semi-Discrete Fredholm Integral Operators of the First Kind and Benchmark Models

Infinite-dimensional $L^2([a, b])$ state spaces, semi-discrete collocation row operators for
Fredholm integral equations of the first kind, relative noise perturbations, the `phillips`,
`gravity`, and `shaw` benchmark inverse problems, and concrete infinite-dimensional convergence
and discrepancy-termination theorems for Qinian Jin and Liuhong Chen, *"Stochastic variance
reduced gradient method for linear ill-posed inverse problems"*
(`main.tex`, `arXiv:2403.12460v1`), formalized under standard Lean
axioms.

## Main declarations

- **Infinite-dimensional $L^2([a, b])$ space and continuous lift**: `FredholmL2`,
  `not_finiteDimensional_fredholmL2`, `memLp_fredholm_of_continuousOn`, `toFredholmL2`,
  `toFredholmL2_def`, `coeFn_toFredholmL2`.
- **Midpoint collocation nodes, Fredholm row operators, and relative noise**:
  `fredholmSampleNode`, `fredholmSampleNode_def`, `fredholmSampleNode_zero_left`,
  `fredholmSampleNode_mem_Icc`, `fredholmSampleNode_strictMono`,
  `continuousOn_fredholmKernelSlice`, `fredholmKernelSlice`, `fredholmKernelSlice_def`,
  `coeFn_fredholmKernelSlice`, `fredholmRowOp`, `fredholmRowOp_def`,
  `fredholmRowOp_apply_eq_integral`, `fredholmRowOp_apply_toFredholmL2`, `norm_fredholmRowOp`,
  `fredholmRowOp_adjoint_apply`, `fredholmRelativeNoisyData`, `fredholmRelativeNoisyData_def`,
  `fredholmRelativeNoisyData_apply`, `norm_sq_fredholmRelativeNoisyData_sub`.
- **Three benchmark Fredholm inverse problems**:
  - `phillips`: `phillipsRho`, `phillipsRho_def`, `continuous_phillipsRho`, `phillipsKernel`,
    `phillipsKernel_def`, `continuous_phillipsKernel`, `phillipsSol`, `phillipsSol_def`,
    `phillipsOp`, `phillipsOp_def`, `phillipsOp_apply_eq_integral`.
  - `gravity`: `gravityKernel`, `gravityKernel_def`, `gravityKernel_pos`,
    `continuous_gravityKernel`, `gravitySolFunc`, `gravitySolFunc_def`,
    `continuous_gravitySolFunc`, `gravitySol`, `gravitySol_def`, `gravityOp`, `gravityOp_def`,
    `gravityDefaultOp`, `gravityDefaultOp_def`, `gravityOp_apply_eq_integral`,
    `gravityOp_apply_const_one_pos`, `piLp2_gravityOp_ne_zero`,
    `piLp2_gravityDefaultOp_ne_zero`.
  - `shaw`: `shawKernel`, `shawKernel_def`, `shawKernel_of_ne_zero`, `continuous_shawKernel`,
    `shawSolFunc`, `shawSolFunc_def`, `continuous_shawSolFunc`, `shawSol`, `shawSol_def`,
    `shawOp`, `shawOp_def`, `shawOp_apply_eq_integral`.
- **Infinite-dimensional instantiations on $L^2([0, 1])$**:
  `gravityDefaultOp_sourceCondition_rate`, `gravityDefaultOp_sourceFree_convergence`,
  `gravityDefaultOp_discrepancy_termination`.

## Source correspondence

- Section 6 (`\label{sect6}`, equation `(6.1)` `\label{Fredholm}`, lines 1045–1051): semi-discrete
  Fredholm first-kind linear system $A_i x := \int_a^b K(s_i, t) x(t) \, \mathrm{d}t = y(s_i)$
  sampled at midpoint nodes on $[c, d]$ for continuous kernels $K$ on $[c, d] \times [a, b]$.
- Section 6 (Example 6.1 `\label{exmple1}`, lines 1052–1066): `phillips` convolution test problem
  on $[-6, 6]$.
- Section 6 (Example 6.2 `\label{exmple2}`, lines 1068–1080): `gravity` surveying test problem on
  $[0, 1]$ with depth parameter $d > 0$ (default $d = 0.25$).
- Section 6 (Example 6.3 `\label{exmple3}`, lines 1082–1092): `shaw` one-dimensional image
  restoration test problem on $[-\pi / 2, \pi / 2]$.
- Section 6 (equation `(6.2)` `\label{NoiseData1}`, lines 1095–1101): componentwise relative noise
  model $y_i^\delta = y_i + \delta_{\mathrm{rel}} |y_i| \epsilon_i$.

## Formalization Notes

- **Collocation node translation (`\label{Fredholm}`, line 1050)**: the source text prints
  $s_i = (i - 0.5)(d - c) / N$ ($i = 1, \dots, N$), omitting the left endpoint $c + \cdots$ when
  $c \ne 0$ (such as $c = -6$ in `phillips` and $c = -\pi / 2$ in `shaw`, where the printed
  formula places every node in $(0, d - c)$ outside $[c, d]$). `fredholmSampleNode` uses the
  affine midpoint formula $c + (i + 1 / 2)(d - c) / N$ ($i \in \mathrm{Fin}\,N$), which lies in
  $[c, d]$ for all $c \le d$ and coincides with the printed formula when $c = 0$
  (`fredholmSampleNode_zero_left`); see `README.md#formalization-notes` and `Counterexamples.lean`.
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_12460

/-! ### Infinite-dimensional $L^2([a, b])$ state space and continuous function lift -/

/-- The real Hilbert space $L^2([a, b])$ with respect to Lebesgue measure restricted to
`Set.Icc a b`. -/
abbrev FredholmL2 (a b : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc a b))

private lemma disjoint_subinterval {a h : ℝ} (hh : 0 < h) {m : ℕ} :
    Pairwise fun i j : Fin (m + 1) ↦
      Disjoint (Set.Ioo (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h))
        (Set.Ioo (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmid : a + ((i : ℝ) + 1) * h ≤ a + (j : ℝ) * h := by nlinarith
    linarith [hxi.2, hxj.1]
  · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hmid : a + ((j : ℝ) + 1) * h ≤ a + (i : ℝ) * h := by nlinarith
    linarith [hxi.1, hxj.2]

private lemma subinterval_subset_Icc {a b : ℝ} (hab : a < b) {m : ℕ} (j : Fin (m + 1)) :
    let h := (b - a) / ((m : ℝ) + 1)
    Set.Ioo (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h) ⊆ Set.Icc a b := by
  intro h x hx
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hm1
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have htop : a + ((j : ℝ) + 1) * h ≤ b := by
    calc
      a + ((j : ℝ) + 1) * h ≤ a + ((m : ℝ) + 1) * h := by nlinarith
      _ = b := by
        dsimp only [h]
        field_simp [hm1.ne']
        ring
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For every nondegenerate interval $a < b$, the Hilbert space $L^2([a, b])$ is
infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_fredholmL2 {a b : ℝ} (hab : a < b) :
    ¬ FiniteDimensional ℝ (FredholmL2 a b) := by
  intro hfin
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hμfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let m : ℕ := Module.finrank ℝ (FredholmL2 a b)
  let h : ℝ := (b - a) / ((m : ℝ) + 1)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hm1
  let I : Fin (m + 1) → Set ℝ := fun j ↦ Set.Ioo (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h)
  let v : Fin (m + 1) → FredholmL2 a b := fun j ↦
    indicatorConstLp 2 measurableSet_Ioo (measure_ne_top μ (I j)) (1 : ℝ)
  have hinner_eq (i j : Fin (m + 1)) :
      ⟪v i, v j⟫_ℝ = ∫ t, (I i ∩ I j).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
        (hμs := measure_ne_top μ (I i)) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
        (hμs := measure_ne_top μ (I j)) (c := (1 : ℝ))] with t hti htj
    rw [hti, htj]
    dsimp only [I]
    by_cases hi' : a + (i : ℝ) * h < t ∧ t < a + ((i : ℝ) + 1) * h <;>
      by_cases hj' : a + (j : ℝ) * h < t ∧ t < a + ((j : ℝ) + 1) * h <;>
      simp [Set.mem_Ioo, hi', hj']
  have hne (j : Fin (m + 1)) : v j ≠ 0 := by
    intro hv0
    have h0 : ⟪v j, v j⟫_ℝ = 0 := by rw [hv0, inner_zero_left]
    rw [hinner_eq j j, Set.inter_self, integral_indicator_const _ measurableSet_Ioo,
      smul_eq_mul, mul_one] at h0
    have hsub : I j ⊆ Set.Icc a b := subinterval_subset_Icc hab j
    have hmeas : μ (I j) = ENNReal.ofReal h := by
      dsimp only [μ, I]
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub,
        Real.volume_Ioo]
      congr 1
      ring
    have hreal : μ.real (I j) = h := by
      rw [measureReal_def, hmeas, ENNReal.toReal_ofReal hh.le]
    linarith
  have horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0 := by
    intro i j hij
    rw [hinner_eq i j, (disjoint_subinterval hh hij).inter_eq, Set.indicator_empty, integral_zero]
  have hli : LinearIndependent ℝ v := linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  change m + 1 ≤ m at hcard
  omega

/-- Every function continuous on `[a, b]` belongs to
`MemLp f 2 (volume.restrict (Set.Icc a b))`. -/
theorem memLp_fredholm_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc a b)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

/-- Continuous-to-$L^2([a, b])$ canonical lift on `Set.Icc a b`. -/
noncomputable def toFredholmL2 {a b : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) :
    FredholmL2 a b :=
  (memLp_fredholm_of_continuousOn hf).toLp f

theorem toFredholmL2_def {a b : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) :
    toFredholmL2 f hf = (memLp_fredholm_of_continuousOn hf).toLp f := by rfl

/-- Almost-everywhere pointwise agreement of `toFredholmL2 f hf` with `f` on `Set.Icc a b`. -/
theorem coeFn_toFredholmL2 {a b : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) :
    (toFredholmL2 f hf : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc a b)] f :=
  (memLp_fredholm_of_continuousOn hf).coeFn_toLp

/-! ### Midpoint collocation nodes, Fredholm row operators, and relative noise -/

/-- Affine midpoint collocation node $s_i = c + \frac{(i + 1/2)(d - c)}{N}$ on $[c, d]$ for
$i \in \mathrm{Fin}\,N$. -/
noncomputable def fredholmSampleNode (c d : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  c + ((i : ℝ) + 1 / 2) * (d - c) / (N : ℝ)

theorem fredholmSampleNode_def (c d : ℝ) (N : ℕ) (i : Fin N) :
    fredholmSampleNode c d N i = c + ((i : ℝ) + 1 / 2) * (d - c) / (N : ℝ) := by rfl

/-- When the left endpoint is $c = 0$, `fredholmSampleNode 0 d N i` reduces to
$((i + 1 / 2) d) / N$. -/
@[simp, grind =]
theorem fredholmSampleNode_zero_left (d : ℝ) (N : ℕ) (i : Fin N) :
    fredholmSampleNode 0 d N i = ((i : ℝ) + 1 / 2) * d / (N : ℝ) := by
  simp [fredholmSampleNode]

/-- Every midpoint collocation node `fredholmSampleNode c d N i` lies in `Set.Icc c d` whenever
$c \le d$. -/
theorem fredholmSampleNode_mem_Icc {c d : ℝ} (hcd : c ≤ d) (N : ℕ) (i : Fin N) :
    fredholmSampleNode c d N i ∈ Set.Icc c d := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_le i.1 |>.trans_lt i.isLt)
  have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hi_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hnum_nonneg : 0 ≤ ((i : ℝ) + 1 / 2) * (d - c) / (N : ℝ) := by positivity
  have hnum_le : ((i : ℝ) + 1 / 2) * (d - c) / (N : ℝ) ≤ d - c := by
    rw [div_le_iff₀ hN]
    have hhalf : (i : ℝ) + 1 / 2 ≤ (N : ℝ) := by linarith
    nlinarith
  rw [fredholmSampleNode_def]
  exact ⟨by linarith, by linarith⟩

/-- For $c < d$, the midpoint collocation nodes `fredholmSampleNode c d N` are strictly increasing
in $i \in \mathrm{Fin}\,N$. -/
theorem fredholmSampleNode_strictMono {c d : ℝ} (hcd : c < d) (N : ℕ) :
    StrictMono (fredholmSampleNode c d N) := by
  intro i j hij
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_le i.1 |>.trans_lt i.isLt)
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  rw [fredholmSampleNode_def, fredholmSampleNode_def]
  have hmul : ((i : ℝ) + 1 / 2) * (d - c) < ((j : ℝ) + 1 / 2) * (d - c) := by nlinarith
  linarith [div_lt_div_of_pos_right hmul hN]

/-- Continuity on `[a, b]` of the $i$-th collocation kernel slice $t \mapsto K(s_i, t)$. -/
theorem continuousOn_fredholmKernelSlice {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N) :
    ContinuousOn (fun t ↦ K (fredholmSampleNode c d N i, t)) (Set.Icc a b) :=
  hK.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦
    ⟨fredholmSampleNode_mem_Icc hcd N i, ht⟩

/-- The $i$-th collocation kernel slice $t \mapsto K(s_i, t)$ lifted to `FredholmL2 a b`. -/
noncomputable def fredholmKernelSlice {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N) : FredholmL2 a b :=
  toFredholmL2 (fun t ↦ K (fredholmSampleNode c d N i, t))
    (continuousOn_fredholmKernelSlice hcd K hK N i)

theorem fredholmKernelSlice_def {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N) :
    fredholmKernelSlice hcd K hK N i =
      toFredholmL2 (fun t ↦ K (fredholmSampleNode c d N i, t))
        (continuousOn_fredholmKernelSlice hcd K hK N i) := by rfl

/-- Almost-everywhere evaluation of `fredholmKernelSlice` on `Set.Icc a b`. -/
theorem coeFn_fredholmKernelSlice {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N) :
    (fredholmKernelSlice hcd K hK N i : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc a b)]
      fun t ↦ K (fredholmSampleNode c d N i, t) :=
  coeFn_toFredholmL2 _ _

/-- Continuous linear row functional $A_i : L^2([a, b]) \to \mathbb{R}$ of a semi-discrete Fredholm
integral operator of the first kind at node `fredholmSampleNode c d N i`. -/
noncomputable def fredholmRowOp {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N) :
    FredholmL2 a b →L[ℝ] ℝ :=
  innerSL ℝ (fredholmKernelSlice hcd K hK N i)

theorem fredholmRowOp_def {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N) :
    fredholmRowOp hcd K hK N i = innerSL ℝ (fredholmKernelSlice hcd K hK N i) := by rfl

/-- Integral representation $A_i x = \int_a^b K(s_i, t) x(t) \, \mathrm{d}t$ for arbitrary
$x \in L^2([a, b])$. -/
theorem fredholmRowOp_apply_eq_integral {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N)
    (x : FredholmL2 a b) :
    fredholmRowOp hcd K hK N i x =
      ∫ t in Set.Icc a b, K (fredholmSampleNode c d N i, t) * x t := by
  rw [fredholmRowOp_def, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fredholmKernelSlice hcd K hK N i] with t ht
  simp [ht, mul_comm]

/-- Integral representation of `fredholmRowOp` applied to a continuous function lifted via
`toFredholmL2`. -/
theorem fredholmRowOp_apply_toFredholmL2 {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    fredholmRowOp hcd K hK N i (toFredholmL2 f hf) =
      ∫ t in Set.Icc a b, K (fredholmSampleNode c d N i, t) * f t := by
  rw [fredholmRowOp_apply_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toFredholmL2 f hf] with t ht
  rw [ht]

/-- Operator norm identity `‖A_i‖ = ‖fredholmKernelSlice hcd K hK N i‖` in $L^2([a, b])$. -/
theorem norm_fredholmRowOp {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N) :
    ‖fredholmRowOp hcd K hK N i‖ = ‖fredholmKernelSlice hcd K hK N i‖ := by
  rw [fredholmRowOp_def, innerSL_apply_norm]

/-- Hilbert-adjoint action $A_i^* r = r \cdot K(s_i, \cdot)$ in $L^2([a, b])$. -/
theorem fredholmRowOp_adjoint_apply {a b c d : ℝ} (hcd : c ≤ d) (K : ℝ × ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc c d ×ˢ Set.Icc a b)) (N : ℕ) (i : Fin N) (r : ℝ) :
    (fredholmRowOp hcd K hK N i).adjoint r = r • fredholmKernelSlice hcd K hK N i := by
  rw [fredholmRowOp_def, ContinuousLinearMap.adjoint_innerSL_apply,
    ContinuousLinearMap.toSpanSingleton_apply]

/-- Componentwise relative noise perturbation $y_i^\delta = y_i + \delta_{\mathrm{rel}} |y_i|
\epsilon_i$ in `PiLp 2 (fun _ : Fin N ↦ ℝ)`. -/
noncomputable def fredholmRelativeNoisyData {N : ℕ} (y : PiLp 2 (fun _ : Fin N ↦ ℝ))
    (δrel : ℝ) (ε : Fin N → ℝ) : PiLp 2 (fun _ : Fin N ↦ ℝ) :=
  WithLp.toLp 2 (fun i ↦ y i + δrel * |y i| * ε i)

theorem fredholmRelativeNoisyData_def {N : ℕ} (y : PiLp 2 (fun _ : Fin N ↦ ℝ))
    (δrel : ℝ) (ε : Fin N → ℝ) :
    fredholmRelativeNoisyData y δrel ε = WithLp.toLp 2 (fun i ↦ y i + δrel * |y i| * ε i) := by
  rfl

@[simp, grind =]
theorem fredholmRelativeNoisyData_apply {N : ℕ} (y : PiLp 2 (fun _ : Fin N ↦ ℝ))
    (δrel : ℝ) (ε : Fin N → ℝ) (i : Fin N) :
    fredholmRelativeNoisyData y δrel ε i = y i + δrel * |y i| * ε i := by rfl

/-- Squared $\ell^2$-perturbation norm
$\|y^\delta - y\|^2 = \delta_{\mathrm{rel}}^2 \sum_i |y_i|^2 \epsilon_i^2$ for relative noisy
data. -/
theorem norm_sq_fredholmRelativeNoisyData_sub {N : ℕ} (y : PiLp 2 (fun _ : Fin N ↦ ℝ))
    (δrel : ℝ) (ε : Fin N → ℝ) :
    ‖fredholmRelativeNoisyData y δrel ε - y‖ ^ 2 =
      δrel ^ 2 * ∑ i : Fin N, |y i| ^ 2 * ε i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, fredholmRelativeNoisyData_apply, add_sub_cancel_left,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-! ### Benchmark Fredholm model problems (`phillips`, `gravity`, `shaw`) -/

/-- Compactly supported cosine profile $\rho(t) = 1 + \cos(\pi t / 3)$ for $|t| < 3$ and $0$ for
$|t| \ge 3$ in the `phillips` model problem. -/
noncomputable def phillipsRho (t : ℝ) : ℝ :=
  if |t| < 3 then 1 + Real.cos (Real.pi * t / 3) else 0

theorem phillipsRho_def (t : ℝ) :
    phillipsRho t = if |t| < 3 then 1 + Real.cos (Real.pi * t / 3) else 0 := by rfl

private lemma phillipsRho_branch_eq_zero_of_abs_eq_three {t : ℝ} (ht : |t| = 3) :
    1 + Real.cos (Real.pi * t / 3) = 0 := by
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3) |>.mp ht with rfl | rfl
  · have harg : Real.pi * 3 / 3 = Real.pi := by ring
    rw [harg, Real.cos_pi]; ring
  · have harg : Real.pi * (-3) / 3 = -Real.pi := by ring
    rw [harg, Real.cos_neg, Real.cos_pi]; ring

/-- Global continuity of `phillipsRho` on $\mathbb{R}$. -/
theorem continuous_phillipsRho : Continuous phillipsRho := by
  rw [continuous_iff_continuousAt]
  intro t
  have hcos : Continuous (fun s : ℝ ↦ 1 + Real.cos (Real.pi * s / 3)) := by fun_prop
  rcases lt_trichotomy |t| 3 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | |s| < 3} := isOpen_lt continuous_abs continuous_const
    refine hcos.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hlt] with s hs
    have hs' : |s| < 3 := hs
    simp [phillipsRho, hs']
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcos.continuousAt ε hε
    refine ⟨δ, hδ, fun {s} hs ↦ ?_⟩
    have hpt : phillipsRho t = 0 := by simp [phillipsRho, heq]
    rw [hpt, phillipsRho_def]
    split_ifs with hlt
    · simpa [phillipsRho_branch_eq_zero_of_abs_eq_three heq] using hball hs
    · simpa using hε
  · have hopen : IsOpen {s : ℝ | 3 < |s|} := isOpen_lt continuous_const continuous_abs
    refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t).congr ?_
    filter_upwards [hopen.mem_nhds hgt] with s hs
    have hnlt : ¬ |s| < 3 := not_lt.mpr hs.le
    simp [phillipsRho, hnlt]

/-- Convolution kernel $K(s, t) = \rho(s - t)$ of the `phillips` model problem. -/
noncomputable def phillipsKernel (p : ℝ × ℝ) : ℝ :=
  phillipsRho (p.1 - p.2)

theorem phillipsKernel_def (p : ℝ × ℝ) :
    phillipsKernel p = phillipsRho (p.1 - p.2) := by rfl

/-- Continuity of `phillipsKernel` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_phillipsKernel : Continuous phillipsKernel :=
  continuous_phillipsRho.comp (continuous_fst.sub continuous_snd)

/-- Exact benchmark solution $x^\dagger \in L^2([-6, 6])$ of the `phillips` model problem. -/
noncomputable def phillipsSol : FredholmL2 (-6) 6 :=
  toFredholmL2 phillipsRho continuous_phillipsRho.continuousOn

theorem phillipsSol_def :
    phillipsSol = toFredholmL2 phillipsRho continuous_phillipsRho.continuousOn := by rfl

/-- Semi-discrete collocation row operators $A_i : L^2([-6, 6]) \to \mathbb{R}$ for the `phillips`
model problem. -/
noncomputable def phillipsOp (N : ℕ) : ∀ _ : Fin N, FredholmL2 (-6) 6 →L[ℝ] ℝ :=
  fredholmRowOp (by norm_num : (-6 : ℝ) ≤ 6) phillipsKernel
    continuous_phillipsKernel.continuousOn N

theorem phillipsOp_def (N : ℕ) :
    phillipsOp N =
      fredholmRowOp (by norm_num : (-6 : ℝ) ≤ 6) phillipsKernel
        continuous_phillipsKernel.continuousOn N := by rfl

/-- Integral representation of `phillipsOp N i x` over `[-6, 6]`. -/
theorem phillipsOp_apply_eq_integral (N : ℕ) (i : Fin N) (x : FredholmL2 (-6) 6) :
    phillipsOp N i x =
      ∫ t in Set.Icc (-6) 6, phillipsKernel (fredholmSampleNode (-6) 6 N i, t) * x t :=
  fredholmRowOp_apply_eq_integral (by norm_num : (-6 : ℝ) ≤ 6) phillipsKernel
    continuous_phillipsKernel.continuousOn N i x

/-- Kernel $K_d(s, t) = d (d^2 + (s - t)^2)^{-3/2}$ of the one-dimensional `gravity` surveying
model problem at depth $d$. -/
noncomputable def gravityKernel (depth : ℝ) (p : ℝ × ℝ) : ℝ :=
  depth * (depth ^ 2 + (p.1 - p.2) ^ 2) ^ (-(3 / 2 : ℝ))

theorem gravityKernel_def (depth : ℝ) (p : ℝ × ℝ) :
    gravityKernel depth p = depth * (depth ^ 2 + (p.1 - p.2) ^ 2) ^ (-(3 / 2 : ℝ)) := by rfl

/-- Strict positivity of `gravityKernel depth p` everywhere on $\mathbb{R} \times \mathbb{R}$ when
`0 < depth`. -/
theorem gravityKernel_pos {depth : ℝ} (hd : 0 < depth) (p : ℝ × ℝ) :
    0 < gravityKernel depth p := by
  rw [gravityKernel_def]
  have hbase : 0 < depth ^ 2 + (p.1 - p.2) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg _)
  exact mul_pos hd (Real.rpow_pos_of_pos hbase _)

/-- Continuity of `gravityKernel depth` on $\mathbb{R} \times \mathbb{R}$ for `0 < depth`. -/
theorem continuous_gravityKernel {depth : ℝ} (hd : 0 < depth) :
    Continuous (gravityKernel depth) := by
  have hbase_cont : Continuous (fun p : ℝ × ℝ ↦ depth ^ 2 + (p.1 - p.2) ^ 2) := by fun_prop
  have hbase_ne : ∀ p : ℝ × ℝ, depth ^ 2 + (p.1 - p.2) ^ 2 ≠ 0 := fun p ↦
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg _)).ne'
  exact continuous_const.mul (hbase_cont.rpow_const fun p ↦ Or.inl (hbase_ne p))

/-- Smooth profile $t \mapsto \sin(\pi t) + \frac{1}{2} \sin(2 \pi t)$ of the benchmark solution
in the `gravity` model problem. -/
noncomputable def gravitySolFunc (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t) + (1 / 2) * Real.sin (2 * Real.pi * t)

theorem gravitySolFunc_def (t : ℝ) :
    gravitySolFunc t = Real.sin (Real.pi * t) + (1 / 2) * Real.sin (2 * Real.pi * t) := by rfl

/-- Continuity of `gravitySolFunc` on $\mathbb{R}$. -/
theorem continuous_gravitySolFunc : Continuous gravitySolFunc := by
  rw [funext gravitySolFunc_def]; fun_prop

/-- Exact benchmark solution $x^\dagger \in L^2([0, 1])$ of the `gravity` model problem. -/
noncomputable def gravitySol : FredholmL2 0 1 :=
  toFredholmL2 gravitySolFunc continuous_gravitySolFunc.continuousOn

theorem gravitySol_def :
    gravitySol = toFredholmL2 gravitySolFunc continuous_gravitySolFunc.continuousOn := by rfl

/-- Semi-discrete collocation row operators $A_i : L^2([0, 1]) \to \mathbb{R}$ for the `gravity`
model problem with depth parameter `depth > 0`. -/
noncomputable def gravityOp (depth : ℝ) (hd : 0 < depth) (N : ℕ) :
    ∀ _ : Fin N, FredholmL2 0 1 →L[ℝ] ℝ :=
  fredholmRowOp zero_le_one (gravityKernel depth) (continuous_gravityKernel hd).continuousOn N

theorem gravityOp_def (depth : ℝ) (hd : 0 < depth) (N : ℕ) :
    gravityOp depth hd N =
      fredholmRowOp zero_le_one (gravityKernel depth)
        (continuous_gravityKernel hd).continuousOn N := by rfl

/-- Specialization of `gravityOp` to the benchmark depth parameter $d = 1 / 4$. -/
noncomputable def gravityDefaultOp (N : ℕ) : ∀ _ : Fin N, FredholmL2 0 1 →L[ℝ] ℝ :=
  gravityOp (1 / 4) (by norm_num) N

theorem gravityDefaultOp_def (N : ℕ) :
    gravityDefaultOp N = gravityOp (1 / 4) (by norm_num) N := by rfl

/-- Integral representation of `gravityOp depth hd N i x` over `[0, 1]`. -/
theorem gravityOp_apply_eq_integral {depth : ℝ} (hd : 0 < depth) (N : ℕ) (i : Fin N)
    (x : FredholmL2 0 1) :
    gravityOp depth hd N i x =
      ∫ t in Set.Icc 0 1, gravityKernel depth (fredholmSampleNode 0 1 N i, t) * x t :=
  fredholmRowOp_apply_eq_integral zero_le_one (gravityKernel depth)
    (continuous_gravityKernel hd).continuousOn N i x

/-- Every collocation row of `gravityOp depth hd N` evaluates strictly positively on the constant
unit function in $L^2([0, 1])$. -/
theorem gravityOp_apply_const_one_pos {depth : ℝ} (hd : 0 < depth) (N : ℕ) (i : Fin N) :
    0 < gravityOp depth hd N i (toFredholmL2 (fun _ ↦ 1) continuousOn_const) := by
  rw [gravityOp_def, fredholmRowOp_apply_toFredholmL2]
  simp only [mul_one]
  let s := fredholmSampleNode 0 1 N i
  have hs : s ∈ Set.Icc 0 1 := fredholmSampleNode_mem_Icc zero_le_one N i
  let c : ℝ := depth * (depth ^ 2 + 1) ^ (-(3 / 2 : ℝ))
  have hc_pos : 0 < c :=
    mul_pos hd (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) zero_le_one) _)
  have hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ gravityKernel depth (s, t) := by
    intro t ht
    rw [gravityKernel_def]
    have hdiff : (s - t) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
    have hbase_pos : 0 < depth ^ 2 + (s - t) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg _)
    have hbase_le : depth ^ 2 + (s - t) ^ 2 ≤ depth ^ 2 + 1 := by linarith
    have hrpow :
        (depth ^ 2 + 1) ^ (-(3 / 2 : ℝ)) ≤ (depth ^ 2 + (s - t) ^ 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by norm_num)
    exact mul_le_mul_of_nonneg_left hrpow hd.le
  have hint_ker : IntegrableOn (fun t ↦ gravityKernel depth (s, t)) (Set.Icc 0 1) volume :=
    ((continuous_gravityKernel hd).comp (continuous_const.prodMk continuous_id)).continuousOn
      |>.integrableOn_Icc
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc 0 1) volume :=
    continuousOn_const.integrableOn_Icc
  have hmono := setIntegral_mono_on hint_const hint_ker measurableSet_Icc hlow
  rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul] at hmono
  exact hc_pos.trans_le hmono

/-- For every `depth > 0` and `N ≥ 1`, the stacked `gravity` operator
`piLp2 (gravityOp depth hd N)` is nonzero. -/
theorem piLp2_gravityOp_ne_zero {depth : ℝ} (hd : 0 < depth) (N : ℕ) [NeZero N] :
    piLp2 (gravityOp depth hd N) ≠ 0 := by
  intro hzero
  have h0 := (piLp2_eq_zero_iff (gravityOp depth hd N)).mp hzero 0
  have hpos := gravityOp_apply_const_one_pos hd N 0
  simp [h0] at hpos

/-- For every `N ≥ 1`, the stacked default `gravity` operator `piLp2 (gravityDefaultOp N)` is
nonzero. -/
theorem piLp2_gravityDefaultOp_ne_zero (N : ℕ) [NeZero N] :
    piLp2 (gravityDefaultOp N) ≠ 0 :=
  piLp2_gravityOp_ne_zero (by norm_num) N

/-- Diffraction kernel $K(s, t) = (\cos s + \cos t)^2 \, \mathrm{sinc}(\pi(\sin s + \sin t))^2$ of
the one-dimensional `shaw` image restoration model problem. -/
noncomputable def shawKernel (p : ℝ × ℝ) : ℝ :=
  (Real.cos p.1 + Real.cos p.2) ^ 2 * Real.sinc (Real.pi * (Real.sin p.1 + Real.sin p.2)) ^ 2

theorem shawKernel_def (p : ℝ × ℝ) :
    shawKernel p =
      (Real.cos p.1 + Real.cos p.2) ^ 2 *
        Real.sinc (Real.pi * (Real.sin p.1 + Real.sin p.2)) ^ 2 := by rfl

/-- Away from the removable singularity $\pi(\sin s + \sin t) = 0$, `shawKernel` coincides with
$(\cos s + \cos t)^2 (\sin u / u)^2$ where $u = \pi(\sin s + \sin t)$. -/
theorem shawKernel_of_ne_zero {p : ℝ × ℝ}
    (hu : Real.pi * (Real.sin p.1 + Real.sin p.2) ≠ 0) :
    shawKernel p =
      (Real.cos p.1 + Real.cos p.2) ^ 2 *
        (Real.sin (Real.pi * (Real.sin p.1 + Real.sin p.2)) /
          (Real.pi * (Real.sin p.1 + Real.sin p.2))) ^ 2 := by
  rw [shawKernel_def, Real.sinc_of_ne_zero hu]

/-- Global continuity of `shawKernel` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_shawKernel : Continuous shawKernel := by
  rw [funext shawKernel_def]
  have hu : Continuous (fun p : ℝ × ℝ ↦ Real.pi * (Real.sin p.1 + Real.sin p.2)) := by fun_prop
  have hsinc : Continuous (fun p : ℝ × ℝ ↦
      Real.sinc (Real.pi * (Real.sin p.1 + Real.sin p.2))) := Real.continuous_sinc.comp hu
  have hcos : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1 + Real.cos p.2) := by fun_prop
  exact (hcos.pow 2).mul (hsinc.pow 2)

/-- Bimodal Gaussian profile $t \mapsto 2 \exp(-6(t - 4/5)^2) + \exp(-2(t + 1/2)^2)$ of the
benchmark solution in the `shaw` model problem. -/
noncomputable def shawSolFunc (t : ℝ) : ℝ :=
  2 * Real.exp (-6 * (t - 4 / 5) ^ 2) + Real.exp (-2 * (t + 1 / 2) ^ 2)

theorem shawSolFunc_def (t : ℝ) :
    shawSolFunc t = 2 * Real.exp (-6 * (t - 4 / 5) ^ 2) + Real.exp (-2 * (t + 1 / 2) ^ 2) := by
  rfl

/-- Continuity of `shawSolFunc` on $\mathbb{R}$. -/
theorem continuous_shawSolFunc : Continuous shawSolFunc := by
  rw [funext shawSolFunc_def]; fun_prop

/-- Exact benchmark solution $x^\dagger \in L^2([-\pi / 2, \pi / 2])$ of the `shaw` model
problem. -/
noncomputable def shawSol : FredholmL2 (-(Real.pi / 2)) (Real.pi / 2) :=
  toFredholmL2 shawSolFunc continuous_shawSolFunc.continuousOn

theorem shawSol_def :
    shawSol = toFredholmL2 shawSolFunc continuous_shawSolFunc.continuousOn := by rfl

/-- Semi-discrete collocation row operators $A_i : L^2([-\pi / 2, \pi / 2]) \to \mathbb{R}$ for the
`shaw` model problem. -/
noncomputable def shawOp (N : ℕ) :
    ∀ _ : Fin N, FredholmL2 (-(Real.pi / 2)) (Real.pi / 2) →L[ℝ] ℝ :=
  fredholmRowOp (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2) shawKernel
    continuous_shawKernel.continuousOn N

theorem shawOp_def (N : ℕ) :
    shawOp N =
      fredholmRowOp (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2) shawKernel
        continuous_shawKernel.continuousOn N := by rfl

/-- Integral representation of `shawOp N i x` over `[-\pi / 2, \pi / 2]`. -/
theorem shawOp_apply_eq_integral (N : ℕ) (i : Fin N)
    (x : FredholmL2 (-(Real.pi / 2)) (Real.pi / 2)) :
    shawOp N i x =
      ∫ t in Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        shawKernel (fredholmSampleNode (-(Real.pi / 2)) (Real.pi / 2) N i, t) * x t :=
  fredholmRowOp_apply_eq_integral (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
    shawKernel continuous_shawKernel.continuousOn N i x

/-! ### Concrete infinite-dimensional instantiations on $L^2([0, 1])$ -/

/-- Concrete $O(\delta)$ noisy-data convergence rate on the infinite-dimensional Hilbert space
`FredholmL2 0 1` for the semi-discrete `gravity` operator `gravityDefaultOp N` under a nontrivial
benchmark source condition $x^\dagger = A^* e_0 \ne 0$ from $x_0 = 0$. -/
theorem gravityDefaultOp_sourceCondition_rate (N m : ℕ) [NeZero N] (hm : 0 < m) :
    let A := gravityDefaultOp N
    let γ₀ := svrgStepSizeOuter A 1
    let γ₁ := svrgStepSizeInner A m 1 (99 / 100)
    let lamdag : PiLp 2 (fun _ : Fin N ↦ ℝ) := PiLp.single 2 (0 : Fin N) (1 : ℝ)
    let xdag : FredholmL2 0 1 := (piLp2 A).adjoint lamdag
    let y := piLp2 A xdag
    ¬ FiniteDimensional ℝ (FredholmL2 0 1) ∧
      xdag ≠ 0 ∧
      IsMinimalNormSolution (piLp2 A) y 0 xdag ∧
      ∀ {δ : ℝ} {yδ : PiLp 2 (fun _ : Fin N ↦ ℝ)},
        0 < δ → ‖yδ - y‖ ≤ δ →
        ∫ ω, ‖svrgOuter A yδ m γ₀ γ₁ 0 ⌊δ⁻¹⌋₊ ω - xdag‖ ^ 2 ∂sampleMeasure N ≤
          svrgRateConst γ₀ γ₁ ‖piLp2 A‖ (maxSqOpNorm A) ((m : ℝ) / (N : ℝ))
            ‖(0 : FredholmL2 0 1) - xdag‖ ‖lamdag‖ * δ := by
  intro A γ₀ γ₁ lamdag xdag y
  have hA : piLp2 A ≠ 0 := piLp2_gravityDefaultOp_ne_zero N
  obtain ⟨hγ₀, hγ₁, hL₁, hL₀⟩ :=
    svrgStepSize_one_spec hA hm (by norm_num : (0 : ℝ) < 99 / 100)
      (by norm_num : (99 / 100 : ℝ) < 1)
  have hxdag_ne : xdag ≠ 0 := by
    intro h0
    let u : FredholmL2 0 1 := toFredholmL2 (fun _ ↦ 1) continuousOn_const
    have hinner : ⟪xdag, u⟫_ℝ = A 0 u := by
      dsimp only [xdag, lamdag]
      rw [ContinuousLinearMap.adjoint_inner_left]
      rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin N)]
      · simp
      · intro j _ hj0; simp [hj0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [h0, inner_zero_left] at hinner
    have hpos : 0 < A 0 u := gravityOp_apply_const_one_pos (by norm_num) N 0
    linarith
  have hmin : IsMinimalNormSolution (piLp2 A) y 0 xdag :=
    isMinimalNormSolution_of_sourceCondition rfl (sub_zero xdag)
  refine ⟨not_finiteDimensional_fredholmL2 zero_lt_one, hxdag_ne, hmin,
    fun hδ hyδ ↦ expect_norm_svrgOuter_floor_inv_sub_sq_le hδ hyδ hγ₀ hγ₁ hL₁ hL₀ rfl
      (sub_zero xdag)⟩

private lemma tendsto_floor_inv_nhdsGT_zero :
    Filter.Tendsto (fun δ : ℝ ↦ ⌊δ⁻¹⌋₊) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hfl : Filter.Tendsto (fun x : ℝ ↦ ⌊x⌋₊) Filter.atTop Filter.atTop :=
    tendsto_atTop_atTop.mpr fun k ↦ ⟨(k : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  exact hfl.comp tendsto_inv_nhdsGT_zero

private lemma tendsto_sq_mul_floor_inv_nhdsGT_zero :
    Filter.Tendsto (fun δ : ℝ ↦ δ ^ 2 * (⌊δ⁻¹⌋₊ : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto continuous_id 0)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ _
    positivity
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    calc
      δ ^ 2 * (⌊δ⁻¹⌋₊ : ℝ) ≤ δ ^ 2 * δ⁻¹ :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr hδ.le)) (sq_nonneg δ)
      _ = δ := by field_simp [hδ.ne']

/-- Source-free exact-data and noisy-data mean-square convergence on the infinite-dimensional
Hilbert space `FredholmL2 0 1` for the semi-discrete `gravity` system $A x = A x_{\mathrm{grav}}$
starting at $x_0 = 0$. -/
theorem gravityDefaultOp_sourceFree_convergence (N m : ℕ) [NeZero N] (hm : 0 < m) :
    let A := gravityDefaultOp N
    let y := piLp2 A gravitySol
    let γ₀ := svrgStepSizeOuter A 1
    let γ₁ := svrgStepSizeInner A m 1 (99 / 100)
    ∃! xdag : FredholmL2 0 1,
      IsMinimalNormSolution (piLp2 A) y 0 xdag ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ∫ ω, ‖svrgOuter A y m γ₀ γ₁ 0 n ω - xdag‖ ^ 2 ∂sampleMeasure N)
          Filter.atTop (nhds 0) ∧
        ∀ yδ : ℝ → PiLp 2 (fun _ : Fin N ↦ ℝ),
          (∀ δ > 0, ‖yδ δ - y‖ ≤ δ) →
          Filter.Tendsto
            (fun δ : ℝ ↦
              ∫ ω, ‖svrgOuter A (yδ δ) m γ₀ γ₁ 0 ⌊δ⁻¹⌋₊ ω - xdag‖ ^ 2 ∂sampleMeasure N)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro A y γ₀ γ₁
  have hA : piLp2 A ≠ 0 := piLp2_gravityDefaultOp_ne_zero N
  obtain ⟨hγ₀, hγ₁, hL₁, hL₀⟩ :=
    svrgStepSize_one_spec hA hm (by norm_num : (0 : ℝ) < 99 / 100)
      (by norm_num : (99 / 100 : ℝ) < 1)
  obtain ⟨xdag, hxdag, huniq⟩ :=
    existsUnique_isMinimalNormSolution (T := piLp2 A) (y := y) ⟨gravitySol, rfl⟩ 0
  refine ⟨xdag, ⟨hxdag,
    tendsto_expect_norm_svrgOuter_sub_sq_atTop hγ₀ hγ₁ hL₁ hL₀ hxdag,
    fun yδ hyδ ↦ tendsto_expect_norm_svrgOuter_noisy_sub_sq hyδ hγ₀ hγ₁ hL₁ hL₀ hxdag
      tendsto_floor_inv_nhdsGT_zero tendsto_sq_mul_floor_inv_nhdsGT_zero⟩, ?_⟩
  rintro x' ⟨hx', _, _⟩
  exact huniq x' hx'

/-- Almost-sure finite termination and stopping-index characterization of discrepancy-principle
SVRG on the infinite-dimensional Hilbert space `FredholmL2 0 1` for the semi-discrete `gravity`
system $A x = A x_{\mathrm{grav}}$ with $\tau = 101 / 100$ starting at $x_0 = 0$. -/
theorem gravityDefaultOp_discrepancy_termination (N m : ℕ) [NeZero N] :
    let A := gravityDefaultOp N
    let y := piLp2 A gravitySol
    ∃ γ₀ > 0, ∃ γ₁ > 0,
      γ₁ < 1 / maxSqOpNorm A ∧
      0 < svrgDPConst A m (101 / 100) γ₀ γ₁ ∧
      ∀ {δ : ℝ} {yδ : PiLp 2 (fun _ : Fin N ↦ ℝ)},
        0 < δ → ‖yδ - y‖ ≤ δ →
        ∀ᵐ ω ∂sampleMeasure N,
          ‖piLp2 A (svrgDPOuter A yδ m (101 / 100) δ γ₀ γ₁ 0
              (svrgDPStopIndex A yδ m (101 / 100) δ γ₀ γ₁ 0 ω) ω) - yδ‖ ≤
            (101 / 100) * δ ∧
          (∀ n < svrgDPStopIndex A yδ m (101 / 100) δ γ₀ γ₁ 0 ω,
            (101 / 100) * δ <
              ‖piLp2 A (svrgDPOuter A yδ m (101 / 100) δ γ₀ γ₁ 0 n ω) - yδ‖) ∧
          (∀ n, svrgDPStopIndex A yδ m (101 / 100) δ γ₀ γ₁ 0 ω ≤ n →
            svrgDPOuter A yδ m (101 / 100) δ γ₀ γ₁ 0 n ω =
              svrgDPOuter A yδ m (101 / 100) δ γ₀ γ₁ 0
                (svrgDPStopIndex A yδ m (101 / 100) δ γ₀ γ₁ 0 ω) ω) := by
  intro A y
  have hA : piLp2 A ≠ 0 := piLp2_gravityDefaultOp_ne_zero N
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, hγ₁L, hc₁⟩ :=
    exists_svrgDPConst_pos hA m (by norm_num : (1 : ℝ) < 101 / 100)
  exact ⟨γ₀, hγ₀, γ₁, hγ₁, hγ₁L, hc₁,
    fun hδ hyδ ↦ ae_svrgDPStopIndex_spec_of_lt_inv rfl hδ hyδ
      (by norm_num : (1 : ℝ) < 101 / 100) hγ₀ hγ₁ hγ₁L hc₁ 0⟩

end Papers.arxiv_2403_12460
