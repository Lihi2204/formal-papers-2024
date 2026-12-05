module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate derangement polynomials", arXiv:2410.09394, https://arxiv.org/abs/2410.09394.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09394.DerangementPolys
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Basic

/-!
# Probabilistic Setup, Partial Sums, and Expectation Generating Functions

Measure-theoretic i.i.d. partial-sum infrastructure on `(ℕ → Ω, Measure.infinitePi fun _ ↦ μ)`,
closure of the standing moment condition `(0 : ℝ) ∈ interior (integrableExpSet Y μ)`,
distribution invariance across arbitrary i.i.d. sequences, and formal Taylor expansions of the
expectation generating functions $E[e_\lambda^X(t)]$, $E[e_\lambda^{-X}(t)]$, and
$E[e_\lambda^{c - X}(t)]$.

## Main declarations

- `Papers.arxiv_2410_09394.zero_mem_interior_integrableExpSet_affine`,
  `Papers.arxiv_2410_09394.zero_mem_interior_integrableExpSet_neg`,
  `Papers.arxiv_2410_09394.zero_mem_interior_integrableExpSet_const_sub`,
  `Papers.arxiv_2410_09394.zero_mem_interior_integrableExpSet_const_add`: affine closure of
  the standing MGF condition.
- `Papers.arxiv_2410_09394.partialSum`: partial sums $S_k = Y_1 + \cdots + Y_k$ on
  `Measure.infinitePi (fun _ ↦ μ)`, with `mgf_partialSum` and
  `integral_degenerateDescFactorial_sum_eq` (distribution invariance).
- `Papers.arxiv_2410_09394.analyticAt_integral_degenerateExp`,
  `Papers.arxiv_2410_09394.taylorSeries_integral_degenerateExp`,
  `Papers.arxiv_2410_09394.taylorSeries_integral_degenerateExp_neg`,
  `Papers.arxiv_2410_09394.taylorSeries_integral_degenerateExp_const_sub`: analyticity and
  formal Taylor expansions at $0$ for degenerate exponential expectations.

## Source correspondence

- `main.tex`:
  - Eq. `\eqref{11}`: `(0 : ℝ) ∈ interior (integrableExpSet Y μ)`
  - Eq. `\eqref{17}`: `taylorSeries_integral_degenerateExp_const_sub`
  - Eq. `\eqref{34}`: `taylorSeries_integral_degenerateExp_neg`

## Formalization Notes

None in this prerequisite module.
-/

public section

namespace Papers.arxiv_2410_09394

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped PowerSeries

/-! ### Moment condition closure and i.i.d. partial sums -/

section PartialSums

variable {Ω : Type*}

/-- Canonical partial sum $S_k = Y_1 + \cdots + Y_k$ on the product space `(ℕ → Ω)`. -/
noncomputable def partialSum (Y : Ω → ℝ) (k : ℕ) (x : ℕ → Ω) : ℝ :=
  ∑ i ∈ Finset.range k, Y (x i)

/-- Definitional formula for `partialSum`. -/
theorem partialSum_def (Y : Ω → ℝ) (k : ℕ) (x : ℕ → Ω) :
    partialSum Y k x = ∑ i ∈ Finset.range k, Y (x i) := (rfl)

@[simp]
theorem partialSum_zero (Y : Ω → ℝ) (x : ℕ → Ω) : partialSum Y 0 x = 0 := by
  simp [partialSum_def]

@[simp]
theorem partialSum_one (Y : Ω → ℝ) (x : ℕ → Ω) : partialSum Y 1 x = Y (x 0) := by
  simp [partialSum_def]

/-- Successor recurrence $S_{k+1} = S_k + Y_{k+1}$. -/
theorem partialSum_succ (Y : Ω → ℝ) (k : ℕ) (x : ℕ → Ω) :
    partialSum Y (k + 1) x = partialSum Y k x + Y (x k) := by
  simp [partialSum_def, Finset.sum_range_succ]

@[simp]
theorem partialSum_const_one (k : ℕ) (x : ℕ → Ω) :
    partialSum (fun _ : Ω ↦ (1 : ℝ)) k x = (k : ℝ) := by
  simp [partialSum_def]

end PartialSums

section PartialSumsAndMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Affine transforms preserve the standing moment condition
`0 ∈ interior (integrableExpSet _ μ)`. -/
theorem zero_mem_interior_integrableExpSet_affine {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (a b : ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ a + b * Y ω) μ) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hY ⊢
  obtain ⟨δ, hδ, hsub⟩ := hY
  let ε : ℝ := if b = 0 then 1 else δ / |b|
  have hε : 0 < ε := by dsimp [ε]; split_ifs <;> positivity
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have htb : |t * b| < δ := by
    dsimp [ε] at ht
    split_ifs at ht with hb
    · simp [hb, hδ]
    · rw [abs_mul]; exact (lt_div_iff₀ (abs_pos.mpr hb)).mp ht
  have hint := integrable_of_mem_integrableExpSet
    (hsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact htb))
  change Integrable (fun ω ↦ Real.exp (t * (a + b * Y ω))) μ
  have heq : (fun ω ↦ Real.exp (t * (a + b * Y ω))) =
      fun ω ↦ Real.exp (t * a) * Real.exp ((t * b) * Y ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact hint.const_mul _

/-- Negation preserves the standing moment condition. -/
theorem zero_mem_interior_integrableExpSet_neg {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ -Y ω) μ) := by
  simpa using zero_mem_interior_integrableExpSet_affine hY 0 (-1)

/-- Constant subtraction `fun ω ↦ x - Y ω` preserves the standing moment condition. -/
theorem zero_mem_interior_integrableExpSet_const_sub {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (x : ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ x - Y ω) μ) := by
  simpa [sub_eq_add_neg] using zero_mem_interior_integrableExpSet_affine hY x (-1)

/-- Constant addition `fun ω ↦ x + Y ω` preserves the standing moment condition. -/
theorem zero_mem_interior_integrableExpSet_const_add {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (x : ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ x + Y ω) μ) := by
  simpa using zero_mem_interior_integrableExpSet_affine hY x 1

/-- Coordinate evaluation is measure-preserving from `Measure.infinitePi (fun _ ↦ μ)` to `μ`. -/
theorem measurePreserving_eval_infinitePi_const [IsProbabilityMeasure μ] (i : ℕ) :
    MeasurePreserving (Function.eval i) (Measure.infinitePi fun _ : ℕ ↦ μ) μ :=
  measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i

/-- Each coordinate `fun x ↦ Y (x i)` is identically distributed to `Y`. -/
theorem identDistrib_eval_comp_infinitePi [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ) (i : ℕ) :
    IdentDistrib (fun x : ℕ → Ω ↦ Y (x i)) Y (Measure.infinitePi fun _ : ℕ ↦ μ) μ := by
  have hmp := measurePreserving_eval_infinitePi_const (μ := μ) i
  have hYmap : AEMeasurable Y ((Measure.infinitePi fun _ : ℕ ↦ μ).map (Function.eval i)) := by
    rwa [hmp.map_eq]
  refine ⟨AEMeasurable.comp_quasiMeasurePreserving hY hmp.quasiMeasurePreserving, hY, ?_⟩
  rw [show (fun x : ℕ → Ω ↦ Y (x i)) = Y ∘ Function.eval i from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hYmap (measurable_pi_apply i).aemeasurable, hmp.map_eq]

/-- Coordinate variables `fun i x ↦ Y (x i)` are mutually independent under
`Measure.infinitePi (fun _ ↦ μ)`. -/
theorem iIndepFun_comp_infinitePi [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ) :
    iIndepFun (fun i (x : ℕ → Ω) ↦ Y (x i)) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).comp₀ (fun _ ↦ Y)
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun i ↦ by rw [Measure.infinitePi_map_eval]; exact hY)

/-- Moment-generating function of `partialSum Y k` equals `(mgf Y μ t) ^ k`. -/
theorem mgf_partialSum [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    (k : ℕ) (t : ℝ) :
    mgf (partialSum Y k) (Measure.infinitePi fun _ : ℕ ↦ μ) t = (mgf Y μ t) ^ k := by
  have hind := iIndepFun_comp_infinitePi (μ := μ) hY
  have hmeas : ∀ i : ℕ, AEMeasurable (fun x : ℕ → Ω ↦ Y (x i))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := fun i ↦
    AEMeasurable.comp_quasiMeasurePreserving hY
      (measurePreserving_eval_infinitePi_const (μ := μ) i).quasiMeasurePreserving
  have hsum : mgf (partialSum Y k) (Measure.infinitePi fun _ : ℕ ↦ μ) t =
      ∏ i ∈ Finset.range k,
        mgf (fun x : ℕ → Ω ↦ Y (x i)) (Measure.infinitePi fun _ : ℕ ↦ μ) t := by
    rw [show partialSum Y k = fun ω ↦ ∑ i ∈ Finset.range k, Y (ω i) from rfl]
    exact hind.mgf_sum_of_aemeasurable (s := Finset.range k) (fun i _ ↦ hmeas i)
  rw [hsum]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
    (by rw [Finset.prod_const, Finset.card_range])
  exact congrFun (mgf_congr_identDistrib (identDistrib_eval_comp_infinitePi hY i)) t

private lemma integrable_exp_mul_sum_of_ident {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] {Y : Ω → ℝ}
    {Z : ℕ → Ω' → ℝ} (hZ_indep : iIndepFun Z ν)
    (hZ_id : ∀ i : ℕ, IdentDistrib (Z i) Y ν μ) (k : ℕ) {t : ℝ}
    (ht : t ∈ integrableExpSet Y μ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ Finset.range k, Z i ω)) ν := by
  refine hZ_indep.integrable_exp_mul_sum_of_aemeasurable
    (fun i _ ↦ (hZ_id i).aemeasurable_fst) ?_
  intro i _
  have hintY : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ := integrable_of_mem_integrableExpSet ht
  have hid := (hZ_id i).comp (measurable_id.const_mul t).exp
  exact hid.symm.integrable_snd hintY

/-- Any i.i.d. partial sum $S_k$ satisfies the standing moment condition. -/
theorem zero_mem_interior_integrableExpSet_partialSum [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (k : ℕ) :
    (0 : ℝ) ∈
      interior (integrableExpSet (partialSum Y k) (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  have hYm := aemeasurable_of_mem_interior_integrableExpSet hY
  have hsub : integrableExpSet Y μ ⊆
      integrableExpSet (partialSum Y k) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    intro t ht
    change Integrable (fun x ↦ Real.exp (t * partialSum Y k x)) (Measure.infinitePi fun _ : ℕ ↦ μ)
    simpa only [partialSum_def] using
      integrable_exp_mul_sum_of_ident (iIndepFun_comp_infinitePi hYm)
        (identDistrib_eval_comp_infinitePi hYm) k ht
  exact interior_mono hsub hY

/-- Integrability of `degenerateDescFactorial lam (X ω) n` under the standing moment condition. -/
theorem integrable_degenerateDescFactorial {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (lam : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ degenerateDescFactorial lam (X ω) n) μ := by
  have heq : (fun ω ↦ degenerateDescFactorial lam (X ω) n) =
      fun ω ↦ ∑ l ∈ Finset.range (n + 1), degenerateStirlingFirst lam n l * (X ^ l) ω := by
    ext ω; simp [degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
  rw [heq]
  exact integrable_finsetSum _ fun l _ ↦
    (integrable_pow_of_mem_interior_integrableExpSet hX l).const_mul _

/-- Integrability of `Combinatorics.degenerateAscFactorial lam (X ω) n` under the standing moment
condition. -/
theorem integrable_degenerateAscFactorial {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (lam : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ Combinatorics.degenerateAscFactorial lam (X ω) n) μ := by
  have heq : (fun ω ↦ Combinatorics.degenerateAscFactorial lam (X ω) n) =
      fun ω ↦ (-1 : ℝ) ^ n * degenerateDescFactorial lam (-X ω) n := by
    ext ω
    exact Combinatorics.degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial
      lam (X ω) n
  rw [heq]
  exact (integrable_degenerateDescFactorial
    (zero_mem_interior_integrableExpSet_neg hX) lam n).const_mul _

/-- Distribution invariance of $E[(S_k)_{n, \lambda}]$ over any sequence `(Z, ν)` of mutually
independent identically distributed copies of `Y`. -/
theorem integral_degenerateDescFactorial_sum_eq [IsProbabilityMeasure μ] {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] {Y : Ω → ℝ}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) {Z : ℕ → Ω' → ℝ}
    (hZ_indep : iIndepFun Z ν) (hZ_id : ∀ i : ℕ, IdentDistrib (Z i) Y ν μ)
    (lam : ℝ) (k n : ℕ) :
    ∫ ω, degenerateDescFactorial lam (∑ i ∈ Finset.range k, Z i ω) n ∂ν =
      ∫ x, degenerateDescFactorial lam (partialSum Y k x) n
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hYm := aemeasurable_of_mem_interior_integrableExpSet hY
  let S_Z : Ω' → ℝ := fun ω ↦ ∑ i ∈ Finset.range k, Z i ω
  have hS_sub : integrableExpSet Y μ ⊆ integrableExpSet S_Z ν := fun t ht ↦
    integrable_exp_mul_sum_of_ident hZ_indep hZ_id k ht
  have hS_int : (0 : ℝ) ∈ interior (integrableExpSet S_Z ν) := interior_mono hS_sub hY
  have hP_int := zero_mem_interior_integrableExpSet_partialSum hY k
  have hmgf_eq : mgf S_Z ν = mgf (partialSum Y k) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    ext t
    have hs1 : mgf S_Z ν t = ∏ i ∈ Finset.range k, mgf (Z i) ν t :=
      hZ_indep.mgf_sum_of_aemeasurable (fun i _ ↦ (hZ_id i).aemeasurable_fst)
    rw [hs1, mgf_partialSum hYm k t]
    exact (Finset.prod_congr rfl fun i _ ↦
      congrFun (mgf_congr_identDistrib (hZ_id i)) t).trans
      (by rw [Finset.prod_const, Finset.card_range])
  have hmom_eq : ∀ m : ℕ, ∫ ω, S_Z ω ^ m ∂ν =
      ∫ x, partialSum Y k x ^ m ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := fun m ↦ by
    have h1 := iteratedDeriv_mgf_zero hS_int m
    have h2 := iteratedDeriv_mgf_zero hP_int m
    rw [hmgf_eq] at h1
    simpa using h1.symm.trans h2
  have hsum1 : ∫ ω, degenerateDescFactorial lam (S_Z ω) n ∂ν =
      ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * ∫ ω, S_Z ω ^ m ∂ν := by
    simp_rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
    rw [integral_finsetSum _ fun m _ ↦
      (integrable_pow_of_mem_interior_integrableExpSet hS_int m).const_mul _]
    exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
  have hsum2 : ∫ x, degenerateDescFactorial lam (partialSum Y k x) n
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
      ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m *
        ∫ x, partialSum Y k x ^ m ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
    simp_rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
    rw [integral_finsetSum _ fun m _ ↦
      (integrable_pow_of_mem_interior_integrableExpSet hP_int m).const_mul _]
    exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
  rw [hsum1, hsum2]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hmom_eq m]

/-- For the deterministic unit variable $Y = 1$, $E[(S_j)_{n, \lambda}] = (j)_{n, \lambda}$. -/
theorem integral_degenerateDescFactorial_partialSum_const_one [IsProbabilityMeasure μ]
    (lam : ℝ) (j n : ℕ) :
    ∫ x, degenerateDescFactorial lam (partialSum (fun _ : Ω ↦ (1 : ℝ)) j x) n
        ∂(Measure.infinitePi fun _ : ℕ ↦ μ) =
      degenerateDescFactorial lam (j : ℝ) n := by
  simp [partialSum_const_one]

end PartialSumsAndMoments

/-! ### Expectation generating functions and formal Taylor expansions -/

section ExpectationEGFs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For $|\lambda t| < 1$, $E[e_\lambda^X(t)] = M_X(L_\lambda(t))$. -/
theorem integral_degenerateExp_eq_mgf (X : Ω → ℝ) (lam t : ℝ) (ht : |lam * t| < 1) :
    ∫ ω, Real.degenerateExp lam (X ω) t ∂μ = mgf X μ (degLogParam lam t) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hpt : (fun ω ↦ Real.degenerateExp lam (X ω) t) =
      fun ω ↦ Real.exp (degLogParam lam t * X ω) := by
    ext ω; exact degenerateExp_eq_exp_degLogParam (X ω) t hpos
  rw [hpt]; rfl

/-- For $|\lambda t| < 1$, $E[e_\lambda^{c + X}(t)] = e^{c L_\lambda(t)} M_X(L_\lambda(t))$. -/
theorem integral_degenerateExp_const_add_eq (X : Ω → ℝ) (lam c t : ℝ) (ht : |lam * t| < 1) :
    ∫ ω, Real.degenerateExp lam (c + X ω) t ∂μ =
      Real.exp (c * degLogParam lam t) * mgf X μ (degLogParam lam t) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hpt : (fun ω ↦ Real.degenerateExp lam (c + X ω) t) =
      fun ω ↦ Real.exp (c * degLogParam lam t) * Real.exp (degLogParam lam t * X ω) := by
    ext ω; rw [degenerateExp_eq_exp_degLogParam _ t hpos, ← Real.exp_add]; congr 1; ring
  rw [hpt, integral_const_mul]; rfl

/-- For $|\lambda t| < 1$, $E[e_\lambda^{c - X}(t)] = e^{c L_\lambda(t)} M_X(-L_\lambda(t))$. -/
theorem integral_degenerateExp_const_sub_eq (X : Ω → ℝ) (lam c t : ℝ) (ht : |lam * t| < 1) :
    ∫ ω, Real.degenerateExp lam (c - X ω) t ∂μ =
      Real.exp (c * degLogParam lam t) * mgf X μ (-degLogParam lam t) := by
  have h := integral_degenerateExp_const_add_eq (μ := μ) (-X) lam c t ht
  rw [mgf_neg] at h
  simpa only [Pi.neg_apply, ← sub_eq_add_neg] using h

/-- For $|\lambda t| < 1$, $E[e_\lambda^{-X}(t)] = M_X(-L_\lambda(t))$. -/
theorem integral_degenerateExp_neg_eq (X : Ω → ℝ) (lam t : ℝ) (ht : |lam * t| < 1) :
    ∫ ω, Real.degenerateExp lam (-X ω) t ∂μ = mgf X μ (-degLogParam lam t) := by
  have h := integral_degenerateExp_const_sub_eq (μ := μ) X lam 0 t ht
  simpa using h

/-- Neighborhood predicate $|\lambda t| < 1$ around $t = 0$. -/
theorem eventually_abs_mul_lt_one (lam : ℝ) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |lam * t| < 1 := by
  have hc : Continuous (fun t : ℝ ↦ |lam * t|) := by fun_prop
  exact (hc.tendsto 0).eventually (Iio_mem_nhds (by norm_num : |lam * (0 : ℝ)| ∈ Set.Iio 1))

/-- Analyticity of $t \mapsto E[e_\lambda^X(t)]$ at $0$. -/
theorem analyticAt_integral_degenerateExp {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (lam : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (X ω) t ∂μ) 0 := by
  have hev : (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (X ω) t ∂μ) =ᶠ[𝓝 0]
      fun t : ℝ ↦ mgf X μ (degLogParam lam t) := by
    filter_upwards [eventually_abs_mul_lt_one lam] with t ht
    exact integral_degenerateExp_eq_mgf X lam t ht
  exact AnalyticAt.congr
    ((analyticAt_mgf hX).comp_of_eq (analyticAt_degLogParam lam) (degLogParam_zero_arg lam))
    hev.symm

/-- Formal Taylor series of $t \mapsto E[e_\lambda^X(t)]$ at $0$:
$\sum_{n=0}^{\infty} E[(X)_{n, \lambda}] \frac{t^n}{n!}$. -/
theorem taylorSeries_integral_degenerateExp {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (lam : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (X ω) t ∂μ) 0 =
      PowerSeries.mk fun n : ℕ ↦
        (n.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (X ω) n ∂μ := by
  have hev : (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (X ω) t ∂μ) =ᶠ[𝓝 0]
      fun t : ℝ ↦ mgf X μ (degLogParam lam t) := by
    filter_upwards [eventually_abs_mul_lt_one lam] with t ht
    exact integral_degenerateExp_eq_mgf X lam t ht
  rw [TauCeti.taylorSeries_congr hev,
    show (fun t : ℝ ↦ mgf X μ (degLogParam lam t)) = mgf X μ ∘ degLogParam lam from rfl,
    taylorSeries_comp_zero (analyticAt_mgf hX) (analyticAt_degLogParam lam)
      (degLogParam_zero_arg lam),
    taylorSeries_degLogParam lam]
  have hmgf_ts : TauCeti.taylorSeries (mgf X μ) 0 =
      PowerSeries.mk fun m : ℕ ↦
        algebraMap ℚ ℝ (1 / (m.factorial : ℚ)) * ∫ ω, X ω ^ m ∂μ := by
    have hp := hasFPowerSeriesAt_mgf hX
    ext m
    rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
    simp [div_eq_inv_mul]
  rw [hmgf_ts]
  ext n
  rw [coeff_subst_degLog lam (fun m ↦ ∫ ω, X ω ^ m ∂μ) n, PowerSeries.coeff_mk]
  simp only [one_div, map_inv₀, map_natCast]
  congr 1
  simp_rw [degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
  rw [integral_finsetSum _ fun m _ ↦
    (integrable_pow_of_mem_interior_integrableExpSet hX m).const_mul _]
  exact Finset.sum_congr rfl fun m _ ↦ (integral_const_mul _ _).symm

/-- Analyticity of $t \mapsto E[e_\lambda^{-X}(t)]$ at $0$. -/
theorem analyticAt_integral_degenerateExp_neg {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (lam : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (-X ω) t ∂μ) 0 :=
  analyticAt_integral_degenerateExp (zero_mem_interior_integrableExpSet_neg hX) lam

/-- Formal Taylor series Eq. `\eqref{34}`:
$E[e_\lambda^{-X}(t)] =
\sum_{n=0}^{\infty} (-1)^n E[\langle X \rangle_{n, \lambda}] \frac{t^n}{n!}$. -/
theorem taylorSeries_integral_degenerateExp_neg {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (lam : ℝ) :
    TauCeti.taylorSeries
        (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (-X ω) t ∂μ) 0 =
      PowerSeries.mk fun n : ℕ ↦
        (n.factorial : ℝ)⁻¹ *
          ((-1 : ℝ) ^ n * ∫ ω, Combinatorics.degenerateAscFactorial lam (X ω) n ∂μ) := by
  rw [taylorSeries_integral_degenerateExp (zero_mem_interior_integrableExpSet_neg hX) lam]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp_rw [degenerateDescFactorial_neg_eq, integral_const_mul]

/-- Analyticity of $t \mapsto E[e_\lambda^{x - X}(t)]$ at $0$. -/
theorem analyticAt_integral_degenerateExp_const_sub {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (lam x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (x - X ω) t ∂μ) 0 :=
  analyticAt_integral_degenerateExp (zero_mem_interior_integrableExpSet_const_sub hX x) lam

/-- Formal Taylor series Eq. `\eqref{17}`:
$E[e_\lambda^{x - X}(t)] = \sum_{n=0}^{\infty} E[(x - X)_{n, \lambda}] \frac{t^n}{n!}$. -/
theorem taylorSeries_integral_degenerateExp_const_sub {X : Ω → ℝ}
    (hX : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (lam x : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ ∫ ω, Real.degenerateExp lam (x - X ω) t ∂μ) 0 =
      PowerSeries.mk fun n : ℕ ↦
        (n.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (x - X ω) n ∂μ :=
  taylorSeries_integral_degenerateExp (zero_mem_interior_integrableExpSet_const_sub hX x) lam

/-- Analyticity of $t \mapsto (1 - x t)^{-1}$ at $0$. -/
theorem analyticAt_inv_one_sub_const_mul (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 - x * t)⁻¹) 0 :=
  (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by norm_num)

/-- Formal Taylor series of $t \mapsto (1 - x t)^{-1}$ at $0$ is $\sum_{k=0}^\infty x^k t^k$. -/
theorem taylorSeries_inv_one_sub_const_mul (x : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ (1 - x * t)⁻¹) 0 = PowerSeries.mk fun k : ℕ ↦ x ^ k := by
  let r : ℝ := if x = 0 then 1 else |x|⁻¹
  have hr : 0 < r := by dsimp [r]; split_ifs <;> positivity
  have hp : HasFPowerSeriesAt (fun t : ℝ ↦ (1 - x * t)⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ
        fun k : ℕ ↦ ((k.factorial : ℝ) * x ^ k) / (k.factorial : ℝ)) 0 := by
    refine hasFPowerSeriesAt_of_hasSum_ev hr
        (c := fun k ↦ (k.factorial : ℝ) * x ^ k) fun t ht ↦ ?_
    have hxt : |x * t| < 1 := by
      dsimp [r] at ht; split_ifs at ht with hx
      · simp [hx]
      · rw [abs_mul]; exact (mul_lt_mul_of_pos_left ht (abs_pos.mpr hx)).trans_eq
          (mul_inv_cancel₀ (abs_ne_zero.mpr hx))
    refine (hasSum_geometric_of_abs_lt_one hxt).congr_fun fun k ↦ ?_
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [mul_pow]; field_simp [hk]
  ext k; rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]

/-- Formal Taylor series of $t \mapsto \exp(x t)$ at $0$ is
$\sum_{k=0}^\infty \frac{x^k}{k!} t^k$. -/
theorem taylorSeries_exp_const_mul (x : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ Real.exp (x * t)) 0 =
      PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * x ^ k := by
  have hp : HasFPowerSeriesAt (fun t : ℝ ↦ Real.exp (x * t))
      (FormalMultilinearSeries.ofScalars ℝ fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) 0 := by
    refine hasFPowerSeriesAt_of_hasSum_ev zero_lt_one
        (c := fun k ↦ x ^ k) fun t _ ↦ ?_
    have hexp := NormedSpace.expSeries_div_hasSum_exp (x * t)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    refine hexp.congr_fun fun k ↦ ?_
    rw [mul_pow]; ring
  ext k; rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  ring

end ExpectationEGFs

end Papers.arxiv_2410_09394
