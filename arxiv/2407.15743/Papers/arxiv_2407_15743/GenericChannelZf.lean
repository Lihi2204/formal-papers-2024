module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Cache-Aided MIMO Communications: DoF Analysis and Transmitter
   Optimization", arXiv:2407.15743 (v3), https://arxiv.org/abs/2407.15743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Generic-Channel Zero-Forcing Linear Decodability for Cache-Aided MIMO

This module provides the shared generic-channel zero-forcing (ZF) linear-decodability engine for
*Cache-Aided MIMO Communications: DoF Analysis and Transmitter Optimization* (`arXiv:2407.15743v3`)
under standard Lean axioms:

1. **Canonical i.i.d. complex Gaussian MIMO channel measure**: coordinate equivalences
   `mimoChannelEntryEquiv`, `mimoChannelEntryMeasurableEquiv`, and `mimoChannelEntryHomeomorph`
   between `Fin K → Matrix (Fin G) (Fin L) ℂ` and `Fin K × Fin G × Fin L → ℂ`, the product law
   `iidComplexGaussianChannelMeasure K G L` built from
   `ProbabilityTheory.stdComplexGaussianMeasure`, probability-measure and atomlessness results,
   and Lebesgue volume preservation.
2. **Zariski-open nonvanishing loci of complex multivariate polynomials**: openness, density, and
   almost-sure nonvanishing under product atomless `σ`-finite measures (hence both
   `iidComplexGaussianChannelMeasure K G L` and Lebesgue `volume`).
3. **Standard first-`β`-row receive projection (`stdRxCombiner`)**: projection onto the first `β`
   receive antennas and its action on channel matrices and received vectors.
4. **Generic-channel ZF linear decodability (`exists_generic_channel_set_zf_blocks_decodable`)**:
   combining Hall's marriage theorem, a universal Cramer/adjugate polynomial kernel
   parameterization, and a `GL_L(ℂ)` column change of basis to construct a Zariski-open, dense,
   almost-sure channel set `𝒰` on which every scheduled block admits ZF transmit beamformers
   whose effective received vectors at each target user are linearly independent.

## Main declarations

- `Papers.arxiv_2407_15743.mimoChannelEntryEquiv`,
  `Papers.arxiv_2407_15743.mimoChannelEntryMeasurableEquiv`,
  `Papers.arxiv_2407_15743.mimoChannelEntryHomeomorph`
- `Papers.arxiv_2407_15743.iidComplexGaussianChannelMeasure`,
  `Papers.arxiv_2407_15743.isProbabilityMeasure_iidComplexGaussianChannelMeasure`,
  `Papers.arxiv_2407_15743.noAtoms_stdComplexGaussianMeasure`,
  `Papers.arxiv_2407_15743.volume_preserving_mimoChannelEntryMeasurableEquiv`
- `Papers.arxiv_2407_15743.isOpen_setOf_mvPolynomial_eval_ne_zero`,
  `Papers.arxiv_2407_15743.dense_setOf_mvPolynomial_eval_ne_zero`,
  `Papers.arxiv_2407_15743.measure_setOf_mvPolynomial_eval_eq_zero_of_noAtoms_pi`,
  `Papers.arxiv_2407_15743.ae_mvPolynomial_eval_ne_zero_iidComplexGaussian`,
  `Papers.arxiv_2407_15743.ae_mvPolynomial_eval_ne_zero_volume`
- `Papers.arxiv_2407_15743.stdRxCombiner`,
  `Papers.arxiv_2407_15743.stdRxCombiner_conjTranspose_mul_apply`,
  `Papers.arxiv_2407_15743.stdRxCombiner_conjTranspose_mulVec_apply`
- `Papers.arxiv_2407_15743.exists_generic_channel_set_zf_blocks_decodable`

## Source correspondence

- `SystemModel.tex` (`\label{section:sys_model}`, i.i.d. zero-mean
  unit-variance complex Gaussian MIMO channels `H_k ∈ ℂ^{G × L}`),
- `DoF.tex` (Theorem 1 `\label{Th:DoF}`, Theorem 2
  `\label{Th:linear_achievablity}`, `\eqref{eq:beamforming_in_nullspace}`),
- `LinearAchievableTransmissionSchemes.tex`
  (Theorem 4 `\label{Th:Scheduling Mechanism}` and multicast ZF decodability).
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2407_15743

/-! ### 1. Canonical i.i.d. Complex Gaussian MIMO Channel Measure -/

section ChannelMeasure

/-- Flattening equivalence identifying a family of `K` complex `G × L` MIMO channel matrices with
its `Fin K × Fin G × Fin L` entry array. -/
def mimoChannelEntryEquiv (K G L : ℕ) :
    (Fin K → Matrix (Fin G) (Fin L) ℂ) ≃ (Fin K × Fin G × Fin L → ℂ) where
  toFun H p := H p.1 p.2.1 p.2.2
  invFun x k := Matrix.of fun g l ↦ x (k, g, l)
  left_inv H := by funext k; ext g l; rfl
  right_inv x := by funext ⟨k, g, l⟩; rfl

@[simp]
lemma mimoChannelEntryEquiv_apply (K G L : ℕ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (p : Fin K × Fin G × Fin L) :
    mimoChannelEntryEquiv K G L H p = H p.1 p.2.1 p.2.2 := by rfl

@[simp]
lemma mimoChannelEntryEquiv_symm_apply (K G L : ℕ) (x : Fin K × Fin G × Fin L → ℂ)
    (k : Fin K) (g : Fin G) (l : Fin L) :
    (mimoChannelEntryEquiv K G L).symm x k g l = x (k, g, l) := by rfl

/-- Measurable equivalence identifying `K` complex `G × L` MIMO channel matrices with their entry
array on `Fin K × Fin G × Fin L`. -/
def mimoChannelEntryMeasurableEquiv (K G L : ℕ) :
    (Fin K → Matrix (Fin G) (Fin L) ℂ) ≃ᵐ (Fin K × Fin G × Fin L → ℂ) where
  toEquiv := mimoChannelEntryEquiv K G L
  measurable_toFun := Measurable.of_eval fun p ↦
    (Matrix.measurable_apply (i := p.2.1) (j := p.2.2)).comp (measurable_pi_apply p.1)
  measurable_invFun := Measurable.of_eval fun k ↦
    Matrix.measurable_iff.mpr fun g l ↦ measurable_pi_apply (k, g, l)

@[simp]
lemma mimoChannelEntryMeasurableEquiv_toEquiv (K G L : ℕ) :
    (mimoChannelEntryMeasurableEquiv K G L).toEquiv = mimoChannelEntryEquiv K G L := by rfl

@[simp]
lemma mimoChannelEntryMeasurableEquiv_apply (K G L : ℕ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (p : Fin K × Fin G × Fin L) :
    mimoChannelEntryMeasurableEquiv K G L H p = H p.1 p.2.1 p.2.2 := by rfl

@[simp]
lemma mimoChannelEntryMeasurableEquiv_symm_apply (K G L : ℕ) (x : Fin K × Fin G × Fin L → ℂ)
    (k : Fin K) (g : Fin G) (l : Fin L) :
    (mimoChannelEntryMeasurableEquiv K G L).symm x k g l = x (k, g, l) := by rfl

/-- Homeomorphism identifying `K` complex `G × L` MIMO channel matrices with their entry array on
`Fin K × Fin G × Fin L`. -/
def mimoChannelEntryHomeomorph (K G L : ℕ) :
    (Fin K → Matrix (Fin G) (Fin L) ℂ) ≃ₜ (Fin K × Fin G × Fin L → ℂ) where
  toEquiv := mimoChannelEntryEquiv K G L
  continuous_toFun := by
    change Continuous fun (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (p : Fin K × Fin G × Fin L) ↦
      H p.1 p.2.1 p.2.2
    exact continuous_pi fun p ↦
      (continuous_apply p.2.2).comp ((continuous_apply p.2.1).comp (continuous_apply p.1))
  continuous_invFun := by
    change Continuous fun (x : Fin K × Fin G × Fin L → ℂ) k ↦ Matrix.of fun g l ↦ x (k, g, l)
    exact continuous_pi fun k ↦
      continuous_pi fun g ↦ continuous_pi fun l ↦ continuous_apply (k, g, l)

@[simp]
lemma mimoChannelEntryHomeomorph_toEquiv (K G L : ℕ) :
    (mimoChannelEntryHomeomorph K G L).toEquiv = mimoChannelEntryEquiv K G L := by rfl

@[simp]
lemma mimoChannelEntryHomeomorph_apply (K G L : ℕ) (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (p : Fin K × Fin G × Fin L) :
    mimoChannelEntryHomeomorph K G L H p = H p.1 p.2.1 p.2.2 := by rfl

@[simp]
lemma mimoChannelEntryHomeomorph_symm_apply (K G L : ℕ) (x : Fin K × Fin G × Fin L → ℂ)
    (k : Fin K) (g : Fin G) (l : Fin L) :
    (mimoChannelEntryHomeomorph K G L).symm x k g l = x (k, g, l) := by rfl

/-- Canonical i.i.d. zero-mean unit-variance circularly symmetric complex Gaussian (`𝒞𝒩(0, 1)`)
distribution on the MIMO channel tuple `H : Fin K → Matrix (Fin G) (Fin L) ℂ`. -/
def iidComplexGaussianChannelMeasure (K G L : ℕ) :
    MeasureTheory.Measure (Fin K → Matrix (Fin G) (Fin L) ℂ) :=
  (MeasureTheory.Measure.pi
      (fun _ : Fin K × Fin G × Fin L ↦ ProbabilityTheory.stdComplexGaussianMeasure)).map
    (mimoChannelEntryMeasurableEquiv K G L).symm

/-- Definitional unfolding of `iidComplexGaussianChannelMeasure`. -/
lemma iidComplexGaussianChannelMeasure_def (K G L : ℕ) :
    iidComplexGaussianChannelMeasure K G L =
      (MeasureTheory.Measure.pi
          (fun _ : Fin K × Fin G × Fin L ↦ ProbabilityTheory.stdComplexGaussianMeasure)).map
        (mimoChannelEntryMeasurableEquiv K G L).symm := by rfl

/-- `iidComplexGaussianChannelMeasure K G L` is a probability measure on MIMO channel tuples. -/
theorem isProbabilityMeasure_iidComplexGaussianChannelMeasure (K G L : ℕ) :
    MeasureTheory.IsProbabilityMeasure (iidComplexGaussianChannelMeasure K G L) := by
  rw [iidComplexGaussianChannelMeasure_def]
  infer_instance

/-- The standard circularly symmetric complex Gaussian measure `stdComplexGaussianMeasure` assigns
measure zero to every singleton `{z} ⊆ ℂ`. -/
theorem noAtoms_stdComplexGaussianMeasure :
    MeasureTheory.NullSingletonClass ProbabilityTheory.stdComplexGaussianMeasure := by
  refine ⟨fun z ↦ ?_⟩
  have hpre : ({z} : Set ℂ) = Complex.measurableEquivRealProd ⁻¹' {(z.re, z.im)} := by
    ext w; simp [Complex.ext_iff]
  rw [hpre, ← Complex.measurableEquivRealProd.map_apply]
  have hmap : ProbabilityTheory.stdComplexGaussianMeasure.map Complex.measurableEquivRealProd =
      (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)).prod
        (ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0)) :=
    ProbabilityTheory.map_re_im_stdComplexGaussianMeasure
  rw [hmap, ← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod]
  have h0 : ProbabilityTheory.gaussianReal 0 (2⁻¹ : ℝ≥0) {z.re} = 0 :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (by norm_num)
      (MeasureTheory.measure_singleton z.re)
  rw [h0, zero_mul]

/-- Flattening MIMO channel matrices to their entry array preserves product Lebesgue volume. -/
theorem volume_preserving_mimoChannelEntryMeasurableEquiv (K G L : ℕ) :
    MeasureTheory.MeasurePreserving (mimoChannelEntryMeasurableEquiv K G L)
      MeasureTheory.volume MeasureTheory.volume := by
  refine ⟨(mimoChannelEntryMeasurableEquiv K G L).measurable, ?_⟩
  rw [MeasureTheory.volume_pi]
  refine (MeasureTheory.Measure.pi_eq fun s hs ↦ ?_).symm
  rw [(mimoChannelEntryMeasurableEquiv K G L).map_apply]
  let boxK : Fin K → Set (Matrix (Fin G) (Fin L) ℂ) := fun k ↦
    (Matrix.ofMeasurableEquiv (Fin G) (Fin L) ℂ).symm ⁻¹'
      (Set.univ.pi fun g : Fin G ↦ Set.univ.pi fun l : Fin L ↦ s (k, g, l))
  have hpre : (mimoChannelEntryMeasurableEquiv K G L) ⁻¹' Set.univ.pi s = Set.univ.pi boxK := by
    ext H; simp [boxK, Set.mem_pi, Prod.forall]
  rw [hpre, MeasureTheory.Measure.pi_pi]
  have hK (k : Fin K) :
      MeasureTheory.volume (boxK k) =
        ∏ g : Fin G, ∏ l : Fin L, MeasureTheory.volume (s (k, g, l)) := by
    have hmp := (Matrix.volume_preserving_ofMeasurableEquiv (Fin G) (Fin L) ℂ).symm
      (Matrix.ofMeasurableEquiv (Fin G) (Fin L) ℂ)
    have hmeas : MeasurableSet
        (Set.univ.pi fun g : Fin G ↦ Set.univ.pi fun l : Fin L ↦ s (k, g, l)) :=
      MeasurableSet.univ_pi fun g ↦ MeasurableSet.univ_pi fun l ↦ hs (k, g, l)
    rw [show MeasureTheory.volume (boxK k) =
        MeasureTheory.volume (Set.univ.pi fun g : Fin G ↦ Set.univ.pi fun l : Fin L ↦ s (k, g, l))
      from hmp.measure_preimage hmeas.nullMeasurableSet]
    simp_rw [MeasureTheory.volume_pi_pi]
  simp_rw [hK]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fintype.prod_prod_type]

end ChannelMeasure

/-! ### 2. Openness, Density, and A.S. Nonvanishing of Multivariate Complex Polynomials -/

section PolynomialZariski

private lemma nullSingletonClass_volume_complex :
    MeasureTheory.NullSingletonClass (MeasureTheory.volume : MeasureTheory.Measure ℂ) := by
  refine ⟨fun z ↦ ?_⟩
  have hpre : ({z} : Set ℂ) = Complex.measurableEquivRealProd ⁻¹' {(z.re, z.im)} := by
    ext w; simp [Complex.ext_iff]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_singleton _).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod, ← Set.singleton_prod_singleton,
    MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton, zero_mul]

/-- The nonvanishing locus of a complex multivariate polynomial is open in the product topology. -/
theorem isOpen_setOf_mvPolynomial_eval_ne_zero {ι : Type*} (p : MvPolynomial ι ℂ) :
    IsOpen {x : ι → ℂ | MvPolynomial.eval x p ≠ 0} :=
  isOpen_ne.preimage (MvPolynomial.continuous_eval p)

/-- The nonvanishing locus of any nonzero complex multivariate polynomial is dense. -/
theorem dense_setOf_mvPolynomial_eval_ne_zero {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    Dense {x : ι → ℂ | MvPolynomial.eval x p ≠ 0} := by
  have hy_ex : ∃ y : ι → ℂ, MvPolynomial.eval y p ≠ 0 := by
    by_contra h; push Not at h
    exact hp (MvPolynomial.funext fun y ↦ by rw [h y, map_zero])
  obtain ⟨y, hy⟩ := hy_ex
  intro x
  let f : ℂ → (ι → ℂ) := fun t i ↦ x i + t * (y i - x i)
  have hf_cont : Continuous f :=
    continuous_pi fun i ↦ continuous_const.add (continuous_id.mul continuous_const)
  let q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p
  have hq_eval (t : ℂ) : Polynomial.eval t q = MvPolynomial.eval (f t) p := by
    change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C
      (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p) =
      MvPolynomial.eval (f t) p
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c; simp
    · funext i; simp [f]
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have h1 := hq_eval 1
    rw [h0, Polynomial.eval_zero, show f 1 = y by funext i; simp [f]] at h1
    exact hy h1.symm
  let seq : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds (0 : ℂ)) := by
    have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop).comp (Filter.tendsto_add_atTop_nat 1))
    simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hftendsto : Filter.Tendsto (fun n ↦ f (seq n)) Filter.atTop (nhds x) := by
    have hf0 : f 0 = x := by funext i; simp [f]
    simpa [hf0, Function.comp_def] using (hf_cont.tendsto 0).comp hseq_tendsto
  have hseq_inj : Function.Injective seq := fun a b hab ↦
    Nat.succ.inj (Nat.cast_injective (inv_injective hab))
  have hfin : ({n : ℕ | Polynomial.eval (seq n) q = 0}).Finite := by
    have hsub : {n : ℕ | Polynomial.eval (seq n) q = 0} ⊆
        seq ⁻¹' (q.roots.toFinset : Set ℂ) := fun n hn ↦ by
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hq_ne).mpr hn
    exact ((q.roots.toFinset.finite_toSet).preimage hseq_inj.injOn).subset hsub
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine mem_closure_of_tendsto hftendsto <| Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  change MvPolynomial.eval (f (seq n)) p ≠ 0
  rw [← hq_eval (seq n)]
  intro hzero
  have hle : n ≤ N := hN hzero
  omega

private lemma measure_setOf_mvPolynomial_eval_eq_zero_fin :
    ∀ (n : ℕ) (μ : Fin n → MeasureTheory.Measure ℂ)
      [∀ i, MeasureTheory.SigmaFinite (μ i)]
      [∀ i, MeasureTheory.NullSingletonClass (μ i)]
      {p : MvPolynomial (Fin n) ℂ}, p ≠ 0 →
      MeasureTheory.Measure.pi μ {x : Fin n → ℂ | MvPolynomial.eval x p = 0} = 0
  | 0, μ, _, _, p, hp => by
    have hemp : {x : Fin 0 → ℂ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ hp (MvPolynomial.funext fun y ↦ by rw [Subsingleton.elim y x, hx, map_zero])
    rw [hemp, MeasureTheory.measure_empty]
  | n + 1, μ, _, _, p, hp => by
    let q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n p
    have hq_ne : q ≠ 0 := fun h0 ↦
      hp ((MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [q] using h0))
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    let S : Set (Fin (n + 1) → ℂ) := {x | MvPolynomial.eval x p = 0}
    have hS_meas : MeasurableSet S :=
      (isClosed_singleton.preimage (MvPolynomial.continuous_eval p)).measurableSet
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    let μ' : Fin n → MeasureTheory.Measure ℂ := fun j ↦ μ ((0 : Fin (n + 1)).succAbove j)
    let ν : MeasureTheory.Measure (Fin n → ℂ) := MeasureTheory.Measure.pi μ'
    have hmp : MeasureTheory.MeasurePreserving e.symm ((μ 0).prod ν) (MeasureTheory.Measure.pi μ) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm e
    rw [← hmp.measure_preimage hS_meas.nullMeasurableSet,
      MeasureTheory.Measure.prod_apply_symm (e.symm.measurable hS_meas)]
    have hae_lc : ∀ᵐ x' ∂ν, MvPolynomial.eval x' q.leadingCoeff ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simpa using measure_setOf_mvPolynomial_eval_eq_zero_fin n μ' hlc
    have hae : ∀ᵐ x' ∂ν, μ 0 ((fun z : ℂ ↦ (z, x')) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
      filter_upwards [hae_lc] with x' hx'
      let r : Polynomial ℂ := Polynomial.map (MvPolynomial.eval x') q
      have hr_ne : r ≠ 0 := fun hr0 ↦ by
        have hcoeff : r.coeff q.natDegree = 0 := by simp [hr0]
        rw [Polynomial.coeff_map, Polynomial.coeff_natDegree] at hcoeff
        exact hx' hcoeff
      have hslice : (fun z : ℂ ↦ (z, x')) ⁻¹' (e.symm ⁻¹' S) = (r.roots.toFinset : Set ℂ) := by
        ext z
        have he_cons : e.symm (z, x') = Fin.cons z x' := by simp [e]
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, he_cons,
          MvPolynomial.eval_eq_eval_mv_eval', Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots hr_ne, Polynomial.IsRoot.def, r, q]
      rw [hslice]
      exact Finset.measure_zero r.roots.toFinset (μ 0)
    rw [MeasureTheory.lintegral_congr_ae hae, MeasureTheory.lintegral_zero]

/-- The zero locus of any nonzero complex multivariate polynomial in finitely many variables has
measure zero under any product of `σ`-finite atomless measures on `ℂ`. -/
theorem measure_setOf_mvPolynomial_eval_eq_zero_of_noAtoms_pi
    {ι : Type*} [Fintype ι] {μ : ι → MeasureTheory.Measure ℂ}
    [∀ i, MeasureTheory.SigmaFinite (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)]
    {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    MeasureTheory.Measure.pi μ {x : ι → ℂ | MvPolynomial.eval x p = 0} = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let p' : MvPolynomial (Fin (Fintype.card ι)) ℂ := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := fun h0 ↦
    hp ((MvPolynomial.renameEquiv ℂ e).injective (by simpa [p'] using h0))
  let μ' : Fin (Fintype.card ι) → MeasureTheory.Measure ℂ := fun i ↦ μ (e.symm i)
  have hmp : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e.symm)
      (MeasureTheory.Measure.pi μ') (MeasureTheory.Measure.pi μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (α := fun _ ↦ ℂ) μ e.symm
  have hmeas : MeasurableSet {x : ι → ℂ | MvPolynomial.eval x p = 0} :=
    (isClosed_singleton.preimage (MvPolynomial.continuous_eval p)).measurableSet
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet]
  have hpre : (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e.symm) ⁻¹'
      {x : ι → ℂ | MvPolynomial.eval x p = 0} =
      {y : Fin (Fintype.card ι) → ℂ | MvPolynomial.eval y p' = 0} := by
    ext y
    have hfun : (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e.symm) y = y ∘ e := by
      funext i
      rw [MeasurableEquiv.coe_piCongrLeft, ← e.symm_apply_apply i, Equiv.piCongrLeft_apply]
      simp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, p', MvPolynomial.eval_rename, hfun]
  rw [hpre]
  exact measure_setOf_mvPolynomial_eval_eq_zero_fin (Fintype.card ι) μ' hp'

/-- Any nonzero polynomial in the MIMO channel entries is almost surely nonzero under
`iidComplexGaussianChannelMeasure K G L`. -/
theorem ae_mvPolynomial_eval_ne_zero_iidComplexGaussian {K G L : ℕ}
    {p : MvPolynomial (Fin K × Fin G × Fin L) ℂ} (hp : p ≠ 0) :
    ∀ᵐ H ∂iidComplexGaussianChannelMeasure K G L,
      MvPolynomial.eval (mimoChannelEntryEquiv K G L H) p ≠ 0 := by
  have _ : MeasureTheory.NullSingletonClass ProbabilityTheory.stdComplexGaussianMeasure :=
    noAtoms_stdComplexGaussianMeasure
  have hmeas : MeasurableSet
      {H : Fin K → Matrix (Fin G) (Fin L) ℂ |
        MvPolynomial.eval (mimoChannelEntryEquiv K G L H) p ≠ 0} :=
    (mimoChannelEntryMeasurableEquiv K G L).measurable
      (isOpen_setOf_mvPolynomial_eval_ne_zero p).measurableSet
  rw [iidComplexGaussianChannelMeasure_def, MeasureTheory.ae_map_iff
    (mimoChannelEntryMeasurableEquiv K G L).symm.measurable.aemeasurable hmeas]
  have hcomp (x : Fin K × Fin G × Fin L → ℂ) :
      mimoChannelEntryEquiv K G L ((mimoChannelEntryMeasurableEquiv K G L).symm x) = x := by
    funext q; simp
  simp_rw [hcomp]
  rw [MeasureTheory.ae_iff]
  simpa using measure_setOf_mvPolynomial_eval_eq_zero_of_noAtoms_pi
    (μ := fun _ : Fin K × Fin G × Fin L ↦ ProbabilityTheory.stdComplexGaussianMeasure) hp

/-- Any nonzero polynomial in the MIMO channel entries is almost surely nonzero under Lebesgue
volume on `Fin K → Matrix (Fin G) (Fin L) ℂ`. -/
theorem ae_mvPolynomial_eval_ne_zero_volume {K G L : ℕ}
    {p : MvPolynomial (Fin K × Fin G × Fin L) ℂ} (hp : p ≠ 0) :
    ∀ᵐ H ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin K → Matrix (Fin G) (Fin L) ℂ)),
      MvPolynomial.eval (mimoChannelEntryEquiv K G L H) p ≠ 0 := by
  have _ : MeasureTheory.NullSingletonClass (MeasureTheory.volume : MeasureTheory.Measure ℂ) :=
    nullSingletonClass_volume_complex
  have hmeas : MeasurableSet
      {H : Fin K → Matrix (Fin G) (Fin L) ℂ |
        MvPolynomial.eval (mimoChannelEntryEquiv K G L H) p ≠ 0} :=
    (mimoChannelEntryMeasurableEquiv K G L).measurable
      (isOpen_setOf_mvPolynomial_eval_ne_zero p).measurableSet
  have hmp := (volume_preserving_mimoChannelEntryMeasurableEquiv K G L).symm
    (mimoChannelEntryMeasurableEquiv K G L)
  rw [← hmp.map_eq, MeasureTheory.ae_map_iff
    (mimoChannelEntryMeasurableEquiv K G L).symm.measurable.aemeasurable hmeas]
  have hcomp (x : Fin K × Fin G × Fin L → ℂ) :
      mimoChannelEntryEquiv K G L ((mimoChannelEntryMeasurableEquiv K G L).symm x) = x := by
    funext q; simp
  simp_rw [hcomp]
  rw [MeasureTheory.volume_pi, MeasureTheory.ae_iff]
  simpa using measure_setOf_mvPolynomial_eval_eq_zero_of_noAtoms_pi
    (μ := fun _ : Fin K × Fin G × Fin L ↦ (MeasureTheory.volume : MeasureTheory.Measure ℂ)) hp

end PolynomialZariski

/-! ### 3. Standard First-`β`-Row Receive Projection -/

section StdRxCombiner

/-- Standard receive combining matrix `U_rx ∈ ℂ^{G × β}` projecting a `G`-antenna received vector
onto its first `β ≤ G` receive antennas. -/
def stdRxCombiner (G β : ℕ) (hβ : β ≤ G) : Matrix (Fin G) (Fin β) ℂ :=
  Matrix.of fun i j ↦ if i = Fin.castLE hβ j then 1 else 0

/-- Definitional unfolding of `stdRxCombiner`. -/
lemma stdRxCombiner_def (G β : ℕ) (hβ : β ≤ G) :
    stdRxCombiner G β hβ = Matrix.of fun i j ↦ if i = Fin.castLE hβ j then 1 else 0 := by rfl

@[simp]
lemma stdRxCombiner_apply (G β : ℕ) (hβ : β ≤ G) (i : Fin G) (j : Fin β) :
    stdRxCombiner G β hβ i j = if i.1 = j.1 then 1 else 0 := by
  simp [stdRxCombiner_def, Fin.ext_iff]

@[simp]
lemma stdRxCombiner_conjTranspose_mul_apply {G L β : ℕ} (hβ : β ≤ G)
    (H : Matrix (Fin G) (Fin L) ℂ) (r : Fin β) (l : Fin L) :
    ((stdRxCombiner G β hβ)ᴴ * H) r l = H ⟨r.1, lt_of_lt_of_le r.2 hβ⟩ l := by
  rw [Matrix.mul_apply]
  have hsum :
      (∑ g : Fin G, (stdRxCombiner G β hβ)ᴴ r g * H g l) =
        ∑ g : Fin G, if g = Fin.castLE hβ r then H g l else 0 :=
    Finset.sum_congr rfl fun g _ ↦ by
      rw [Matrix.conjTranspose_apply, stdRxCombiner_def, Matrix.of_apply]
      split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp [Fin.castLE]

@[simp]
lemma stdRxCombiner_conjTranspose_mulVec_apply {G L β : ℕ} (hβ : β ≤ G)
    (H : Matrix (Fin G) (Fin L) ℂ) (w : Fin L → ℂ) (r : Fin β) :
    ((stdRxCombiner G β hβ)ᴴ *ᵥ (H *ᵥ w)) r = (H *ᵥ w) ⟨r.1, lt_of_lt_of_le r.2 hβ⟩ := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [stdRxCombiner_conjTranspose_mul_apply]

end StdRxCombiner

/-! ### 4. Cramer/Adjugate Polynomial Kernel Parameterization -/

section AdjugateKernel

private def tailCol {m L : ℕ} (hm : m ≤ L) : Fin (L - m) ↪ Fin L where
  toFun r := ⟨m + r.1, by omega⟩
  inj' r₁ r₂ h := Fin.ext (by have hval : m + r₁.1 = m + r₂.1 := congrArg Fin.val h; omega)

private lemma tailCol_val {m L : ℕ} (hm : m ≤ L) (s : Fin (L - m)) :
    (tailCol hm s).1 = m + s.1 := rfl

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m L : ℕ} (hm : m ≤ L)
    (f : Fin L → M) :
    (∑ l : Fin L, f l) =
      (∑ j : Fin m, f (Fin.castLE hm j)) + ∑ s : Fin (L - m), f (tailCol hm s) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hm)) f, Fin.sum_univ_add]
  congr 1

private def adjKernelVec {R : Type*} [CommRing R] {m L : ℕ} (hm : m ≤ L)
    (A : Matrix (Fin m) (Fin L) R) (r : Fin (L - m)) : Fin L → R :=
  let A1 : Matrix (Fin m) (Fin m) R := A.submatrix id (Fin.castLE hm)
  let A2 : Matrix (Fin m) (Fin (L - m)) R := A.submatrix id (tailCol hm)
  fun l ↦
    if h : l.1 < m then -(A1.adjugate * A2) ⟨l.1, h⟩ r
    else if l.1 - m = r.1 then A1.det
    else 0

private lemma map_adjKernelVec {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m L : ℕ} (hm : m ≤ L) (A : Matrix (Fin m) (Fin L) R) (r : Fin (L - m)) (l : Fin L) :
    f (adjKernelVec hm A r l) = adjKernelVec hm (A.map f) r l := by
  dsimp only [adjKernelVec]
  split_ifs with h1 h2
  · rw [map_neg]
    congr 1
    have hM : ((A.submatrix id (Fin.castLE hm)).adjugate *
        A.submatrix id (tailCol hm)).map f =
        ((A.map f).submatrix id (Fin.castLE hm)).adjugate *
        (A.map f).submatrix id (tailCol hm) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hadj : f ((A.submatrix id (Fin.castLE hm)).adjugate i k) =
          ((A.map f).submatrix id (Fin.castLE hm)).adjugate i k :=
        congrFun (congrFun (f.map_adjugate (A.submatrix id (Fin.castLE hm))) i) k
      rw [hadj]
      rfl
    exact congrFun (congrFun hM ⟨l.1, h1⟩) r
  · rw [RingHom.map_det, RingHom.mapMatrix_apply]; rfl
  · exact map_zero f

private lemma mulVec_adjKernelVec_eq_zero {R : Type*} [CommRing R] {m L : ℕ} (hm : m ≤ L)
    (A : Matrix (Fin m) (Fin L) R) (r : Fin (L - m)) :
    A *ᵥ adjKernelVec hm A r = 0 := by
  let A1 : Matrix (Fin m) (Fin m) R := A.submatrix id (Fin.castLE hm)
  let A2 : Matrix (Fin m) (Fin (L - m)) R := A.submatrix id (tailCol hm)
  funext i
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, sum_fin_split hm]
  have h1 : (∑ j : Fin m, A i (Fin.castLE hm j) * adjKernelVec hm A r (Fin.castLE hm j)) =
      -(A1.det * A2 i r) := by
    have hrew :
        (∑ j : Fin m, A i (Fin.castLE hm j) * adjKernelVec hm A r (Fin.castLE hm j)) =
          -(∑ j : Fin m, A1 i j * (A1.adjugate * A2) j r) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [adjKernelVec, j.2, A1, A2, mul_neg]
    rw [hrew, ← Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  have h2 : (∑ s : Fin (L - m), A i (tailCol hm s) * adjKernelVec hm A r (tailCol hm s)) =
      A1.det * A2 i r := by
    have hrew :
        (∑ s : Fin (L - m), A i (tailCol hm s) * adjKernelVec hm A r (tailCol hm s)) =
          ∑ s : Fin (L - m), if s = r then A2 i s * A1.det else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hnot : ¬ (tailCol hm s).1 < m := by rw [tailCol_val]; omega
      have hsub : (tailCol hm s).1 - m = s.1 := by rw [tailCol_val]; omega
      simp only [adjKernelVec, hnot, ↓reduceDIte, hsub, A1, A2]
      by_cases hsr : s = r
      · subst hsr; simp [Matrix.submatrix_apply]
      · simp [show s.1 ≠ r.1 from fun h ↦ hsr (Fin.ext h), hsr]
    rw [hrew, Finset.sum_ite_eq']
    simp [mul_comm]
  rw [h1, h2, neg_add_cancel]

private lemma eq_sum_smul_adjKernelVec_of_mulVec_eq_zero {𝕜 : Type*} [Field 𝕜] {m L : ℕ}
    (hm : m ≤ L) (A : Matrix (Fin m) (Fin L) 𝕜)
    (hdet : (A.submatrix id (Fin.castLE hm)).det ≠ 0) {v : Fin L → 𝕜} (hv : A *ᵥ v = 0) :
    v = ∑ r : Fin (L - m),
      (v (tailCol hm r) / (A.submatrix id (Fin.castLE hm)).det) • adjKernelVec hm A r := by
  let A1 : Matrix (Fin m) (Fin m) 𝕜 := A.submatrix id (Fin.castLE hm)
  let u : Fin L → 𝕜 :=
    v - ∑ r : Fin (L - m), (v (tailCol hm r) / A1.det) • adjKernelVec hm A r
  suffices hu : u = 0 from sub_eq_zero.mp hu
  have hu_tail (s : Fin (L - m)) : u (tailCol hm s) = 0 := by
    have hnot : ¬ (tailCol hm s).1 < m := by rw [tailCol_val]; omega
    have hsub : (tailCol hm s).1 - m = s.1 := by rw [tailCol_val]; omega
    have hsum :
        (∑ r : Fin (L - m), (v (tailCol hm r) / A1.det) * adjKernelVec hm A r (tailCol hm s)) =
          v (tailCol hm s) := by
      have hrew :
          (∑ r : Fin (L - m), (v (tailCol hm r) / A1.det) * adjKernelVec hm A r (tailCol hm s)) =
            ∑ r : Fin (L - m), if r = s then v (tailCol hm r) else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [adjKernelVec, hnot, ↓reduceDIte, hsub, A1]
        by_cases hrs : r = s
        · subst hrs; simp [div_mul_cancel₀ _ hdet]
        · simp [show s.1 ≠ r.1 from fun h ↦ hrs (Fin.ext h.symm), hrs]
      rw [hrew, Finset.sum_ite_eq']
      simp
    simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum, sub_self]
  have hAu : A *ᵥ u = 0 := by
    simp only [u, Matrix.mulVec_sub, hv, zero_sub, neg_eq_zero, Matrix.mulVec_sum,
      Matrix.mulVec_smul, mulVec_adjKernelVec_eq_zero, smul_zero, Finset.sum_const_zero]
  have hA1u : A1 *ᵥ (fun j : Fin m ↦ u (Fin.castLE hm j)) = 0 := by
    funext i
    have hi := congrFun hAu i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, sum_fin_split hm] at hi
    have hzero : (∑ s : Fin (L - m), A i (tailCol hm s) * u (tailCol hm s)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hu_tail s, mul_zero]
    rw [hzero, add_zero] at hi
    simpa [A1, Matrix.mulVec, dotProduct] using hi
  have hu_head (j : Fin m) : u (Fin.castLE hm j) = 0 := by
    have hmul : (A1.adjugate * A1) *ᵥ (fun j' : Fin m ↦ u (Fin.castLE hm j')) = 0 := by
      rw [← Matrix.mulVec_mulVec, hA1u, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have hj := congrFun hmul j
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hdet
  funext l
  by_cases hlt : l.1 < m
  · simpa [Fin.castLE] using hu_head ⟨l.1, hlt⟩
  · have htail : tailCol hm ⟨l.1 - m, by omega⟩ = l := Fin.ext (by simp [tailCol_val]; omega)
    rw [← htail]
    exact hu_tail ⟨l.1 - m, by omega⟩

end AdjugateKernel

/-! ### 5. Hall Matching and Generic-Channel ZF Linear-Decodability Theorem -/

section GenericChannelZfEngine

private lemma beta_le_L_of_cap {K L t Ω β : ℕ} {α : Type*}
    (target : Finset (Fin K)) (htarget : target.card = Ω)
    (hΩ : t + 1 ≤ Ω) (hm : (Ω - t - 1) * β ≤ L)
    (grp : α → Finset (Fin K)) (Ibk : Finset α)
    (hgrp : ∀ a ∈ Ibk, grp a ∈ target.powersetCard (t + 1))
    (hcard : Ibk.card = β)
    (hcap : ∀ T ∈ target.powersetCard (t + 1),
      (Ibk.filter fun a ↦ grp a = T).card ≤ L - (Ω - t - 1) * β) :
    β ≤ L := by
  by_cases hEq : Ω = t + 1
  · have hT : target ∈ target.powersetCard (t + 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl target, htarget.trans hEq⟩
    have hfilt : Ibk.filter (fun a ↦ grp a = target) = Ibk :=
      Finset.filter_true_of_mem fun a ha ↦
        have hmem := Finset.mem_powersetCard.mp (hgrp a ha)
        Finset.eq_of_subset_of_card_le hmem.1 (by omega)
    have hle := hcap target hT
    rw [hfilt, hcard, show Ω - t - 1 = 0 by omega, zero_mul, Nat.sub_zero] at hle
    exact hle
  · calc β = 1 * β := (one_mul β).symm
      _ ≤ (Ω - t - 1) * β := Nat.mul_le_mul_right β (by omega)
      _ ≤ L := hm

private lemma exists_hall_allowed_columns {K L t Ω β : ℕ} {α : Type*}
    (target : Finset (Fin K)) (htarget : target.card = Ω)
    (hΩ : t + 1 ≤ Ω) (hm : (Ω - t - 1) * β ≤ L) (hβL : β ≤ L)
    (grp : α → Finset (Fin K)) (Ibk : Finset α)
    (hgrp : ∀ a ∈ Ibk, grp a ∈ target.powersetCard (t + 1))
    (ek : Fin β ≃ {a // a ∈ Ibk})
    (T : Finset (Fin K)) (hT : T ∈ target.powersetCard (t + 1))
    (hcap : (Ibk.filter fun a ↦ grp a = T).card ≤ L - (Ω - t - 1) * β) :
    ∃ φ : {j // j ∈ target \ T} × Fin β ↪ Fin L,
      ∀ (j : {j // j ∈ target \ T}) (r : Fin β) (i : Fin β),
        (φ (j, r)).1 = i.1 → j.1 ∈ grp (ek i).1 := by
  classical
  let S : {j // j ∈ target \ T} → Finset (Fin L) := fun j ↦
    Finset.univ.filter fun l : Fin L ↦ ∀ i : Fin β, l.1 = i.1 → j.1 ∈ grp (ek i).1
  let f : {j // j ∈ target \ T} × Fin β → Finset (Fin L) := fun jr ↦ S jr.1
  have hHall : ∀ Z : Finset ({j // j ∈ target \ T} × Fin β), Z.card ≤ (Z.biUnion f).card := by
    intro Z
    let J : Finset {j // j ∈ target \ T} := Z.image Prod.fst
    have hZ_le : Z.card ≤ J.card * β := by
      have hsub : Z ⊆ J ×ˢ (Finset.univ : Finset (Fin β)) := fun z hz ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hz, Finset.mem_univ _⟩
      simpa using Finset.card_le_card hsub
    have hbiU : Z.biUnion f = J.biUnion S := by
      ext l
      simp only [Finset.mem_biUnion, J, Finset.mem_image, f]
      exact ⟨fun ⟨⟨j, r⟩, hz, hl⟩ ↦ ⟨j, ⟨⟨j, r⟩, hz, rfl⟩, hl⟩,
        fun ⟨j, ⟨⟨j', r⟩, hz, hjj⟩, hl⟩ ↦ ⟨⟨j', r⟩, hz, by simpa [← hjj] using hl⟩⟩
    rw [hbiU]
    have hT_sub := (Finset.mem_powersetCard.mp hT).1
    have hT_card := (Finset.mem_powersetCard.mp hT).2
    have hsdiff_card : (target \ T).card = Ω - t - 1 := by
      rw [Finset.card_sdiff_of_subset hT_sub, htarget, hT_card]; omega
    have hJ_le : J.card ≤ Ω - t - 1 := calc
      J.card ≤ Fintype.card {j // j ∈ target \ T} := Finset.card_le_univ J
      _ = Ω - t - 1 := by rw [Fintype.card_coe, hsdiff_card]
    by_cases hJ0 : J.card = 0
    · rw [hJ0, zero_mul] at hZ_le; exact le_trans hZ_le (Nat.zero_le _)
    · by_cases hJmax : J.card = Ω - t - 1
      · have hJ_univ : J = Finset.univ :=
          Finset.eq_univ_of_card J (by rw [Fintype.card_coe, hsdiff_card, hJmax])
        have hJ_ne : J.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hJ0)
        let C : Finset (Fin L) := Finset.univ \ J.biUnion S
        have hC_lt : ∀ l ∈ C, l.1 < β := fun l hl ↦ by
          by_contra hge
          obtain ⟨j0, hj0⟩ := hJ_ne
          exact (Finset.mem_sdiff.mp hl).2 <| Finset.mem_biUnion.mpr ⟨j0, hj0, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i hi; omega⟩
        have hC_eqT : ∀ l (hl : l ∈ C), grp (ek ⟨l.1, hC_lt l hl⟩).1 = T := fun l hl ↦ by
          by_contra hne
          have hga := Finset.mem_powersetCard.mp (hgrp _ (ek ⟨l.1, hC_lt l hl⟩).2)
          have hnot_sub : ¬ grp (ek ⟨l.1, hC_lt l hl⟩).1 ⊆ T := fun hsub ↦
            hne (Finset.eq_of_subset_of_card_le hsub (by rw [hga.2, hT_card]))
          obtain ⟨j0, hj0_in, hj0_not⟩ := Finset.not_subset.mp hnot_sub
          have hj0_sd : j0 ∈ target \ T := Finset.mem_sdiff.mpr ⟨hga.1 hj0_in, hj0_not⟩
          refine (Finset.mem_sdiff.mp hl).2 <| Finset.mem_biUnion.mpr
            ⟨⟨j0, hj0_sd⟩, by rw [hJ_univ]; exact Finset.mem_univ _, ?_⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simpa [show i = ⟨l.1, hC_lt l hl⟩ from Fin.ext hi.symm] using hj0_in
        have hC_card : C.card ≤ L - (Ω - t - 1) * β := by
          let g : Fin L → Option α := fun l ↦
            if h : l.1 < β then some (ek ⟨l.1, h⟩).1 else none
          have hmaps : ∀ l ∈ C, g l ∈ (Ibk.filter fun a ↦ grp a = T).image some := fun l hl ↦ by
            simp only [g, hC_lt l hl, ↓reduceDIte, Finset.mem_image, Option.some.injEq,
              exists_eq_right, Finset.mem_filter]
            exact ⟨(ek ⟨l.1, hC_lt l hl⟩).2, hC_eqT l hl⟩
          have hinj : Set.InjOn g C := fun l₁ hl₁ l₂ hl₂ hEq ↦ by
            simp only [g, hC_lt l₁ hl₁, hC_lt l₂ hl₂, ↓reduceDIte, Option.some.injEq] at hEq
            exact Fin.ext (by simpa using congrArg Fin.val (ek.injective (Subtype.ext hEq)))
          calc C.card ≤ ((Ibk.filter fun a ↦ grp a = T).image some).card :=
                Finset.card_le_card_of_injOn g hmaps hinj
            _ = (Ibk.filter fun a ↦ grp a = T).card :=
                Finset.card_image_of_injective _ (Option.some_injective α)
            _ ≤ L - (Ω - t - 1) * β := hcap
        have hU_card : (J.biUnion S).card + C.card = L := by
          simpa [C, add_comm] using Finset.card_sdiff_add_card_eq_card
            (Finset.subset_univ (J.biUnion S))
        calc Z.card ≤ J.card * β := hZ_le
          _ = (Ω - t - 1) * β := by rw [hJmax]
          _ ≤ (J.biUnion S).card := by omega
      · obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hJ0)
        let head : Finset (Fin L) := Finset.univ.filter fun l : Fin L ↦ l.1 < β
        let tail : Finset (Fin L) := Finset.univ \ head
        have htail_sub : tail ⊆ J.biUnion S := fun l hl ↦ by
          refine Finset.mem_biUnion.mpr ⟨j0, hj0, ?_⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hge : ¬ l.1 < β := by simpa [tail, head] using hl
          intro i hi; omega
        have hhead_card : head.card = β := by
          have heq : head = Finset.univ.map (Fin.castLEEmb hβL) := by
            ext l
            simp only [head, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castLEEmb_apply]
            exact ⟨fun hl ↦ ⟨⟨l.1, hl⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
          rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have htail_card : tail.card = L - β := by
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ head)
          simp only [Finset.card_univ, Fintype.card_fin, hhead_card] at hs
          change tail.card + β = L at hs; omega
        have hbound : J.card * β + β ≤ L := calc
          J.card * β + β = (J.card + 1) * β := (Nat.succ_mul J.card β).symm
          _ ≤ (Ω - t - 1) * β := Nat.mul_le_mul_right β (by omega)
          _ ≤ L := hm
        calc Z.card ≤ J.card * β := hZ_le
          _ ≤ L - β := by omega
          _ = tail.card := htail_card.symm
          _ ≤ (J.biUnion S).card := Finset.card_le_card htail_sub
  obtain ⟨φfun, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective f).mp hHall
  exact ⟨⟨φfun, hφ_inj⟩, fun j r i hi ↦ (Finset.mem_filter.mp (hφ_mem (j, r))).2 i hi⟩

private lemma eval_sumAlgEquiv_map_eval {S₁ S₂ : Type*}
    (c : S₁ → ℂ) (x : S₂ → ℂ) (F : MvPolynomial (S₁ ⊕ S₂) ℂ) :
    MvPolynomial.eval c
        (MvPolynomial.map (MvPolynomial.eval x) (MvPolynomial.sumAlgEquiv ℂ S₁ S₂ F)) =
      MvPolynomial.eval (Sum.elim c x) F := by
  let lhs : MvPolynomial (S₁ ⊕ S₂) ℂ →+* ℂ :=
    ((MvPolynomial.eval c).comp (MvPolynomial.map (MvPolynomial.eval x))).comp
      (MvPolynomial.sumAlgEquiv ℂ S₁ S₂).toRingHom
  change lhs F = MvPolynomial.eval (Sum.elim c x) F
  have hEq : lhs = MvPolynomial.eval (Sum.elim c x) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp [lhs]) (fun s ↦ ?_)
    cases s <;> simp [lhs]
  exact congrFun (congrArg DFunLike.coe hEq) F

private lemma exists_channel_with_full_rank_minors
    {K L G t Ω β : ℕ} {α : Type*}
    (target : Finset (Fin K)) (htarget : target.card = Ω)
    (hΩ : t + 1 ≤ Ω) (hβG : β ≤ G) (hm : (Ω - t - 1) * β ≤ L) (hβL : β ≤ L)
    (grp : α → Finset (Fin K)) (k : Fin K) (Ibk : Finset α)
    (hgrp : ∀ a ∈ Ibk, grp a ∈ target.powersetCard (t + 1))
    (hmem : ∀ a ∈ Ibk, k ∈ grp a)
    (ek : Fin β ≃ {a // a ∈ Ibk})
    (eT : ∀ T : {T // T ∈ target.powersetCard (t + 1)},
      Fin ((Ω - t - 1) * β) ≃ {j // j ∈ target \ T.1} × Fin β)
    (hcap : ∀ T ∈ target.powersetCard (t + 1),
      (Ibk.filter fun a ↦ grp a = T).card ≤ L - (Ω - t - 1) * β) :
    ∃ (H0 : Fin K → Matrix (Fin G) (Fin L) ℂ)
      (φ : ∀ T : {T // T ∈ target.powersetCard (t + 1)}, k ∈ T.1 →
        Fin ((Ω - t - 1) * β) ↪ Fin L),
      (∀ (T : {T // T ∈ target.powersetCard (t + 1)}) (hkT : k ∈ T.1),
        ((Matrix.of fun row l ↦
            H0 (eT T row).1.1 ⟨(eT T row).2.1, lt_of_lt_of_le (eT T row).2.2 hβG⟩ l).submatrix
          id (φ T hkT)).det ≠ 0) ∧
      (∀ i : Fin β,
        (Matrix.of fun row l ↦
          H0 (eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).1.1
            ⟨(eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).2.1,
              lt_of_lt_of_le (eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).2.2 hβG⟩ l) *ᵥ
          Pi.single (Fin.castLE hβL i) (1 : ℂ) = 0) ∧
      (∀ r i : Fin β,
        ((stdRxCombiner G β hβG)ᴴ *ᵥ (H0 k *ᵥ Pi.single (Fin.castLE hβL i) (1 : ℂ))) r =
          if r = i then 1 else 0) := by
  classical
  let m := (Ω - t - 1) * β
  let TSub := {T // T ∈ target.powersetCard (t + 1)}
  let TSet : Finset TSub := (target.powersetCard (t + 1)).attach.filter fun T : TSub ↦ k ∈ T.1
  choose φraw hφraw using fun T : TSub ↦
    exists_hall_allowed_columns target htarget hΩ hm hβL grp Ibk hgrp ek T.1 T.2 (hcap T.1 T.2)
  let φ : ∀ T : TSub, k ∈ T.1 → Fin m ↪ Fin L := fun T _ ↦ (eT T).toEmbedding.trans (φraw T)
  let isAllowed : Fin K × Fin G × Fin L → Prop := fun p ↦
    p.1 ≠ k ∧ p.2.1.1 < β ∧ ∀ i : Fin β, p.2.2.1 = i.1 → p.1 ∈ grp (ek i).1
  let mask : MvPolynomial (Fin K × Fin G × Fin L) ℂ →+*
      MvPolynomial (Fin K × Fin G × Fin L) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun p ↦ if isAllowed p then MvPolynomial.X p else 0
  let polyA (T : TSub) : Matrix (Fin m) (Fin L) (MvPolynomial (Fin K × Fin G × Fin L) ℂ) :=
    Matrix.of fun row l ↦
      MvPolynomial.X ((eT T row).1.1, ⟨(eT T row).2.1, lt_of_lt_of_le (eT T row).2.2 hβG⟩, l)
  let factor (T : TSub) (hkT : k ∈ T.1) : MvPolynomial (Fin K × Fin G × Fin L) ℂ :=
    mask ((polyA T).submatrix id (φ T hkT)).det
  have hfactor_ne (T : TSub) (hkT : k ∈ T.1) : factor T hkT ≠ 0 := by
    let y : Fin K × Fin G × Fin L → ℂ := fun p ↦
      if ∃ row : Fin m,
        p = ((eT T row).1.1, ⟨(eT T row).2.1, lt_of_lt_of_le (eT T row).2.2 hβG⟩, φ T hkT row)
      then 1 else 0
    have heval : MvPolynomial.eval y (factor T hkT) = 1 := by
      let ev : MvPolynomial (Fin K × Fin G × Fin L) ℂ →+* ℂ := (MvPolynomial.eval y).comp mask
      change ev (((polyA T).submatrix id (φ T hkT)).det) = 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have hmat : (((polyA T).submatrix id (φ T hkT)).map ev) = 1 := by
        ext row col
        simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, polyA, Matrix.of_apply,
          ev, RingHom.comp_apply, mask, MvPolynomial.eval₂Hom_X', Matrix.one_apply]
        by_cases hrc : row = col
        · subst hrc
          have hallow : isAllowed
              ((eT T row).1.1, ⟨(eT T row).2.1, lt_of_lt_of_le (eT T row).2.2 hβG⟩,
                φ T hkT row) :=
            ⟨fun hjk ↦ (Finset.mem_sdiff.mp (eT T row).1.2).2 (by
                dsimp only at hjk; exact hjk.symm ▸ hkT),
              (eT T row).2.2, fun i hi ↦ hφraw T (eT T row).1 (eT T row).2 i hi⟩
          simp [hallow, y]
        · split_ifs with hallow
          · simp only [MvPolynomial.eval_X, y]
            refine ite_eq_right ?_
            rintro ⟨row0, hEq⟩
            have hpair : eT T row = eT T row0 :=
              Prod.ext (Subtype.ext (congrArg Prod.fst hEq))
                (Fin.ext (congrArg (fun p ↦ p.2.1.1) hEq))
            exact hrc (((eT T).injective hpair).trans
              ((φ T hkT).injective (congrArg (fun p ↦ p.2.2) hEq)).symm)
          · simp
      rw [hmat, Matrix.det_one]
    exact fun h0 ↦ zero_ne_one (by rw [h0, map_zero] at heval; exact heval)
  let Q : MvPolynomial (Fin K × Fin G × Fin L) ℂ :=
    ∏ T ∈ TSet.attach, factor T.1 (Finset.mem_filter.mp T.2).2
  have hQ_ne : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun T _ ↦ hfactor_ne T.1 (Finset.mem_filter.mp T.2).2
  have hx0_ex : ∃ x0 : Fin K × Fin G × Fin L → ℂ, MvPolynomial.eval x0 Q ≠ 0 := by
    by_contra h; push Not at h
    exact hQ_ne (MvPolynomial.funext fun x ↦ by rw [h x, map_zero])
  obtain ⟨x0, hx0⟩ := hx0_ex
  let H0 : Fin K → Matrix (Fin G) (Fin L) ℂ := fun j ↦
    Matrix.of fun g l ↦
      if j = k then if g.1 = l.1 ∧ g.1 < β then 1 else 0
      else if isAllowed (j, g, l) then x0 (j, g, l) else 0
  refine ⟨H0, φ, ?_, ?_, ?_⟩
  · intro T hkT
    have hTmem : T ∈ TSet := Finset.mem_filter.mpr ⟨Finset.mem_attach _ T, hkT⟩
    have hfac_ne : MvPolynomial.eval x0 (factor T hkT) ≠ 0 := by
      have hprod : MvPolynomial.eval x0 Q =
          ∏ T' ∈ TSet.attach, MvPolynomial.eval x0 (factor T'.1 (Finset.mem_filter.mp T'.2).2) := by
        simp [Q]
      rw [hprod] at hx0
      exact (Finset.prod_ne_zero_iff.mp hx0) ⟨T, hTmem⟩ (Finset.mem_attach _ _)
    let ev : MvPolynomial (Fin K × Fin G × Fin L) ℂ →+* ℂ := (MvPolynomial.eval x0).comp mask
    have hdet_eq :
        ((Matrix.of fun row l ↦
            H0 (eT T row).1.1 ⟨(eT T row).2.1, lt_of_lt_of_le (eT T row).2.2 hβG⟩ l).submatrix
          id (φ T hkT)).det = ev (((polyA T).submatrix id (φ T hkT)).det) := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1; ext row col
      have hjk : (eT T row).1.1 ≠ k := fun h ↦
        (Finset.mem_sdiff.mp (eT T row).1.2).2 (h ▸ hkT)
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.map_apply, polyA, ev,
        RingHom.comp_apply, mask, MvPolynomial.eval₂Hom_X', H0, hjk, ↓reduceIte]
      split_ifs <;> simp
    rw [hdet_eq]
    exact hfac_ne
  · intro i
    funext row
    have hj_not : (eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).1.1 ∉ grp (ek i).1 :=
      (Finset.mem_sdiff.mp (eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).1.2).2
    have hjk : (eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).1.1 ≠ k :=
      fun h ↦ hj_not (h ▸ hmem _ (ek i).2)
    have hnot_allow : ¬ isAllowed
        ((eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).1.1,
          ⟨(eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).2.1,
            lt_of_lt_of_le (eT ⟨grp (ek i).1, hgrp _ (ek i).2⟩ row).2.2 hβG⟩,
          Fin.castLE hβL i) := fun hallow ↦ hj_not (hallow.2.2 i rfl)
    simp [Matrix.mulVec_single, H0, hjk, hnot_allow]
  · intro r i
    rw [stdRxCombiner_conjTranspose_mulVec_apply, Matrix.mulVec_single, Pi.smul_apply,
      op_smul_eq_mul, mul_one, Matrix.col_apply]
    simp only [H0, Matrix.of_apply, ↓reduceIte, Fin.val_castLE, r.2, and_true]
    by_cases hri : r = i
    · subst hri; simp
    · simp [show r.1 ≠ i.1 from fun h ↦ hri (Fin.ext h), hri]

private lemma exists_invertible_column_transform {ι : Type*} [Finite ι] {m L : ℕ}
    (hm : m ≤ L) (A : ι → Matrix (Fin m) (Fin L) ℂ) (φ : ι → Fin m ↪ Fin L)
    (hdet : ∀ idx : ι, ((A idx).submatrix id (φ idx)).det ≠ 0) :
    ∃ R0 : Matrix (Fin L) (Fin L) ℂ,
      R0.det ≠ 0 ∧ ∀ idx : ι, ((A idx * R0).submatrix id (Fin.castLE hm)).det ≠ 0 := by
  let _ := Fintype.ofFinite ι
  let Rmat : Matrix (Fin L) (Fin L) (MvPolynomial (Fin L × Fin L) ℂ) :=
    Matrix.of fun p q ↦ MvPolynomial.X (p, q)
  have hRdet_ne : Rmat.det ≠ 0 := by
    let xid : Fin L × Fin L → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
    have hev : MvPolynomial.eval xid Rmat.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply,
        show Rmat.map (MvPolynomial.eval xid) = 1 by ext p q; simp [Rmat, xid, Matrix.one_apply],
        Matrix.det_one]
    exact fun h0 ↦ zero_ne_one (by rw [h0, map_zero] at hev; exact hev)
  let polyIdx (idx : ι) : MvPolynomial (Fin L × Fin L) ℂ :=
    ((((A idx).map MvPolynomial.C) * Rmat).submatrix id (Fin.castLE hm)).det
  have hpoly_ne (idx : ι) : polyIdx idx ≠ 0 := by
    let xP : Fin L × Fin L → ℂ := fun p ↦
      if h : p.2.1 < m then if p.1 = φ idx ⟨p.2.1, h⟩ then 1 else 0 else 0
    have hev : MvPolynomial.eval xP (polyIdx idx) = ((A idx).submatrix id (φ idx)).det := by
      dsimp only [polyIdx]
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1; ext row col
      simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, map_sum,
        map_mul, MvPolynomial.eval_C, Rmat, Matrix.of_apply, MvPolynomial.eval_X, xP,
        Fin.val_castLE, col.2, ↓reduceDIte]
      have hrew :
          (∑ l : Fin L, A idx row l * (if l = φ idx col then (1 : ℂ) else 0)) =
            ∑ l : Fin L, if l = φ idx col then A idx row l else 0 :=
        Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
      rw [hrew, Finset.sum_ite_eq']; simp
    exact fun h0 ↦ hdet idx (by rw [h0, map_zero] at hev; exact hev.symm)
  let Rpoly : MvPolynomial (Fin L × Fin L) ℂ := Rmat.det * ∏ idx : ι, polyIdx idx
  have hRpoly_ne : Rpoly ≠ 0 :=
    mul_ne_zero hRdet_ne (Finset.prod_ne_zero_iff.mpr fun idx _ ↦ hpoly_ne idx)
  have hx_ex : ∃ x : Fin L × Fin L → ℂ, MvPolynomial.eval x Rpoly ≠ 0 := by
    by_contra h; push Not at h
    exact hRpoly_ne (MvPolynomial.funext fun x ↦ by rw [h x, map_zero])
  obtain ⟨x, hx⟩ := hx_ex
  let R0 : Matrix (Fin L) (Fin L) ℂ := Matrix.of fun p q ↦ x (p, q)
  rw [map_mul, map_prod] at hx
  refine ⟨R0, ?_, fun idx ↦ ?_⟩
  · rw [show R0.det = MvPolynomial.eval x Rmat.det by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1; ext p q; simp [Rmat, R0]]
    exact left_ne_zero_of_mul hx
  · rw [show ((A idx * R0).submatrix id (Fin.castLE hm)).det = MvPolynomial.eval x (polyIdx idx) by
      dsimp only [polyIdx]
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1; ext row col; simp [R0, Rmat, Matrix.mul_apply, map_sum, map_mul]]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) idx (Finset.mem_univ idx)

private def zfEvalInterf {K L G t Ω β : ℕ} {target : Finset (Fin K)} (hβG : β ≤ G)
    (eT : ∀ T : {T // T ∈ target.powersetCard (t + 1)},
      Fin ((Ω - t - 1) * β) ≃ {j // j ∈ target \ T.1} × Fin β)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (T : {T // T ∈ target.powersetCard (t + 1)}) : Matrix (Fin ((Ω - t - 1) * β)) (Fin L) ℂ :=
  Matrix.of fun row l ↦
    H (eT T row).1.1 ⟨(eT T row).2.1, lt_of_lt_of_le (eT T row).2.2 hβG⟩ l

private def zfPolyInterf {K L G t Ω β : ℕ} {target : Finset (Fin K)} (hβG : β ≤ G)
    (eT : ∀ T : {T // T ∈ target.powersetCard (t + 1)},
      Fin ((Ω - t - 1) * β) ≃ {j // j ∈ target \ T.1} × Fin β)
    (T : {T // T ∈ target.powersetCard (t + 1)}) :
    Matrix (Fin ((Ω - t - 1) * β)) (Fin L) (MvPolynomial (Fin K × Fin G × Fin L) ℂ) :=
  Matrix.of fun row l ↦
    MvPolynomial.X ((eT T row).1.1, ⟨(eT T row).2.1, lt_of_lt_of_le (eT T row).2.2 hβG⟩, l)

private lemma zfRxDet_ne_zero
    {K L G t Ω β B : ℕ} {α : Type*}
    (target : Finset (Fin K)) (htarget : target.card = Ω)
    (hΩ : t + 1 ≤ Ω) (hβG : β ≤ G) (hm : (Ω - t - 1) * β ≤ L)
    (S : Fin B → Finset α) (grp : α → Finset (Fin K))
    (I : Fin B → Fin K → Finset α)
    (hgrp : ∀ b, ∀ a ∈ S b, grp a ∈ target.powersetCard (t + 1))
    (hI_sub : ∀ b, ∀ k ∈ target, I b k ⊆ S b)
    (hI_mem : ∀ b, ∀ k ∈ target, ∀ a ∈ I b k, k ∈ grp a)
    (hI_card : ∀ b, ∀ k ∈ target, (I b k).card = β)
    (hI_cap : ∀ b, ∀ k ∈ target, ∀ T ∈ target.powersetCard (t + 1),
      ((I b k).filter fun a ↦ grp a = T).card ≤ L - (Ω - t - 1) * β)
    (eT : ∀ T : {T // T ∈ target.powersetCard (t + 1)},
      Fin ((Ω - t - 1) * β) ≃ {j // j ∈ target \ T.1} × Fin β)
    (ek : ∀ (b : Fin B) (k : {k // k ∈ target}), Fin β ≃ {a // a ∈ I b k.1})
    (b : Fin B) (k : {k // k ∈ target}) :
    let CoeffIdx := Σ b' : Fin B, {a // a ∈ S b'} × Fin (L - (Ω - t - 1) * β)
    let Wpoly (b' : Fin B) (a : {a // a ∈ S b'}) (l : Fin L) :
        MvPolynomial (CoeffIdx ⊕ (Fin K × Fin G × Fin L)) ℂ :=
      ∑ r : Fin (L - (Ω - t - 1) * β),
        MvPolynomial.X (Sum.inl ⟨b', a, r⟩) *
          MvPolynomial.rename Sum.inr
            (adjKernelVec hm (zfPolyInterf hβG eT ⟨grp a.1, hgrp b' a.1 a.2⟩) r l)
    let Mpoly : Matrix (Fin β) (Fin β) (MvPolynomial (CoeffIdx ⊕ (Fin K × Fin G × Fin L)) ℂ) :=
      Matrix.of fun row col ↦
        ∑ l : Fin L,
          MvPolynomial.X (Sum.inr (k.1, ⟨row.1, lt_of_lt_of_le row.2 hβG⟩, l)) *
            Wpoly b ⟨(ek b k col).1, hI_sub b k.1 k.2 (ek b k col).2⟩ l
    Mpoly.det ≠ 0 := by
  classical
  dsimp only
  let d := L - (Ω - t - 1) * β
  let TSub := {T // T ∈ target.powersetCard (t + 1)}
  let CoeffIdx := Σ b' : Fin B, {a // a ∈ S b'} × Fin d
  have hgrpI : ∀ a ∈ I b k.1, grp a ∈ target.powersetCard (t + 1) :=
    fun a ha ↦ hgrp b a (hI_sub b k.1 k.2 ha)
  have hβL : β ≤ L :=
    beta_le_L_of_cap target htarget hΩ hm grp (I b k.1) hgrpI (hI_card b k.1 k.2) (hI_cap b k.1 k.2)
  obtain ⟨H0, φ, hdet0, hker0, hrx0⟩ :=
    exists_channel_with_full_rank_minors target htarget hΩ hβG hm hβL grp k.1 (I b k.1)
      hgrpI (hI_mem b k.1 k.2) (ek b k) eT (hI_cap b k.1 k.2)
  obtain ⟨R0, hR0_det, hR0_sub⟩ :=
    exists_invertible_column_transform (ι := {T : TSub // k.1 ∈ T.1}) hm
      (fun T ↦ zfEvalInterf hβG eT H0 T.1) (fun T ↦ φ T.1 T.2) (fun T ↦ hdet0 T.1 T.2)
  let H' : Fin K → Matrix (Fin G) (Fin L) ℂ := fun j ↦ H0 j * R0
  have hInterf_H' (T : TSub) : zfEvalInterf hβG eT H' T = zfEvalInterf hβG eT H0 T * R0 := by
    ext row l; simp [zfEvalInterf, H', Matrix.mul_apply]
  have hR0_mul_inv : R0 * R0⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R0 (isUnit_iff_ne_zero.mpr hR0_det)
  let vVec (i : Fin β) : Fin L → ℂ := R0⁻¹ *ᵥ Pi.single (Fin.castLE hβL i) (1 : ℂ)
  have hv_span (i : Fin β) :
      let T : TSub := ⟨grp (ek b k i).1, hgrpI _ (ek b k i).2⟩
      let A1det : ℂ := ((zfEvalInterf hβG eT H' T).submatrix id (Fin.castLE hm)).det
      vVec i = ∑ r : Fin d,
        (vVec i (tailCol hm r) / A1det) • adjKernelVec hm (zfEvalInterf hβG eT H' T) r := by
    let T : TSub := ⟨grp (ek b k i).1, hgrpI _ (ek b k i).2⟩
    have hdet' : ((zfEvalInterf hβG eT H' T).submatrix id (Fin.castLE hm)).det ≠ 0 := by
      rw [hInterf_H' T]; exact hR0_sub ⟨T, hI_mem b k.1 k.2 _ (ek b k i).2⟩
    have hker' : zfEvalInterf hβG eT H' T *ᵥ vVec i = 0 := by
      rw [hInterf_H' T, show (zfEvalInterf hβG eT H0 T * R0) *ᵥ vVec i =
          zfEvalInterf hβG eT H0 T *ᵥ Pi.single (Fin.castLE hβL i) (1 : ℂ) by
        dsimp only [vVec]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR0_mul_inv, Matrix.mul_one]]
      exact hker0 i
    exact eq_sum_smul_adjKernelVec_of_mulVec_eq_zero hm (zfEvalInterf hβG eT H' T) hdet' hker'
  let cVal : CoeffIdx → ℂ := fun idx ↦
    if hb : idx.1 = b then
      if ha : idx.2.1.1 ∈ I b k.1 then
        let i : Fin β := (ek b k).symm ⟨idx.2.1.1, ha⟩
        let T : TSub := ⟨grp (ek b k i).1, hgrpI _ (ek b k i).2⟩
        vVec i (tailCol hm idx.2.2) /
          ((zfEvalInterf hβG eT H' T).submatrix id (Fin.castLE hm)).det
      else 0
    else 0
  let ev := MvPolynomial.eval (Sum.elim cVal (mimoChannelEntryEquiv K G L H'))
  have heval_D :
      ev (Matrix.of fun row col : Fin β ↦
        ∑ l : Fin L,
          MvPolynomial.X (Sum.inr (k.1, ⟨row.1, lt_of_lt_of_le row.2 hβG⟩, l)) *
            ∑ r : Fin d,
              MvPolynomial.X (Sum.inl ⟨b, ⟨(ek b k col).1, hI_sub b k.1 k.2 (ek b k col).2⟩, r⟩) *
                MvPolynomial.rename Sum.inr
                  (adjKernelVec hm (zfPolyInterf hβG eT
                    ⟨grp (ek b k col).1, hgrpI _ (ek b k col).2⟩) r l)).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have hmat :
        (Matrix.of fun row col : Fin β ↦
          ∑ l : Fin L,
            MvPolynomial.X (Sum.inr (k.1, ⟨row.1, lt_of_lt_of_le row.2 hβG⟩, l)) *
              ∑ r : Fin d,
                MvPolynomial.X
                  (Sum.inl ⟨b, ⟨(ek b k col).1, hI_sub b k.1 k.2 (ek b k col).2⟩, r⟩) *
                  MvPolynomial.rename Sum.inr
                    (adjKernelVec hm (zfPolyInterf hβG eT
                      ⟨grp (ek b k col).1, hgrpI _ (ek b k col).2⟩) r l)).map ev = 1 := by
      ext row col
      let T : TSub := ⟨grp (ek b k col).1, hgrpI _ (ek b k col).2⟩
      have hW (l : Fin L) :
          ev (∑ r : Fin d,
            MvPolynomial.X (Sum.inl ⟨b, ⟨(ek b k col).1, hI_sub b k.1 k.2 (ek b k col).2⟩, r⟩) *
              MvPolynomial.rename Sum.inr
                (adjKernelVec hm (zfPolyInterf hβG eT T) r l)) = vVec col l := by
        have hspan := congrFun (hv_span col) l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hspan
        rw [hspan]
        simp only [map_sum, map_mul, ev, MvPolynomial.eval_X, Sum.elim_inl]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hsymm : (ek b k).symm ⟨(ek b k col).1, (ek b k col).2⟩ = col := by simp
        have hc_eq : cVal ⟨b, ⟨(ek b k col).1, hI_sub b k.1 k.2 (ek b k col).2⟩, r⟩ =
            vVec col (tailCol hm r) /
              ((zfEvalInterf hβG eT H' T).submatrix id (Fin.castLE hm)).det := by
          simp [cVal, (ek b k col).2, hsymm, T]
        have hmapN :
            MvPolynomial.eval (Sum.elim cVal (mimoChannelEntryEquiv K G L H'))
                (MvPolynomial.rename Sum.inr (adjKernelVec hm (zfPolyInterf hβG eT T) r l)) =
              adjKernelVec hm (zfEvalInterf hβG eT H' T) r l := by
          rw [MvPolynomial.eval_rename]
          have hcomp : Sum.elim cVal (mimoChannelEntryEquiv K G L H') ∘ Sum.inr =
              mimoChannelEntryEquiv K G L H' := funext fun _ ↦ rfl
          rw [hcomp, map_adjKernelVec]
          congr 1; ext row' l'; simp [zfPolyInterf, zfEvalInterf]
        rw [hc_eq, hmapN]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
      have hsum_eq :
          ev (∑ l : Fin L,
              MvPolynomial.X (Sum.inr (k.1, ⟨row.1, lt_of_lt_of_le row.2 hβG⟩, l)) *
                ∑ r : Fin d,
                  MvPolynomial.X
                    (Sum.inl ⟨b, ⟨(ek b k col).1, hI_sub b k.1 k.2 (ek b k col).2⟩, r⟩) *
                    MvPolynomial.rename Sum.inr
                      (adjKernelVec hm (zfPolyInterf hβG eT T) r l)) =
            (H' k.1 *ᵥ vVec col) ⟨row.1, lt_of_lt_of_le row.2 hβG⟩ := by
        rw [map_sum, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, hW l]; simp [ev]
      have hH'v : H' k.1 *ᵥ vVec col = H0 k.1 *ᵥ Pi.single (Fin.castLE hβL col) (1 : ℂ) := by
        dsimp only [H', vVec]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR0_mul_inv, Matrix.mul_one]
      rw [hsum_eq, hH'v, ← stdRxCombiner_conjTranspose_mulVec_apply hβG]
      exact hrx0 row col
    rw [hmat, Matrix.det_one]
  exact fun h0 ↦ zero_ne_one (by rw [h0, map_zero] at heval_D; exact heval_D)

/-- Generic-channel zero-forcing linear-decodability theorem for cache-aided MIMO delivery blocks:
given `B` blocks of scheduled streams whose recipient groups are `(t + 1)`-subsets of a target user
set of size `Ω ≥ t + 1`, with each target user receiving `β ≤ G` streams and at most
`L - (Ω - t - 1) * β` streams sharing any recipient group, there exists an open, dense,
almost-sure (under both `iidComplexGaussianChannelMeasure K G L` and Lebesgue `volume`) set `𝒰` of
MIMO channel tuples on which every block admits zero-forcing transmit beamformers whose effective
received vectors under `stdRxCombiner G β hβG` are linearly independent at every target user. -/
theorem exists_generic_channel_set_zf_blocks_decodable
    {K L G t Ω β B : ℕ} {α : Type*}
    (target : Finset (Fin K)) (htarget : target.card = Ω)
    (hΩ : t + 1 ≤ Ω) (hβG : β ≤ G) (hm : (Ω - t - 1) * β ≤ L)
    (S : Fin B → Finset α) (grp : α → Finset (Fin K))
    (I : Fin B → Fin K → Finset α)
    (hgrp : ∀ b, ∀ a ∈ S b, grp a ∈ target.powersetCard (t + 1))
    (hI_sub : ∀ b, ∀ k ∈ target, I b k ⊆ S b)
    (hI_mem : ∀ b, ∀ k ∈ target, ∀ a ∈ I b k, k ∈ grp a)
    (hI_card : ∀ b, ∀ k ∈ target, (I b k).card = β)
    (hI_cap : ∀ b, ∀ k ∈ target, ∀ T ∈ target.powersetCard (t + 1),
      ((I b k).filter fun a ↦ grp a = T).card ≤ L - (Ω - t - 1) * β) :
    ∃ 𝒰 : Set (Fin K → Matrix (Fin G) (Fin L) ℂ),
      IsOpen 𝒰 ∧ Dense 𝒰 ∧
      (∀ᵐ H ∂iidComplexGaussianChannelMeasure K G L, H ∈ 𝒰) ∧
      (∀ᵐ H ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin K → Matrix (Fin G) (Fin L) ℂ)),
        H ∈ 𝒰) ∧
      ∀ H ∈ 𝒰,
        ∃ w : Fin B → α → Fin L → ℂ,
          let U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ := fun _ ↦ stdRxCombiner G β hβG
          (∀ b : Fin B, ∀ a ∈ S b, ∀ k' ∈ target \ grp a,
            (U_rx k')ᴴ *ᵥ (H k' *ᵥ w b a) = 0) ∧
          (∀ b : Fin B, ∀ k ∈ target,
            LinearIndependent ℂ fun a : {a // a ∈ I b k} ↦
              (U_rx k)ᴴ *ᵥ (H k *ᵥ w b a.1)) := by
  classical
  let m := (Ω - t - 1) * β
  let d := L - m
  let TSub := {T // T ∈ target.powersetCard (t + 1)}
  let eT : ∀ T : TSub, Fin m ≃ {j // j ∈ target \ T.1} × Fin β := fun T ↦
    Fintype.equivOfCardEq <| by
      have hT := Finset.mem_powersetCard.mp T.2
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
        Finset.card_sdiff_of_subset hT.1, htarget, hT.2]
      dsimp only [m]; congr 1
  let CoeffIdx := Σ b : Fin B, {a // a ∈ S b} × Fin d
  let Wpoly (b : Fin B) (a : {a // a ∈ S b}) (l : Fin L) :
      MvPolynomial (CoeffIdx ⊕ (Fin K × Fin G × Fin L)) ℂ :=
    ∑ r : Fin d,
      MvPolynomial.X (Sum.inl ⟨b, a, r⟩) *
        MvPolynomial.rename Sum.inr
          (adjKernelVec hm (zfPolyInterf hβG eT ⟨grp a.1, hgrp b a.1 a.2⟩) r l)
  let ek (b : Fin B) (k : {k // k ∈ target}) : Fin β ≃ {a // a ∈ I b k.1} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI_card b k.1 k.2])
  let Mpoly (b : Fin B) (k : {k // k ∈ target}) :
      Matrix (Fin β) (Fin β) (MvPolynomial (CoeffIdx ⊕ (Fin K × Fin G × Fin L)) ℂ) :=
    Matrix.of fun row col ↦
      ∑ l : Fin L,
        MvPolynomial.X (Sum.inr (k.1, ⟨row.1, lt_of_lt_of_le row.2 hβG⟩, l)) *
          Wpoly b ⟨(ek b k col).1, hI_sub b k.1 k.2 (ek b k col).2⟩ l
  let Dpoly (b : Fin B) (k : {k // k ∈ target}) := (Mpoly b k).det
  have hD_ne (b : Fin B) (k : {k // k ∈ target}) : Dpoly b k ≠ 0 :=
    zfRxDet_ne_zero target htarget hΩ hβG hm S grp I hgrp hI_sub hI_mem hI_card hI_cap eT ek b k
  let F : MvPolynomial (CoeffIdx ⊕ (Fin K × Fin G × Fin L)) ℂ :=
    ∏ b : Fin B, ∏ k : {k // k ∈ target}, Dpoly b k
  have hF_ne : F ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hD_ne b k
  let Gpoly : MvPolynomial CoeffIdx (MvPolynomial (Fin K × Fin G × Fin L) ℂ) :=
    MvPolynomial.sumAlgEquiv ℂ CoeffIdx (Fin K × Fin G × Fin L) F
  have hG_ne : Gpoly ≠ 0 := fun h0 ↦
    hF_ne ((MvPolynomial.sumAlgEquiv ℂ CoeffIdx (Fin K × Fin G × Fin L)).injective
      (by simpa [Gpoly] using h0))
  have hμ_ex : ∃ μ : CoeffIdx →₀ ℕ, Gpoly.coeff μ ≠ 0 := by
    by_contra h; push Not at h
    exact hG_ne (MvPolynomial.ext _ _ fun μ ↦ by simpa using h μ)
  obtain ⟨μ, hP_ne⟩ := hμ_ex
  let P : MvPolynomial (Fin K × Fin G × Fin L) ℂ := Gpoly.coeff μ
  let 𝒰 : Set (Fin K → Matrix (Fin G) (Fin L) ℂ) :=
    {H | MvPolynomial.eval (mimoChannelEntryEquiv K G L H) P ≠ 0}
  refine ⟨𝒰,
    (isOpen_setOf_mvPolynomial_eval_ne_zero P).preimage
      (mimoChannelEntryHomeomorph K G L).continuous,
    (mimoChannelEntryHomeomorph K G L).isOpenQuotientMap.dense_preimage_iff.mpr
      (dense_setOf_mvPolynomial_eval_ne_zero hP_ne),
    ae_mvPolynomial_eval_ne_zero_iidComplexGaussian hP_ne,
    ae_mvPolynomial_eval_ne_zero_volume hP_ne, ?_⟩
  intro H hH
  let x := mimoChannelEntryEquiv K G L H
  let Gx : MvPolynomial CoeffIdx ℂ := MvPolynomial.map (MvPolynomial.eval x) Gpoly
  have hGx_ne : Gx ≠ 0 := fun h0 ↦ by
    have hcoeff : Gx.coeff μ = 0 := by simp [h0]
    rw [MvPolynomial.coeff_map] at hcoeff
    exact hH hcoeff
  have hc_ex : ∃ c : CoeffIdx → ℂ, MvPolynomial.eval c Gx ≠ 0 := by
    by_contra h; push Not at h
    exact hGx_ne (MvPolynomial.funext fun c ↦ by rw [h c, map_zero])
  obtain ⟨c, hc⟩ := hc_ex
  have hF_eval : MvPolynomial.eval (Sum.elim c x) F ≠ 0 := by
    rwa [← eval_sumAlgEquiv_map_eval c x F]
  have hD_eval (b : Fin B) (k : {k // k ∈ target}) :
      MvPolynomial.eval (Sum.elim c x) (Dpoly b k) ≠ 0 := by
    rw [show MvPolynomial.eval (Sum.elim c x) F =
        ∏ b' : Fin B, ∏ k' : {k // k ∈ target},
          MvPolynomial.eval (Sum.elim c x) (Dpoly b' k') by simp [F]] at hF_eval
    exact Finset.prod_ne_zero_iff.mp
      (Finset.prod_ne_zero_iff.mp hF_eval b (Finset.mem_univ b)) k (Finset.mem_univ k)
  let w : Fin B → α → Fin L → ℂ := fun b a l ↦
    if ha : a ∈ S b then
      ∑ r : Fin d,
        c ⟨b, ⟨a, ha⟩, r⟩ * adjKernelVec hm (zfEvalInterf hβG eT H ⟨grp a, hgrp b a ha⟩) r l
    else 0
  refine ⟨w, ?_, ?_⟩
  · intro b a ha k' hk'
    let T : TSub := ⟨grp a, hgrp b a ha⟩
    have hker : zfEvalInterf hβG eT H T *ᵥ w b a = 0 := by
      rw [show w b a =
          ∑ r : Fin d, c ⟨b, ⟨a, ha⟩, r⟩ • adjKernelVec hm (zfEvalInterf hβG eT H T) r by
          funext l; simp [w, ha, T], Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [Matrix.mulVec_smul, mulVec_adjKernelVec_eq_zero, smul_zero]
    funext r
    rw [Pi.zero_apply, stdRxCombiner_conjTranspose_mulVec_apply]
    let row : Fin m := (eT T).symm (⟨k', hk'⟩, r)
    have hrow := congrFun hker row
    have heq : eT T row = (⟨k', hk'⟩, r) := (eT T).apply_symm_apply _
    simpa [zfEvalInterf, heq, Matrix.mulVec, dotProduct] using hrow
  · intro b k hk
    let kSub : {k // k ∈ target} := ⟨k, hk⟩
    let E : Matrix (Fin β) (Fin β) ℂ := (Mpoly b kSub).map (MvPolynomial.eval (Sum.elim c x))
    have hE_det : E.det ≠ 0 := by
      dsimp only [E]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hD_eval b kSub
    have hE_col (col : Fin β) :
        E.col col = (stdRxCombiner G β hβG)ᴴ *ᵥ (H k *ᵥ w b (ek b kSub col).1) := by
      funext row
      have haS : (ek b kSub col).1 ∈ S b := hI_sub b k hk (ek b kSub col).2
      have hW_eq (l : Fin L) :
          MvPolynomial.eval (Sum.elim c x) (Wpoly b ⟨(ek b kSub col).1, haS⟩ l) =
            w b (ek b kSub col).1 l := by
        simp only [Wpoly, map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, w, haS, ↓reduceDIte]
        refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
        rw [MvPolynomial.eval_rename]
        have hcomp : Sum.elim c x ∘ Sum.inr = x := funext fun _ ↦ rfl
        rw [hcomp, map_adjKernelVec]
        congr 1; ext row' l'; simp [zfPolyInterf, zfEvalInterf, x]
      rw [Matrix.col_apply, stdRxCombiner_conjTranspose_mulVec_apply, Matrix.mulVec, dotProduct]
      simp only [E, Matrix.map_apply, Mpoly, Matrix.of_apply, map_sum, map_mul,
        MvPolynomial.eval_X, Sum.elim_inr]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hW_eq l]; simp [x, kSub]
    have hlin : LinearIndependent ℂ (fun col : Fin β ↦
        (stdRxCombiner G β hβG)ᴴ *ᵥ (H k *ᵥ w b (ek b kSub col).1)) := by
      rw [show (fun col : Fin β ↦
          (stdRxCombiner G β hβG)ᴴ *ᵥ (H k *ᵥ w b (ek b kSub col).1)) = E.col from
        funext fun col ↦ (hE_col col).symm]
      exact Matrix.linearIndependent_cols_of_det_ne_zero hE_det
    simpa [Function.comp_def] using hlin.comp (ek b kSub).symm (ek b kSub).symm.injective

end GenericChannelZfEngine

end Papers.arxiv_2407_15743
