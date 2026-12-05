module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2410_10334.PermutationCycleIndex
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Geometric-Size Random Permutations and Independent Poisson Cycle Spectrum

This module formalizes Part A of Theorem `\label{cycleindex3}` from Section 2 of Souvik Ray,
*Component Spectrum of Large Sparse Uniformly Random Magical Squares* (`arXiv:2410.10334v1`):

* `geomPermMeasure x`: for $x \in (0, 1)$, the joint distribution of $(N_x, \Pi_x)$ on
  $\Sigma n : \mathbb{N},\, \mathrm{Perm}(\mathrm{Fin}\ n)$ where $N_x \sim \mathrm{Geom}_0(1 - x)$
  ($\mathbb{P}(N_x = n) = (1 - x) x^n$) and
  $\Pi_x \mid (N_x = n) \sim \mathrm{Uniform}(\mathscr{S}_n)$.
* `hasLaw_pi_permCycleCount_geomPermMeasure`, `hasLaw_permCycleCount_geomPermMeasure`, and
  `iIndepFun_permCycleCount_geomPermMeasure`: under `geomPermMeasure x`, the cycle counts
  $\{c_i(\Pi_x) : i \ge 1\}$ are mutually independent with marginal distributions
  $c_i(\Pi_x) \sim \mathrm{Poisson}(x^i / i)$.

## Main declarations

* `Papers.arxiv_2410_10334.instMeasurableSpacePerm`,
  `Papers.arxiv_2410_10334.instMeasurableSingletonClassPerm`.
* `Papers.arxiv_2410_10334.geomPermMeasure`,
  `Papers.arxiv_2410_10334.isProbabilityMeasure_geomPermMeasure`,
  `Papers.arxiv_2410_10334.geomPermMeasure_real_fst`,
  `Papers.arxiv_2410_10334.geomPermMeasure_cond_fst_eq`.
* `Papers.arxiv_2410_10334.hasLaw_pi_permCycleCount_geomPermMeasure`,
  `Papers.arxiv_2410_10334.hasLaw_permCycleCount_geomPermMeasure`,
  `Papers.arxiv_2410_10334.iIndepFun_permCycleCount_geomPermMeasure`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 2):

* Theorem `\label{cycleindex3}` (first part, geometric mixture $\Pi_x$):
  `geomPermMeasure`, `hasLaw_pi_permCycleCount_geomPermMeasure`,
  `hasLaw_permCycleCount_geomPermMeasure`, `iIndepFun_permCycleCount_geomPermMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal Nat PowerSeries Topology

namespace Papers.arxiv_2410_10334

/-! ### 1. Power Series Helper Lemmas for Geometric Mixture -/

section Helpers

private lemma constantCoeff_subst_zero {R : Type*} [CommRing R]
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) (f : PowerSeries R) :
    PowerSeries.constantCoeff (f.subst g) = PowerSeries.constantCoeff f := by
  have hsg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsg]
  have hterm (d : ℕ) : PowerSeries.coeff d f • PowerSeries.coeff 0 (g ^ d) =
      if d = 0 then PowerSeries.coeff 0 f else 0 := by
    cases d with
    | zero => simp
    | succ k =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  simp_rw [hterm]
  rw [finsum_eq_single _ 0 (fun d hd ↦ ite_eq_right hd), ite_eq_left rfl]

private lemma subst_exp_mul_neg {R : Type*} [CommRing R] [Algebra ℚ R]
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp R).subst g * (PowerSeries.exp R).subst (-g) = 1 := by
  have hsg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hneg : (PowerSeries.exp R).subst (-g) =
      (PowerSeries.evalNegHom (PowerSeries.exp R)).subst g := by
    have hr : PowerSeries.evalNegHom (PowerSeries.exp R) =
        (PowerSeries.exp R).subst (-PowerSeries.X : PowerSeries R) := by
      change PowerSeries.rescale (-1 : R) (PowerSeries.exp R) = _
      rw [PowerSeries.rescale_eq_subst, neg_one_smul]
    rw [hr, PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X'.neg hsg,
      ← PowerSeries.coe_substAlgHom hsg, map_neg, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hsg]
  rw [hneg, ← PowerSeries.subst_mul hsg, PowerSeries.exp_mul_exp_neg_eq_one,
    ← PowerSeries.coe_substAlgHom hsg, map_one]

/-- Exponential addition identity for formal power series with zero constant term. -/
theorem exp_subst_add_zero {R : Type*} [CommRing R] [Algebra ℚ R] {a b : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    (PowerSeries.exp R).subst (a + b) =
      (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b := by
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  have hab : PowerSeries.constantCoeff (a + b) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ha, hb, add_zero]
  have hab_neg : PowerSeries.constantCoeff (-(a + b)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hab, neg_zero]
  have hsa := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hsb := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  have hsnab := PowerSeries.HasSubst.of_constantCoeff_zero' hab_neg
  have hprod : ((PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b) *
      (PowerSeries.exp R).subst (-(a + b)) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_subst hsa,
        PowerSeries.derivative_subst hsb, PowerSeries.derivative_subst hsnab,
        PowerSeries.derivative_exp, Derivation.map_neg, Derivation.map_add,
        Derivation.map_one_eq_zero]
      simp only [smul_eq_mul]; ring
    · rw [map_mul, map_mul, constantCoeff_subst_zero ha, constantCoeff_subst_zero hb,
        constantCoeff_subst_zero hab_neg, PowerSeries.constantCoeff_exp, map_one, mul_one, mul_one]
  calc (PowerSeries.exp R).subst (a + b)
    _ = (((PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b) *
          (PowerSeries.exp R).subst (-(a + b))) * (PowerSeries.exp R).subst (a + b) := by
        rw [hprod, one_mul]
    _ = ((PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b) *
          ((PowerSeries.exp R).subst (a + b) * (PowerSeries.exp R).subst (-(a + b))) := by ring
    _ = (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b := by
        rw [subst_exp_mul_neg hab, mul_one]

end Helpers

/-! ### 2. Geometric Mixture `geomPermMeasure` and Product Poisson Law -/

section Poissonized

/-- Discrete measurable space on `Equiv.Perm α`, scoped to `Papers.arxiv_2410_10334`. -/
scoped instance instMeasurableSpacePerm (α : Type*) : MeasurableSpace (Equiv.Perm α) := ⊤

/-- Measurable singletons on `Equiv.Perm α`, scoped to `Papers.arxiv_2410_10334`. -/
scoped instance instMeasurableSingletonClassPerm (α : Type*) :
    MeasurableSingletonClass (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩

private lemma measurable_sigmaMk_perm (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) :=
  fun _ _ ↦ trivial

private lemma measurable_sigma_of_perm
    {β : Type*} [MeasurableSpace β] (f : (Σ n : ℕ, Equiv.Perm (Fin n)) → β) :
    Measurable f :=
  fun _ _ ↦ MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial

/-- Geometric-size mixture $\Pi_x$ on $\Sigma n,\, \mathrm{Perm}(\mathrm{Fin}\ n)$ with
$N_x \sim \mathrm{Geom}_0(1 - x)$ and
$\Pi_x \mid (N_x = n) \sim \mathrm{Uniform}(\mathscr{S}_n)$. -/
noncomputable def geomPermMeasure (x : ℝ) :
    Measure (Σ n : ℕ, Equiv.Perm (Fin n)) :=
  Measure.sum fun n ↦ ENNReal.ofReal ((1 - x) * x ^ n) •
    ((Equiv.Perm.uniformMeasure (Fin n)).map (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n))

/-- Definitional unfolding of `geomPermMeasure`. -/
theorem geomPermMeasure_def (x : ℝ) :
    geomPermMeasure x =
      Measure.sum fun n ↦ ENNReal.ofReal ((1 - x) * x ^ n) •
        ((Equiv.Perm.uniformMeasure (Fin n)).map (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n)) :=
  rfl

/-- For $x \in (0, 1)$, `geomPermMeasure x` is a probability measure. -/
theorem isProbabilityMeasure_geomPermMeasure {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (geomPermMeasure x) := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  constructor; rw [geomPermMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (n : ℕ) :
      (ENNReal.ofReal ((1 - x) * x ^ n) •
        ((Equiv.Perm.uniformMeasure (Fin n)).map
          (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n))) Set.univ =
        ENNReal.ofReal ((1 - x) * x ^ n) := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  rw [show (fun n ↦ (ENNReal.ofReal ((1 - x) * x ^ n) •
      ((Equiv.Perm.uniformMeasure (Fin n)).map
        (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n))) Set.univ) =
      (fun n ↦ ENNReal.ofReal ((1 - x) * x ^ n)) from funext hterm]
  have hhas : HasSum (fun n : ℕ ↦ (1 - x) * x ^ n) 1 := by
    have h := (hasSum_geometric_of_lt_one hx0.le hx1).mul_left (1 - x)
    rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hx1.ne')] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (sub_nonneg.mpr hx1.le)
      (pow_nonneg hx0.le n)) hhas.summable, hhas.tsum_eq, ENNReal.ofReal_one]

/-- The marginal distribution of `N_x` (`p.1`) under `geomPermMeasure x` is $(1 - x) x^n$. -/
theorem geomPermMeasure_real_fst {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (geomPermMeasure x).real {p | p.1 = n} = (1 - x) * x ^ n := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  have hm : MeasurableSet {p : Σ m : ℕ, Equiv.Perm (Fin m) | p.1 = n} :=
    measurable_sigma_of_perm Sigma.fst (measurableSet_singleton n)
  rw [Measure.real, geomPermMeasure_def, Measure.sum_apply _ hm, tsum_eq_single n]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm n) hm,
      show (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) ⁻¹' {p | p.1 = n} = Set.univ by
        ext π; simp,
      measure_univ, mul_one, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hx1.le)
        (pow_nonneg hx0.le n))]
  · intro m hm_ne
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm m) hm,
      show (@Sigma.mk ℕ (fun k ↦ Equiv.Perm (Fin k)) m) ⁻¹' {p | p.1 = n} = ∅ by
        ext π; simp [hm_ne],
      measure_empty, mul_zero]

/-- Conditional on `N_x = n`, `geomPermMeasure x` equals the uniform measure on
`Perm (Fin n)` pushed forward along `Sigma.mk n`. -/
theorem geomPermMeasure_cond_fst_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (geomPermMeasure x)[|{p | p.1 = n}] =
      (Equiv.Perm.uniformMeasure (Fin n)).map (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  have hm : MeasurableSet {p : Σ m : ℕ, Equiv.Perm (Fin m) | p.1 = n} :=
    measurable_sigma_of_perm Sigma.fst (measurableSet_singleton n)
  ext s hs
  rw [ProbabilityTheory.cond_apply hm, geomPermMeasure_def, Measure.sum_apply _ hm,
    Measure.sum_apply _ (hm.inter hs), tsum_eq_single n, tsum_eq_single n]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm n) hm,
      show (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) ⁻¹' {p | p.1 = n} = Set.univ by
        ext π; simp,
      measure_univ, mul_one,
      smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm n) (hm.inter hs),
      show (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) ⁻¹' ({p | p.1 = n} ∩ s) =
        (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) ⁻¹' s by ext π; simp,
      ← mul_assoc, ENNReal.inv_mul_cancel, one_mul,
      Measure.map_apply (measurable_sigmaMk_perm n) hs]
    · exact (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hx1) (pow_pos hx0 n))).ne'
    · exact ENNReal.ofReal_ne_top
  · intro m hm_ne
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm m) (hm.inter hs),
      show (@Sigma.mk ℕ (fun k ↦ Equiv.Perm (Fin k)) m) ⁻¹' ({p | p.1 = n} ∩ s) = ∅ by
        ext π; simp [hm_ne],
      measure_empty, mul_zero]
  · intro m hm_ne
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm m) hm,
      show (@Sigma.mk ℕ (fun k ↦ Equiv.Perm (Fin k)) m) ⁻¹' {p | p.1 = n} = ∅ by
        ext π; simp [hm_ne],
      measure_empty, mul_zero]

private noncomputable def singleExpCoeff (k : ℕ) (j : Fin k) (m : ℕ) : ℚ :=
  PowerSeries.coeff m ((PowerSeries.exp ℚ).subst
    (PowerSeries.C (1 / ((j.1 + 1 : ℕ) : ℚ)) * PowerSeries.X ^ (j.1 + 1)))

private noncomputable def expPartialCoeff (k : ℕ) (s : Finset (Fin k)) (m : ℕ) : ℚ :=
  PowerSeries.coeff m ((PowerSeries.exp ℚ).subst
    (∑ j ∈ s, PowerSeries.C (1 / ((j.1 + 1 : ℕ) : ℚ)) * PowerSeries.X ^ (j.1 + 1)))

private noncomputable def zeroPrefixCoeff (k m : ℕ) : ℚ :=
  PowerSeries.coeff m (permCycleIndexSeries ℚ (fun i ↦ if i ≤ k then 0 else 1))

private lemma constantCoeff_expPartialTerm (k : ℕ) (j : Fin k) :
    PowerSeries.constantCoeff
      (PowerSeries.C (1 / ((j.1 + 1 : ℕ) : ℚ)) * PowerSeries.X ^ (j.1 + 1)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul_X_pow,
    ite_eq_right (Nat.succ_ne_zero j.1).symm]

private lemma expPartialCoeff_nonneg {k : ℕ} (s : Finset (Fin k)) (m : ℕ) :
    0 ≤ expPartialCoeff k s m := by
  dsimp only [expPartialCoeff]
  let g := ∑ j ∈ s, PowerSeries.C (1 / ((j.1 + 1 : ℕ) : ℚ)) * PowerSeries.X ^ (j.1 + 1)
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_expPartialTerm k j
  have hpow_nn (p : PowerSeries ℚ) (hp : ∀ n, 0 ≤ PowerSeries.coeff n p) (e : ℕ) :
      ∀ n, 0 ≤ PowerSeries.coeff n (p ^ e) := by
    induction e with
    | zero => intro n; cases n <;> simp [PowerSeries.coeff_one]
    | succ e ihe =>
      intro n; rw [pow_succ, PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (ihe q.1) (hp q.2)
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg0)]
  refine finsum_nonneg fun d ↦ ?_
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  refine mul_nonneg (by positivity) (hpow_nn g (fun n ↦ ?_) d m)
  rw [map_sum]; exact Finset.sum_nonneg fun j _ ↦ by
    rw [PowerSeries.coeff_C_mul_X_pow]; split_ifs <;> positivity

private lemma singleExpCoeff_mul_eq (k : ℕ) (j : Fin k) (x : ℝ) (m : ℕ) :
    (singleExpCoeff k j m : ℝ) * x ^ m =
      if j.1 + 1 ∣ m then
        (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)) ^ (m / (j.1 + 1)) / ((m / (j.1 + 1))! : ℝ)
      else 0 := by
  dsimp only [singleExpCoeff]
  let tj : PowerSeries ℚ := PowerSeries.C (1 / ((j.1 + 1 : ℕ) : ℚ)) * PowerSeries.X ^ (j.1 + 1)
  change (PowerSeries.coeff (R := ℚ) m ((PowerSeries.exp ℚ).subst tj) : ℝ) * x ^ m = _
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero'
    (constantCoeff_expPartialTerm k j))]
  have hterm' (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp ℚ) •
        PowerSeries.coeff m (tj ^ d) =
      if m = (j.1 + 1) * d then (1 / (d ! : ℚ)) * (1 / ((j.1 + 1 : ℕ) : ℚ)) ^ d else 0 := by
    dsimp only [tj]
    rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul_X_pow,
      PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [show (fun d ↦ PowerSeries.coeff d (PowerSeries.exp ℚ) • PowerSeries.coeff m (tj ^ d)) = _
    from funext hterm']
  split_ifs with hdvd
  · rw [finsum_eq_single _ (m / (j.1 + 1))]
    · rw [ite_eq_left (Nat.mul_div_cancel' hdvd).symm]; push_cast
      have hxm : x ^ m = (x ^ (j.1 + 1)) ^ (m / (j.1 + 1)) := by
        rw [← pow_mul, Nat.mul_div_cancel' hdvd]
      rw [hxm, div_pow]; ring
    · intro d hd; rw [ite_eq_right]; intro heq; apply hd
      rw [heq, Nat.mul_div_cancel_left d (Nat.succ_pos j.1)]
  · rw [finsum_eq_zero_of_forall_eq_zero fun d ↦ ite_eq_right fun heq ↦ hdvd ⟨d, heq⟩]; simp

private lemma expPartialCoeff_insert (k : ℕ) (j : Fin k) (s : Finset (Fin k)) (hj : j ∉ s) (m : ℕ) :
    expPartialCoeff k (insert j s) m =
      ∑ p ∈ Finset.antidiagonal m, singleExpCoeff k j p.1 * expPartialCoeff k s p.2 := by
  dsimp only [expPartialCoeff, singleExpCoeff]
  let term (i : Fin k) : PowerSeries ℚ :=
    PowerSeries.C (1 / ((i.1 + 1 : ℕ) : ℚ)) * PowerSeries.X ^ (i.1 + 1)
  have hs0 : PowerSeries.constantCoeff (∑ i ∈ s, term i) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_expPartialTerm k i
  change PowerSeries.coeff m ((PowerSeries.exp ℚ).subst (∑ i ∈ insert j s, term i)) = _
  rw [Finset.sum_insert hj, exp_subst_add_zero (constantCoeff_expPartialTerm k j) hs0,
    PowerSeries.coeff_mul]

private lemma hasSum_antidiagonal_of_nonneg {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun m ↦ ∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2) (a * b) := by
  have hfn : Summable fun n ↦ ‖f n‖ :=
    hf.summable.congr fun n ↦ (Real.norm_of_nonneg (hf0 n)).symm
  have hgn : Summable fun n ↦ ‖g n‖ :=
    hg.summable.congr fun n ↦ (Real.norm_of_nonneg (hg0 n)).symm
  have hs : Summable fun m ↦ ∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2 :=
    summable_sum_mul_antidiagonal_of_summable_norm' hfn hf.summable hgn hg.summable
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at htsum
  exact htsum ▸ hs.hasSum

private lemma summable_expPartialCoeff (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (s : Finset (Fin k)) :
    Summable (fun m : ℕ ↦ (expPartialCoeff k s m : ℝ) * x ^ m) ∧
      (∑' m : ℕ, (expPartialCoeff k s m : ℝ) * x ^ m) =
        ∏ j ∈ s, Real.exp (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)) := by
  obtain ⟨hx0, _⟩ := Set.mem_Ioo.mp hx
  suffices h : HasSum (fun m : ℕ ↦ (expPartialCoeff k s m : ℝ) * x ^ m)
      (∏ j ∈ s, Real.exp (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))) from ⟨h.summable, h.tsum_eq⟩
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun m ↦ ?_
    simp only [expPartialCoeff, Finset.sum_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one]
    cases m <;> simp
  | @insert j s hj ih =>
    have hfj_hasSum : HasSum (fun m : ℕ ↦ (singleExpCoeff k j m : ℝ) * x ^ m)
        (Real.exp (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))) := by
      have hexp := Real.exp_eq_exp_ℝ ▸
        NormedSpace.expSeries_div_hasSum_exp (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))
      have hinj : Function.Injective (fun d : ℕ ↦ (j.1 + 1) * d) :=
        mul_right_injective₀ (Nat.succ_ne_zero j.1)
      rw [← hinj.hasSum_iff (f := fun m ↦ (singleExpCoeff k j m : ℝ) * x ^ m) (fun m hm ↦ by
          rw [singleExpCoeff_mul_eq, ite_eq_right]; rintro ⟨d, rfl⟩; exact hm ⟨d, rfl⟩)]
      exact hexp.congr_fun fun d ↦ by
        dsimp only [Function.comp_def]
        rw [singleExpCoeff_mul_eq, ite_eq_left (dvd_mul_right _ _),
          Nat.mul_div_cancel_left d (Nat.succ_pos j.1)]
    have hfj_nn (m : ℕ) : 0 ≤ (singleExpCoeff k j m : ℝ) * x ^ m := by
      rw [singleExpCoeff_mul_eq]; split_ifs <;> positivity
    have ih_nn (m : ℕ) : 0 ≤ (expPartialCoeff k s m : ℝ) * x ^ m :=
      mul_nonneg (Rat.cast_nonneg.mpr (expPartialCoeff_nonneg s m)) (pow_nonneg hx0.le m)
    rw [Finset.prod_insert hj]
    refine (hasSum_antidiagonal_of_nonneg hfj_nn ih_nn hfj_hasSum ih).congr_fun fun m ↦ ?_
    rw [expPartialCoeff_insert k j s hj m, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Rat.cast_mul, ← Finset.mem_antidiagonal.mp hp, pow_add]; ring

private lemma tsum_zeroPrefixCoeff (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun m : ℕ ↦ (zeroPrefixCoeff k m : ℝ) * x ^ m) ∧
      (∑' m : ℕ, (zeroPrefixCoeff k m : ℝ) * x ^ m) =
        (1 - x)⁻¹ * ∏ j : Fin k, Real.exp (-(x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))) := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  let a (m : ℕ) : ℝ := (zeroPrefixCoeff k m : ℝ) * x ^ m
  have ha_nn (m : ℕ) : 0 ≤ a m := by
    dsimp only [a, zeroPrefixCoeff]; rw [coeff_permCycleIndexSeries]
    have hge : 0 ≤ (1 / (m ! : ℚ)) * ∑ π : Equiv.Perm (Fin m),
        ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℚ) else 1) ^ permCycleCount π i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
        split_ifs <;> positivity)
    exact mul_nonneg (Rat.cast_nonneg.mpr hge) (pow_nonneg hx0.le m)
  have ha_le (m : ℕ) : a m ≤ x ^ m := by
    dsimp only [a, zeroPrefixCoeff]; rw [coeff_permCycleIndexSeries]
    have hterm_le (π : Equiv.Perm (Fin m)) :
        ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℚ) else 1) ^ permCycleCount π i ≤ 1 := by
      by_cases h0 : ∃ i ∈ Finset.Icc 1 m, i ≤ k ∧ permCycleCount π i ≠ 0
      · obtain ⟨i, hi, hik, hne⟩ := h0
        rw [Finset.prod_eq_zero hi (by rw [ite_eq_left hik, zero_pow hne])]; norm_num
      · push Not at h0
        rw [Finset.prod_eq_one fun i hi ↦ by
          by_cases hik : i ≤ k
          · rw [h0 i hi hik, pow_zero]
          · rw [ite_eq_right hik, one_pow]]
    have hle1 : (1 / (m ! : ℚ)) * ∑ π : Equiv.Perm (Fin m),
        ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℚ) else 1) ^ permCycleCount π i ≤ 1 :=
      calc (1 / (m ! : ℚ)) * ∑ π : Equiv.Perm (Fin m), _
        _ ≤ (1 / (m ! : ℚ)) * ∑ _π : Equiv.Perm (Fin m), (1 : ℚ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ hterm_le π) (by positivity)
        _ = 1 := by
            have hne : (m ! : ℚ) ≠ 0 := by positivity
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_one, one_div_mul_cancel hne]
    exact mul_le_of_le_one_left (pow_nonneg hx0.le m) (by exact_mod_cast hle1)
  have ha_sum : Summable a :=
    Summable.of_nonneg_of_le ha_nn ha_le (summable_geometric_of_lt_one hx0.le hx1)
  obtain ⟨hb_sum, hb_tsum⟩ := summable_expPartialCoeff k hx Finset.univ
  let b (m : ℕ) : ℝ := (expPartialCoeff k Finset.univ m : ℝ) * x ^ m
  have hP_mul : permCycleIndexSeries ℚ (fun i ↦ if i ≤ k then 0 else 1) *
        (PowerSeries.exp ℚ).subst (∑ j : Fin k,
          PowerSeries.C (1 / ((j.1 + 1 : ℕ) : ℚ)) * PowerSeries.X ^ (j.1 + 1)) =
      PowerSeries.mk (fun _ ↦ (1 : ℚ)) := by
    let term (j : Fin k) : PowerSeries ℚ :=
      PowerSeries.C (1 / ((j.1 + 1 : ℕ) : ℚ)) * PowerSeries.X ^ (j.1 + 1)
    let gP : PowerSeries ℚ :=
      PowerSeries.mk fun n ↦ if 1 ≤ n then (1 / (n : ℚ)) * (if n ≤ k then 0 else 1) else 0
    have hgP0 : PowerSeries.constantCoeff gP = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
    have hg10 : PowerSeries.constantCoeff (∑ j : Fin k, term j) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_expPartialTerm k j
    have hg_sum : gP + ∑ j : Fin k, term j =
        PowerSeries.mk fun n ↦ if 1 ≤ n then 1 / (n : ℚ) else 0 := by
      ext m; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
      simp_rw [term, PowerSeries.coeff_C_mul_X_pow]
      by_cases hm1 : 1 ≤ m
      · by_cases hmk : m ≤ k
        · rw [ite_eq_left hm1, ite_eq_left hm1, ite_eq_left hmk, mul_zero, zero_add,
            Finset.sum_eq_single ⟨m - 1, by omega⟩]
          · rw [ite_eq_left (by dsimp; omega), show m - 1 + 1 = m by omega]
          · intro j _ hj; rw [ite_eq_right]; intro hmj; apply hj; ext; dsimp; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_left hm1, ite_eq_left hm1, ite_eq_right hmk, mul_one,
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega), add_zero]
      · have hm0 : m = 0 := by omega
        subst hm0; simp
    have hP_eq : permCycleIndexSeries ℚ (fun i ↦ if i ≤ k then 0 else 1) =
        (PowerSeries.exp ℚ).subst gP := by
      simpa only [gP, Algebra.algebraMap_self, RingHom.id_apply] using
        permCycleIndexSeries_eq_exp_subst ℚ (fun i ↦ if i ≤ k then 0 else 1)
    have hconst : (PowerSeries.exp ℚ).subst
        (PowerSeries.mk fun n ↦ if 1 ≤ n then 1 / (n : ℚ) else 0) =
        PowerSeries.mk (fun _ ↦ (1 : ℚ)) := by
      have h1 := permCycleIndexSeries_eq_exp_subst ℚ (fun _ ↦ 1)
      rw [permCycleIndexSeries_const_one] at h1
      simpa only [Algebra.algebraMap_self, RingHom.id_apply, mul_one] using h1.symm
    change permCycleIndexSeries ℚ (fun i ↦ if i ≤ k then 0 else 1) *
      (PowerSeries.exp ℚ).subst (∑ j : Fin k, term j) = _
    rw [hP_eq, ← exp_subst_add_zero hgP0 hg10, hg_sum, hconst]
  have ha_norm : Summable fun m ↦ ‖a m‖ :=
    ha_sum.congr fun m ↦ (Real.norm_of_nonneg (ha_nn m)).symm
  have hb_norm : Summable fun m ↦ ‖b m‖ :=
    hb_sum.congr fun m ↦ (Real.norm_of_nonneg (mul_nonneg
      (Rat.cast_nonneg.mpr (expPartialCoeff_nonneg Finset.univ m))
      (pow_nonneg hx0.le m))).symm
  have hcauchy_ab := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
  have hanti_geom (m : ℕ) : ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2 = x ^ m := by
    have hcoeff : ∑ p ∈ Finset.antidiagonal m,
          zeroPrefixCoeff k p.1 * expPartialCoeff k Finset.univ p.2 = 1 := by
      dsimp only [zeroPrefixCoeff, expPartialCoeff]
      rw [← PowerSeries.coeff_mul, hP_mul, PowerSeries.coeff_mk]
    have hcast := congrArg (fun q : ℚ ↦ (q : ℝ) * x ^ m) hcoeff
    push_cast at hcast
    rw [one_mul, Finset.sum_mul] at hcast
    rw [← hcast]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    dsimp only [a, b]; rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  rw [show (fun m ↦ ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2) = (fun m ↦ x ^ m) from
    funext hanti_geom] at hcauchy_ab
  rw [(hasSum_geometric_of_lt_one hx0.le hx1).tsum_eq, hb_tsum] at hcauchy_ab
  have hpos_prod : 0 < ∏ j : Fin k, Real.exp (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)) :=
    Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine ⟨ha_sum, ?_⟩
  rw [(eq_div_iff hpos_prod.ne').mpr hcauchy_ab, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← Real.exp_neg]

private lemma geomPermMeasure_real_forall_permCycleCount_eq
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (q : Fin k → ℕ) :
    (geomPermMeasure x).real {p | ∀ j : Fin k, permCycleCount p.2 (j.1 + 1) = q j} =
      ∏ j : Fin k,
        (poissonMeasure (Real.toNNReal (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)))).real {q j} := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  let E : Set (Σ n : ℕ, Equiv.Perm (Fin n)) :=
    {p | ∀ j : Fin k, permCycleCount p.2 (j.1 + 1) = q j}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ j : Fin k, {p | permCycleCount p.2 (j.1 + 1) = q j} by ext p; simp [E]]
    exact MeasurableSet.iInter fun j ↦
      (measurable_sigma_of_perm (fun p ↦ permCycleCount p.2 (j.1 + 1)))
        (measurableSet_singleton _)
  let M : ℕ := ∑ j : Fin k, (j.1 + 1) * q j
  let Rq : ℝ := ∏ j : Fin k, (1 / ((j.1 + 1 : ℕ) : ℝ)) ^ q j / ((q j)! : ℝ)
  have hterm (n : ℕ) :
      ((ENNReal.ofReal ((1 - x) * x ^ n) •
        ((Equiv.Perm.uniformMeasure (Fin n)).map
          (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n))) E).toReal =
        if M ≤ n then (1 - x) * x ^ M * Rq * ((zeroPrefixCoeff k (n - M) : ℝ) * x ^ (n - M))
        else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm n) hE,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hx1.le)
        (pow_nonneg hx0.le n))]
    change _ * (Equiv.Perm.uniformMeasure (Fin n)).real
      ((@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) ⁻¹' E) = _
    rw [show (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n) ⁻¹' E =
        {π | ∀ j : Fin k, permCycleCount π (j.1 + 1) = q j} from rfl,
      uniformMeasure_real_forall_permCycleCount_eq n k q]
    split_ifs with hle
    · rw [show x ^ n = x ^ M * x ^ (n - M) by rw [← pow_add, Nat.add_sub_of_le hle]]
      dsimp only [Rq, M, zeroPrefixCoeff]; ring
    · rw [mul_zero]
  obtain ⟨hP_sum, hP_tsum⟩ := tsum_zeroPrefixCoeff k hx
  have hsum_all : HasSum (fun n : ℕ ↦ ((ENNReal.ofReal ((1 - x) * x ^ n) •
        ((Equiv.Perm.uniformMeasure (Fin n)).map
          (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n))) E).toReal)
      (∏ j : Fin k,
        (poissonMeasure (Real.toNNReal (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)))).real {q j}) := by
    rw [show (fun n : ℕ ↦ ((ENNReal.ofReal ((1 - x) * x ^ n) •
        ((Equiv.Perm.uniformMeasure (Fin n)).map
          (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n))) E).toReal) = _ from funext hterm]
    rw [← hasSum_nat_add_iff' M]
    rw [Finset.sum_eq_zero (fun n hn ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hn))),
      sub_zero]
    have hcongr : (fun n : ℕ ↦ if M ≤ n + M then
          (1 - x) * x ^ M * Rq * ((zeroPrefixCoeff k (n + M - M) : ℝ) * x ^ (n + M - M))
        else 0) =
        fun n : ℕ ↦ ((1 - x) * x ^ M * Rq) * ((zeroPrefixCoeff k n : ℝ) * x ^ n) := by
      ext n; rw [ite_eq_left (Nat.le_add_left M n), Nat.add_sub_cancel]
    rw [hcongr]
    have hprod_eq : ((1 - x) * x ^ M * Rq) *
          ((1 - x)⁻¹ * ∏ j : Fin k, Real.exp (-(x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)))) =
        ∏ j : Fin k,
          (poissonMeasure (Real.toNNReal (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)))).real {q j} := by
      have hxM : x ^ M = ∏ j : Fin k, (x ^ (j.1 + 1)) ^ q j := by
        dsimp only [M]
        induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.prod_insert hj, pow_add, pow_mul, ih]
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
      have hcancel : ((1 - x) * x ^ M * Rq) *
          ((1 - x)⁻¹ * ∏ j : Fin k, Real.exp (-(x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)))) =
          x ^ M * Rq * ∏ j : Fin k, Real.exp (-(x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))) := by
        calc ((1 - x) * x ^ M * Rq) *
              ((1 - x)⁻¹ * ∏ j : Fin k, Real.exp (-(x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))))
          _ = ((1 - x) * (1 - x)⁻¹) *
              (x ^ M * Rq * ∏ j : Fin k, Real.exp (-(x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)))) := by
              ring
          _ = x ^ M * Rq * ∏ j : Fin k, Real.exp (-(x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))) := by
              rw [mul_inv_cancel₀ h1x, one_mul]
      rw [hcancel, hxM]
      dsimp only [Rq]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [poissonMeasure_real_singleton,
        Real.coe_toNNReal _ (div_nonneg (pow_nonneg hx0.le _) (Nat.cast_nonneg _))]
      rw [div_pow, div_pow, one_pow]; ring
    rw [← hprod_eq, ← hP_tsum]; exact hP_sum.hasSum.mul_left ((1 - x) * x ^ M * Rq)
  have hfin (n : ℕ) :
      ((ENNReal.ofReal ((1 - x) * x ^ n) •
        ((Equiv.Perm.uniformMeasure (Fin n)).map
          (@Sigma.mk ℕ (fun m ↦ Equiv.Perm (Fin m)) n))) E) ≠ ∞ := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_perm n) hE]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real, geomPermMeasure_def, Measure.sum_apply _ hE,
    ENNReal.tsum_toReal_eq hfin, hsum_all.tsum_eq]

/-- **Theorem `\label{cycleindex3}` (A), joint product law**: under the geometric mixture
`geomPermMeasure x` ($x \in (0, 1)$), the cycle-count process $(c_1(\Pi_x), c_2(\Pi_x), \ldots)$
has the infinite product law of independent $\mathrm{Poisson}(x^i / i)$ distributions. -/
theorem hasLaw_pi_permCycleCount_geomPermMeasure {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasLaw (fun (p : Σ n : ℕ, Equiv.Perm (Fin n)) (i : ℕ+) ↦ permCycleCount p.2 i)
      (Measure.infinitePi fun i : ℕ+ ↦
        poissonMeasure (Real.toNNReal (x ^ (i : ℕ) / (i : ℝ))))
      (geomPermMeasure x) := by
  let X : (Σ n : ℕ, Equiv.Perm (Fin n)) → ℕ+ → ℕ := fun p i ↦ permCycleCount p.2 i
  have hX_meas : Measurable X := measurable_sigma_of_perm X
  refine ⟨hX_meas.aemeasurable, Measure.eq_infinitePi _ fun s t _ ↦ ?_⟩
  classical
  let k : ℕ := s.sup (fun i : ℕ+ ↦ i.1)
  let T : Fin k → Set ℕ := fun j ↦
    if Nat.succPNat j.1 ∈ s then t (Nat.succPNat j.1) else Set.univ
  let μk : Measure (Fin k → ℕ) :=
    Measure.pi fun j : Fin k ↦
      poissonMeasure (Real.toNNReal (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ)))
  let Xk : (Σ n : ℕ, Equiv.Perm (Fin n)) → Fin k → ℕ := fun p j ↦ permCycleCount p.2 (j.1 + 1)
  have hXk_meas : Measurable Xk := measurable_sigma_of_perm Xk
  have hpre : X ⁻¹' (Set.pi (s : Set ℕ+) t) = Xk ⁻¹' (Set.univ.pi T) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_const, X, Xk, T]
    refine ⟨fun hp j ↦ by split_ifs with hj <;> [exact hp _ hj; trivial], fun hp i hi ↦ ?_⟩
    have hik : i.1 ≤ k := Finset.le_sup (f := fun x : ℕ+ ↦ x.1) hi
    have hi1 : 1 ≤ i.1 := i.2
    have hp' := hp ⟨i.1 - 1, by omega⟩
    have hi_eq : Nat.succPNat (⟨i.1 - 1, by omega⟩ : Fin k).1 = i :=
      PNat.eq (by change (i.1 - 1) + 1 = i.1; omega)
    rw [hi_eq, ite_eq_left hi] at hp'
    have hi_nat : (⟨i.1 - 1, by omega⟩ : Fin k).1 + 1 = (i : ℕ) := Nat.sub_add_cancel i.2
    rwa [hi_nat] at hp'
  have hprod_eq : (∏ i ∈ s,
        poissonMeasure (Real.toNNReal (x ^ (i : ℕ) / (i : ℝ))) (t i)) =
      μk (Set.univ.pi T) := by
    rw [Measure.pi_pi]; symm
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin k ↦ Nat.succPNat j.1 ∈ s)]
    have hnot1 : (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ Nat.succPNat j.1 ∉ s),
        poissonMeasure (Real.toNNReal (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))) (T j)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        dsimp only [T]; rw [ite_eq_right (Finset.mem_filter.mp hj).2, measure_univ]
    rw [hnot1, mul_one]
    refine Finset.prod_bij (fun j _ ↦ Nat.succPNat j.1)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by
        have := congrArg PNat.val h; change j₁.1 + 1 = j₂.1 + 1 at this; omega))
      (fun i hi ↦ ⟨⟨i.1 - 1, by
          have := Finset.le_sup (f := fun x : ℕ+ ↦ x.1) hi; have := i.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          convert hi using 1; exact PNat.eq (Nat.sub_add_cancel i.2)⟩,
        PNat.eq (Nat.sub_add_cancel i.2)⟩)
      (fun j hj ↦ by dsimp only [T]; rw [ite_eq_left (Finset.mem_filter.mp hj).2]; rfl)
  have hmap_eq : (geomPermMeasure x).map Xk = μk := by
    refine Measure.ext_of_singleton fun q ↦ ?_
    rw [Measure.map_apply hXk_meas (measurableSet_singleton q),
      show Xk ⁻¹' {q} = {p | ∀ j : Fin k, permCycleCount p.2 (j.1 + 1) = q j} by
        ext p; simp [Xk, funext_iff],
      show ({q} : Set (Fin k → ℕ)) = Set.univ.pi fun j ↦ {q j} by ext y; simp [funext_iff],
      Measure.pi_pi]
    have h_eq : ((geomPermMeasure x).real {p | ∀ j : Fin k, permCycleCount p.2 (j.1 + 1) = q j}) =
        (∏ j : Fin k,
          poissonMeasure (Real.toNNReal (x ^ (j.1 + 1) / ((j.1 + 1 : ℕ) : ℝ))) {q j}).toReal := by
      rw [ENNReal.toReal_prod]; exact geomPermMeasure_real_forall_permCycleCount_eq hx k q
    rw [Measure.real] at h_eq
    have : IsProbabilityMeasure (geomPermMeasure x) := isProbabilityMeasure_geomPermMeasure hx
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)).mp h_eq
  rw [Measure.map_apply hX_meas
      (MeasurableSet.pi s.countable_toSet (fun _ _ ↦ MeasurableSet.of_discrete)),
    hpre, hprod_eq, ← Measure.map_apply hXk_meas
      (MeasurableSet.univ_pi (fun _ ↦ MeasurableSet.of_discrete)),
    hmap_eq]

/-- **Theorem `\label{cycleindex3}` (A), marginal laws**: under `geomPermMeasure x`, each
$c_i(\Pi_x)$ is distributed as $\mathrm{Poisson}(x^i / i)$. -/
theorem hasLaw_permCycleCount_geomPermMeasure {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ+) :
    HasLaw (fun p : Σ n : ℕ, Equiv.Perm (Fin n) ↦ permCycleCount p.2 i)
      (poissonMeasure (Real.toNNReal (x ^ (i : ℕ) / (i : ℝ))))
      (geomPermMeasure x) := by
  have hlaw := hasLaw_pi_permCycleCount_geomPermMeasure hx
  refine ⟨(measurable_pi_apply i).comp_aemeasurable hlaw.aemeasurable, ?_⟩
  rw [show (fun p : Σ n : ℕ, Equiv.Perm (Fin n) ↦ permCycleCount p.2 i) =
      (fun f : ℕ+ → ℕ ↦ f i) ∘ (fun p j ↦ permCycleCount p.2 j) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hlaw.aemeasurable,
    hlaw.map_eq, Measure.infinitePi_map_eval]

/-- **Theorem `\label{cycleindex3}` (A), independence**: under `geomPermMeasure x`, the
cycle counts $\{c_i(\Pi_x) : i \ge 1\}$ are mutually independent. -/
theorem iIndepFun_permCycleCount_geomPermMeasure {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iIndepFun (fun (i : ℕ+) (p : Σ n : ℕ, Equiv.Perm (Fin n)) ↦ permCycleCount p.2 i)
      (geomPermMeasure x) := by
  have : IsProbabilityMeasure (geomPermMeasure x) := isProbabilityMeasure_geomPermMeasure hx
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi
    (fun i ↦ hasLaw_permCycleCount_geomPermMeasure hx i)
    (measurable_sigma_of_perm _).aemeasurable).mpr
    (hasLaw_pi_permCycleCount_geomPermMeasure hx)

end Poissonized

end Papers.arxiv_2410_10334
