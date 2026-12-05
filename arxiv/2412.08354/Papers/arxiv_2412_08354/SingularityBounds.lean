module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08354.Defs

import Mathlib.RingTheory.Localization.FractionRing

/-!
# Zuniga-Galindo Singularity Bounds, Lemma ZG2, and Perturbation Invariance

Algebraic API for iterated dilations (including the DVR valuation bridges `addVal_pow_irreducible`
and `pow_irreducible_dvd_iff_le_addVal`), Zuniga-Galindo's compactness bounds on singularity and
criticality indices, Lemma `ZG2`, perturbation invariance for Proposition `ezlemma`, and
criticality index bounds for Thom--Sebastiani sums from Section 2 of Quy Thuong Lê and Hoang
Long Nguyen (`arXiv:2412.08354`).

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 2.1 (L181--216): `supSingIndex_lt_top`, `supCritIndex_lt_top`,
    `singIndex_iterPoly_zero_le`, `iterSingularSet_eq_empty_of_gt`.
  - Section 2.2 (L245--295): `iterExpSum_le_singIndex_add_length`, `perturbation_iter_eq`.
-/

public section

open Filter Set ValuativeRel IsDiscreteValuationRing
open MvPolynomial (C X pderiv aeval)

namespace Papers.arxiv_2412_08354

/-! ### Part 1: Algebraic API for `affineShift`, `minCoeffVal`, and Iterated Dilations -/

section AffineShiftAPI

variable {R : Type*} [CommRing R] {ι : Type*}

@[simp] theorem affineShift_zero (c : R) (P : ι → R) :
    affineShift c P (0 : MvPolynomial ι R) = 0 := by simp [affineShift_def]
@[simp] theorem affineShift_add (c : R) (P : ι → R) (f g : MvPolynomial ι R) :
    affineShift c P (f + g) = affineShift c P f + affineShift c P g := by simp [affineShift_def]
@[simp] theorem affineShift_mul (c : R) (P : ι → R) (f g : MvPolynomial ι R) :
    affineShift c P (f * g) = affineShift c P f * affineShift c P g := by simp [affineShift_def]
@[simp] theorem affineShift_C (c : R) (P : ι → R) (a : R) :
    affineShift c P (C a) = C a := by simp [affineShift_def, MvPolynomial.algebraMap_eq]
@[simp] theorem affineShift_X (c : R) (P : ι → R) (i : ι) :
    affineShift c P (X i) = C (P i) + C c * X i := by simp [affineShift_def]
@[simp] theorem affineShift_one_zero (f : MvPolynomial ι R) :
    affineShift (1 : R) (0 : ι → R) f = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]
/-- `affineShift` commutes with multiplication by a constant polynomial. -/
theorem affineShift_C_mul (c : R) (P : ι → R) (a : R) (f : MvPolynomial ι R) :
    affineShift c P (C a * f) = C a * affineShift c P f := by
  simp [affineShift_def, MvPolynomial.algebraMap_eq]
/-- Composition law for `affineShift`: shifting twice composes the affine maps. -/
theorem affineShift_affineShift (c₁ c₂ : R) (P Q : ι → R) (f : MvPolynomial ι R) :
    affineShift c₂ Q (affineShift c₁ P f) = affineShift (c₁ * c₂) (P + c₁ • Q) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [affineShift_mul, affineShift_X, affineShift_add, affineShift_C, hp,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]; ring
/-- Ring homomorphisms commute with `affineShift`. -/
theorem map_affineShift {S : Type*} [CommRing S] (φ : R →+* S) (c : R) (P : ι → R)
    (f : MvPolynomial ι R) :
    (affineShift c P f).map φ = affineShift (φ c) (fun i ↦ φ (P i)) (f.map φ) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => simp [hp]
/-- `affineShift` by a nonzero dilation factor over an integral domain preserves nonvanishing. -/
theorem affineShift_ne_zero_of_ne_zero [IsDomain R] {c : R} (hc : c ≠ 0) (P : ι → R)
    {f : MvPolynomial ι R} (hf : f ≠ 0) : affineShift c P f ≠ 0 := fun h0 ↦ by
  let φ := algebraMap R (FractionRing R)
  have hφ := IsFractionRing.injective R (FractionRing R)
  have hc' : φ c ≠ 0 := fun h ↦ hc (hφ (h.trans (map_zero φ).symm))
  have h2 := congrArg (affineShift (φ c)⁻¹ (fun i ↦ -((φ c)⁻¹ * φ (P i))))
    (show affineShift (φ c) (fun i ↦ φ (P i)) (f.map φ) = 0 by rw [← map_affineShift, h0]; simp)
  rw [affineShift_affineShift, affineShift_zero, mul_inv_cancel₀ hc',
    show (fun i ↦ φ (P i)) + φ c • (fun i ↦ -((φ c)⁻¹ * φ (P i))) = 0 from funext fun i ↦ by
      simp [mul_neg, ← mul_assoc, mul_inv_cancel₀ hc'], affineShift_one_zero] at h2
  exact hf (MvPolynomial.map_injective φ hφ (h2.trans (map_zero _).symm))
/-- Exact division by `π ^ e` inverts multiplication by `C (π ^ e)` when `π ^ e` divides coeffs. -/
theorem C_pow_mul_divPowUniformizer (π : R) (e : ℕ) (f : MvPolynomial ι R)
    (h : ∀ ω, π ^ e ∣ f.coeff ω) : C (π ^ e) * divPowUniformizer π e f = f := by
  rw [divPowUniformizer_def, Finset.mul_sum]; conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs with hω
  · rw [MvPolynomial.C_mul_monomial, ← hω.choose_spec]
  · exact absurd (h ω) hω
/-- Chain rule for partial derivatives of `affineShift`. -/
theorem pderiv_affineShift (i : ι) (c : R) (P : ι → R) (f : MvPolynomial ι R) :
    pderiv i (affineShift c P f) = C c * affineShift c P (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp [hp, hq, mul_add]
  | mul_X p j hp =>
    classical
    by_cases hji : j = i <;> simp [Derivation.leibniz, MvPolynomial.pderiv_X, hp, hji] <;> ring
private theorem coeff_zero_eq_aeval_zero (g : MvPolynomial ι R) :
    g.coeff 0 = aeval (0 : ι → R) g := by
  change g.coeff 0 = MvPolynomial.eval 0 g
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
private theorem coeff_single_one_eq_aeval_zero_pderiv (i : ι) (g : MvPolynomial ι R) :
    g.coeff (Finsupp.single i 1) = aeval (0 : ι → R) (pderiv i g) := by
  rw [← coeff_zero_eq_aeval_zero, MvPolynomial.coeff_pderiv]; simp
/-- The constant coefficient of `affineShift c P f` is `f(P)`. -/
theorem coeff_zero_affineShift (c : R) (P : ι → R) (f : MvPolynomial ι R) :
    (affineShift c P f).coeff 0 = aeval P f := by
  rw [coeff_zero_eq_aeval_zero, aeval_affineShift, smul_zero, add_zero]
/-- The linear coefficient of `affineShift c P f` along variable `i` is `c * (∂_i f)(P)`. -/
theorem coeff_single_one_affineShift (i : ι) (c : R) (P : ι → R) (f : MvPolynomial ι R) :
    (affineShift c P f).coeff (Finsupp.single i 1) = c * aeval P (pderiv i f) := by
  rw [coeff_single_one_eq_aeval_zero_pderiv, ← coeff_zero_eq_aeval_zero, pderiv_affineShift,
    MvPolynomial.coeff_C_mul, coeff_zero_affineShift]
/-- Every coefficient of `affineShift c P f` at multi-index `ω` is divisible by `c ^ |ω|`. -/
theorem pow_sum_dvd_coeff_affineShift (c : R) (P : ι → R) (f : MvPolynomial ι R) (ω : ι →₀ ℕ) :
    c ^ (ω.sum fun _ k ↦ k) ∣ (affineShift c P f).coeff ω := by
  classical
  induction f using MvPolynomial.induction_on generalizing ω with
  | C a => rw [affineShift_C, MvPolynomial.coeff_C]; split_ifs with hω <;> [subst hω; skip] <;> simp
  | add p q hp hq => rw [affineShift_add]; exact dvd_add (hp ω) (hq ω)
  | mul_X p j hp =>
    rw [show (affineShift c P (p * X j)).coeff ω =
        (C (P j) * affineShift c P p).coeff ω + (C c * (affineShift c P p * X j)).coeff ω by
      rw [affineShift_mul, affineShift_X, show affineShift c P p * (C (P j) + C c * X j) =
        C (P j) * affineShift c P p + C c * (affineShift c P p * X j) by ring]; rfl,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    refine dvd_add (dvd_mul_of_dvd_right (hp ω) (P j)) ?_
    by_cases h0 : ω j = 0
    · rw [MvPolynomial.coeff_mul_X']; simp [h0]
    · let ω' := ω - Finsupp.single j 1
      have hω : ω' + Finsupp.single j 1 = ω := Finsupp.ext fun k ↦ by
        simp only [ω', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hkj <;> [subst hkj; skip] <;> omega
      rw [show (ω.sum fun _ k ↦ k) = (ω'.sum fun _ k ↦ k) + 1 by
        rw [← hω, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp,
        pow_succ', ← hω, MvPolynomial.coeff_mul_X]
      exact mul_dvd_mul_left c (hp ω')
/-- A separated point `(x, y)` is critical for `f ⊕ g` iff `x` and `y` are critical. -/
theorem isCriticalPoint_thomSebastiani_iff {κ : Type*}
    (f : MvPolynomial ι R) (g : MvPolynomial κ R) (x : ι → R) (y : κ → R) :
    IsCriticalPoint (thomSebastiani f g) (Sum.elim x y) ↔
      IsCriticalPoint f x ∧ IsCriticalPoint g y := by
  simp only [isCriticalPoint_def, Sum.forall, pderiv_inl_thomSebastiani,
    pderiv_inr_thomSebastiani, MvPolynomial.aeval_rename]; rfl

end AffineShiftAPI

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*}

/-- The additive valuation of `π ^ k` for an irreducible element `π : 𝒪[K]` is `k`. -/
theorem addVal_pow_irreducible {π : 𝒪[K]} (hπ : Irreducible π) (k : ℕ) :
    addVal 𝒪[K] (π ^ k) = (k : ℕ∞) := by
  rw [addVal_pow, addVal_uniformizer hπ, nsmul_eq_mul, mul_one]
/-- Divisibility by `π ^ k` is equivalent to having additive valuation at least `k`. -/
theorem pow_irreducible_dvd_iff_le_addVal {π : 𝒪[K]} (hπ : Irreducible π) (k : ℕ) (a : 𝒪[K]) :
    π ^ k ∣ a ↔ (k : ℕ∞) ≤ addVal 𝒪[K] a := by
  rw [← addVal_le_iff_dvd, addVal_pow_irreducible hπ]
/-- `minCoeffVal f` is `⊤` if and only if `f = 0`. -/
theorem minCoeffVal_eq_top_iff (f : MvPolynomial ι 𝒪[K]) : minCoeffVal f = ⊤ ↔ f = 0 := by
  rw [minCoeffVal_def, Finset.inf_eq_top_iff]
  refine ⟨fun h ↦ MvPolynomial.ext _ _ fun ω ↦ by_contra fun hne ↦ ?_,
    fun h ω hω ↦ by simp [h] at hω⟩
  have hmem : ω ∈ f.support := MvPolynomial.mem_support_iff.mpr (by simpa using hne)
  exact MvPolynomial.mem_support_iff.mp hmem (addVal_eq_top_iff.mp (h ω hmem))
/-- `minCoeffVal f` is a lower bound for the valuation of every coefficient of `f`. -/
theorem minCoeffVal_le_addVal_coeff (f : MvPolynomial ι 𝒪[K]) (ω : ι →₀ ℕ) :
    minCoeffVal f ≤ addVal 𝒪[K] (f.coeff ω) := by
  by_cases hmem : ω ∈ f.support
  · rw [minCoeffVal_def]; exact Finset.inf_le hmem
  · rw [MvPolynomial.notMem_support_iff.mp hmem, addVal_zero]; exact le_top
/-- `(e : ℕ∞) ≤ minCoeffVal f` iff `π ^ e` divides every coefficient of `f`. -/
theorem le_minCoeffVal_iff_pow_dvd {π : 𝒪[K]} (hπ : Irreducible π) (e : ℕ)
    (f : MvPolynomial ι 𝒪[K]) : (e : ℕ∞) ≤ minCoeffVal f ↔ ∀ ω, π ^ e ∣ f.coeff ω := by
  rw [minCoeffVal_def, Finset.le_inf_iff]
  refine ⟨fun h ω ↦ ?_, fun h ω _ ↦ (pow_irreducible_dvd_iff_le_addVal hπ e _).mp (h ω)⟩
  by_cases hmem : ω ∈ f.support
  · exact (pow_irreducible_dvd_iff_le_addVal hπ e _).mpr (h ω hmem)
  · rw [MvPolynomial.notMem_support_iff.mp hmem]; exact dvd_zero _
/-- Multiplying a polynomial by `C (π ^ e)` shifts `minCoeffVal` by `e`. -/
theorem minCoeffVal_C_pow_mul {π : 𝒪[K]} (hπ : Irreducible π) (e : ℕ) (f : MvPolynomial ι 𝒪[K]) :
    minCoeffVal (C (π ^ e) * f) = (e : ℕ∞) + minCoeffVal f := by
  have hsupp : (C (π ^ e) * f).support = f.support := Finset.ext fun ω ↦ by
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero,
      pow_ne_zero e hπ.ne_zero, false_or]
  rw [minCoeffVal_def, minCoeffVal_def, hsupp]
  refine le_antisymm ?_ (Finset.le_inf fun ω hω ↦ by
    rw [MvPolynomial.coeff_C_mul, addVal_mul, addVal_pow_irreducible hπ]
    exact add_le_add le_rfl (Finset.inf_le hω))
  by_cases hne : f.support.Nonempty
  · obtain ⟨ω, hω, hmin⟩ := Finset.exists_mem_eq_inf f.support hne fun ω ↦ addVal 𝒪[K] (f.coeff ω)
    exact hmin ▸ (Finset.inf_le hω).trans_eq
      (by rw [MvPolynomial.coeff_C_mul, addVal_mul, addVal_pow_irreducible hπ])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
private theorem addVal_add_eq_left_of_lt {a b : 𝒪[K]}
    (h : addVal 𝒪[K] a < addVal 𝒪[K] b) : addVal 𝒪[K] (a + b) = addVal 𝒪[K] a := by
  have hneg : addVal 𝒪[K] (-b) = addVal 𝒪[K] b := by
    rw [show -b = (-1 : 𝒪[K]) * b by ring, addVal_mul,
      (addVal_eq_zero_iff (R := 𝒪[K])).mpr isUnit_one.neg, zero_add]
  refine le_antisymm (by_contra fun hlt ↦ (lt_min (not_le.mp hlt) h).not_ge ?_)
    ((le_min le_rfl h.le).trans addVal_add)
  rw [← hneg]
  conv_rhs => rw [show a = (a + b) + (-b) by ring]
  exact addVal_add

/-- Ultrametric strict triangle inequality for `minCoeffVal`. -/
theorem minCoeffVal_add_eq_left_of_lt {f g : MvPolynomial ι 𝒪[K]}
    (h : minCoeffVal f < minCoeffVal g) : minCoeffVal (f + g) = minCoeffVal f := by
  have hf : f ≠ 0 := fun h0 ↦ not_top_lt (by rwa [h0, (minCoeffVal_eq_top_iff 0).mpr rfl] at h)
  obtain ⟨ω₀, _, hmin⟩ := Finset.exists_mem_eq_inf f.support (MvPolynomial.support_nonempty.mpr hf)
    (fun ω ↦ addVal 𝒪[K] (f.coeff ω))
  rw [← minCoeffVal_def] at hmin
  refine le_antisymm ((minCoeffVal_le_addVal_coeff (f + g) ω₀).trans_eq ?_)
    (minCoeffVal_def (f + g) ▸ Finset.le_inf fun ω _ ↦ (le_min (minCoeffVal_le_addVal_coeff f ω)
      (h.le.trans (minCoeffVal_le_addVal_coeff g ω))).trans addVal_add)
  change addVal 𝒪[K] (f.coeff ω₀ + g.coeff ω₀) = minCoeffVal f
  rw [addVal_add_eq_left_of_lt (hmin ▸ h.trans_le (minCoeffVal_le_addVal_coeff g ω₀)), ← hmin]

/-- A polynomial reduces to `0` modulo `π` iff `1 ≤ minCoeffVal f`. -/
theorem reducePoly_eq_zero_iff_one_le_minCoeffVal (f : MvPolynomial ι 𝒪[K]) :
    reducePoly f = 0 ↔ (1 : ℕ∞) ≤ minCoeffVal f := by
  obtain ⟨π, hπ⟩ := exists_irreducible (R := 𝒪[K])
  rw [reducePoly_def, MvPolynomial.ext_iff, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl,
    le_minCoeffVal_iff_pow_dvd hπ 1]
  refine forall_congr' fun ω ↦ ?_
  rw [MvPolynomial.coeff_map, show (0 : MvPolynomial ι 𝓀[K]).coeff ω = 0 from rfl,
    IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton, pow_one]
/-- A polynomial has nonzero reduction modulo `π` iff `minCoeffVal f = 0`. -/
theorem reducePoly_ne_zero_iff_minCoeffVal_eq_zero (f : MvPolynomial ι 𝒪[K]) :
    reducePoly f ≠ 0 ↔ minCoeffVal f = 0 := by
  rw [ne_eq, reducePoly_eq_zero_iff_one_le_minCoeffVal, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl]
  cases minCoeffVal f with | top => simp | coe n => simp only [Nat.cast_le, Nat.cast_eq_zero]; omega

section StepAndIter

variable {π : 𝒪[K]} {f : MvPolynomial ι 𝒪[K]}

/-- Fundamental factorization `π^{e_P(f)} f_P(x) = f(P + π x)`. -/
theorem C_pow_mul_stepPoly (hπ : Irreducible π) (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) :
    C (π ^ stepExp π f P) * stepPoly π f P = affineShift π P f :=
  stepPoly_def π f P ▸ C_pow_mul_divPowUniformizer π _ _
    ((le_minCoeffVal_iff_pow_dvd hπ _ _).mp (stepExp_def π f P ▸ ENat.natCast_toNat_le_self _))
/-- One-step dilation preserves nonvanishing. -/
theorem stepPoly_ne_zero_of_ne_zero (hπ : Irreducible π) (hf : f ≠ 0) (P : ι → 𝒪[K]) :
    stepPoly π f P ≠ 0 := fun h0 ↦
  affineShift_ne_zero_of_ne_zero hπ.ne_zero P hf (by rw [← C_pow_mul_stepPoly hπ f P, h0, mul_zero])
/-- For `f ≠ 0`, `stepPoly π f P` is primitive (`minCoeffVal = 0`). -/
theorem minCoeffVal_stepPoly_eq_zero (hπ : Irreducible π) (hf : f ≠ 0) (P : ι → 𝒪[K]) :
    minCoeffVal (stepPoly π f P) = 0 := by
  have hfin : minCoeffVal (affineShift π P f) ≠ ⊤ :=
    mt (minCoeffVal_eq_top_iff _).mp (affineShift_ne_zero_of_ne_zero hπ.ne_zero P hf)
  have hval := congrArg minCoeffVal (C_pow_mul_stepPoly hπ f P)
  rw [minCoeffVal_C_pow_mul hπ, stepExp_def, ENat.natCast_toNat hfin] at hval
  simpa [hfin] using hval
/-- For `f ≠ 0`, the reduction of `stepPoly π f P` modulo `π` is nonzero. -/
theorem reducePoly_stepPoly_ne_zero (hπ : Irreducible π) (hf : f ≠ 0) (P : ι → 𝒪[K]) :
    reducePoly (stepPoly π f P) ≠ 0 :=
  (reducePoly_ne_zero_iff_minCoeffVal_eq_zero _).mpr (minCoeffVal_stepPoly_eq_zero hπ hf P)
/-- Iterated factorization `π^{E_{Ps}(f)} f_{Ps}(x) = f(iterPoint π Ps + π^{|Ps|} x)`. -/
theorem C_pow_mul_iterPoly (hπ : Irreducible π) (f : MvPolynomial ι 𝒪[K])
    (Ps : List (ι → 𝒪[K])) :
    C (π ^ iterExpSum π f Ps) * iterPoly π f Ps =
      affineShift (π ^ Ps.length) (iterPoint π Ps) f := by
  induction Ps generalizing f with
  | nil => simp
  | cons P Qs ih =>
    rw [iterExpSum_cons, iterPoly_cons, List.length_cons, iterPoint_cons, pow_add, map_mul,
      mul_assoc, ih (stepPoly π f P), ← affineShift_C_mul, C_pow_mul_stepPoly hπ,
      affineShift_affineShift, pow_succ']
/-- Iterated dilation preserves nonvanishing. -/
theorem iterPoly_ne_zero_of_ne_zero (hπ : Irreducible π) (hf : f ≠ 0) (Ps : List (ι → 𝒪[K])) :
    iterPoly π f Ps ≠ 0 := by
  induction Ps generalizing f with
  | nil => rw [iterPoly_nil]; exact hf
  | cons P Qs ih => rw [iterPoly_cons]; exact ih (stepPoly_ne_zero_of_ne_zero hπ hf P)
/-- For `f ≠ 0` and nonempty `Ps`, `iterPoly π f Ps` is primitive (`minCoeffVal = 0`). -/
theorem minCoeffVal_iterPoly_eq_zero (hπ : Irreducible π) (hf : f ≠ 0) {Ps : List (ι → 𝒪[K])}
    (hPs : Ps ≠ []) : minCoeffVal (iterPoly π f Ps) = 0 := by
  induction Ps generalizing f with
  | nil => exact absurd rfl hPs
  | cons P Qs ih =>
    rw [iterPoly_cons]; cases Qs with
    | nil => rw [iterPoly_nil]; exact minCoeffVal_stepPoly_eq_zero hπ hf P
    | cons Q Rs => exact ih (stepPoly_ne_zero_of_ne_zero hπ hf P) (List.cons_ne_nil _ _)
/-- For `f ≠ 0` and nonempty `Ps`, `iterExpSum` equals the min coeff valuation of the shift. -/
theorem iterExpSum_eq_minCoeffVal_toNat (hπ : Irreducible π) (hf : f ≠ 0) {Ps : List (ι → 𝒪[K])}
    (hPs : Ps ≠ []) :
    (iterExpSum π f Ps : ℕ∞) = minCoeffVal (affineShift (π ^ Ps.length) (iterPoint π Ps) f) := by
  have h := congrArg minCoeffVal (C_pow_mul_iterPoly hπ f Ps)
  rwa [minCoeffVal_C_pow_mul hπ, minCoeffVal_iterPoly_eq_zero hπ hf hPs, add_zero] at h

private theorem residue_aeval_eq_aeval_reducePoly (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) :
    IsLocalRing.residue 𝒪[K] (aeval P f) =
      aeval (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) (reducePoly f) := by
  rw [reducePoly_def]; change IsLocalRing.residue 𝒪[K] (MvPolynomial.eval P f) =
    MvPolynomial.eval₂ (RingHom.id 𝓀[K]) _ (f.map (IsLocalRing.residue 𝒪[K]))
  rw [MvPolynomial.eval₂_map, RingHom.id_comp]
  exact MvPolynomial.hom_eval₂ f (RingHom.id 𝒪[K]) (IsLocalRing.residue 𝒪[K]) P
private theorem one_le_sum_of_ne_zero {ω : ι →₀ ℕ} (hω : ω ≠ 0) : 1 ≤ ω.sum fun _ k ↦ k := by
  obtain ⟨i, hi⟩ : ∃ i, ω i ≠ 0 := by_contra fun h ↦ by push Not at h; exact hω (Finsupp.ext h)
  have := Finset.single_le_sum (f := ω) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  change 1 ≤ ∑ x ∈ ω.support, ω x; omega
private theorem one_le_stepExp_of_aeval_reducePoly_eq_zero (hπ : Irreducible π) (hf : f ≠ 0)
    {P : ι → 𝒪[K]} (hP : aeval (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) (reducePoly f) = 0) :
    1 ≤ stepExp π f P := by
  have h1 : ((1 : ℕ) : ℕ∞) ≤ minCoeffVal (affineShift π P f) := by
    rw [le_minCoeffVal_iff_pow_dvd hπ 1]; intro ω; rw [pow_one]
    by_cases hω : ω = 0
    · subst hω; rw [coeff_zero_affineShift, ← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq,
        ← IsLocalRing.residue_eq_zero_iff, residue_aeval_eq_aeval_reducePoly]; exact hP
    · exact dvd_trans (by simpa [pow_one] using pow_dvd_pow π (one_le_sum_of_ne_zero hω))
        (pow_sum_dvd_coeff_affineShift π P f ω)
  have hfin : minCoeffVal (affineShift π P f) ≠ ⊤ :=
    mt (minCoeffVal_eq_top_iff _).mp (affineShift_ne_zero_of_ne_zero hπ.ne_zero P hf)
  rw [← ENat.natCast_toNat hfin, ← stepExp_def] at h1; exact Nat.cast_le.mp h1

/-- If `f ≠ 0` and `P ∈ singularLiftSet R f Dbar`, then `1 ≤ stepExp π f P`. -/
theorem one_le_stepExp_of_mem_singularLiftSet (hπ : Irreducible π) {R : Set 𝒪[K]} (hf : f ≠ 0)
    {Dbar : Set (ι → 𝓀[K])} {P : ι → 𝒪[K]} (hP : P ∈ singularLiftSet R f Dbar) :
    1 ≤ stepExp π f P :=
  one_le_stepExp_of_aeval_reducePoly_eq_zero hπ hf
    ((isSingularPoint_def _ _).mp (mem_singularLiftSet_iff.mp hP).2.2).1

private theorem eq_single_one_of_sum_eq_one {ω : ι →₀ ℕ} (h : (ω.sum fun _ k ↦ k) = 1) :
    ∃ i : ι, ω = Finsupp.single i 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ω i ≠ 0 := by_contra fun hall ↦ by
    push Not at hall; have h0 : ω = 0 := Finsupp.ext hall; simp [h0] at h
  have hsplit :=
    (Finset.add_sum_erase ω.support (fun j ↦ ω j) (Finsupp.mem_support_iff.mpr hi)).trans h
  have hrest : ∑ j ∈ ω.support.erase i, ω j = 0 := by omega
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp; omega
  · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hji)]
    exact by_contra fun hne' ↦ hne' (Finset.sum_eq_zero_iff.mp hrest j
      (Finset.mem_erase.mpr ⟨hji, Finsupp.mem_support_iff.mpr hne'⟩))

/-- If `P` reduces to a singular point of `f̄` and `f_P` has a singular point mod `π`, `e ≥ 2`. -/
theorem two_le_stepExp_of_next_singular (hπ : Irreducible π) (hf : f ≠ 0) {P : ι → 𝒪[K]}
    (hP : IsSingularPoint (reducePoly f) (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)))
    (hQ : ∃ Q : ι → 𝓀[K], IsSingularPoint (reducePoly (stepPoly π f P)) Q) :
    2 ≤ stepExp π f P := by
  classical
  rw [isSingularPoint_def, isCriticalPoint_def] at hP
  have h1 := one_le_stepExp_of_aeval_reducePoly_eq_zero hπ hf hP.1
  by_contra hlt; have heq : stepExp π f P = 1 := by omega
  have hsq : ∀ ω : ι →₀ ℕ, ω ≠ 0 → π ^ 2 ∣ (affineShift π P f).coeff ω := fun ω hω ↦ by
    have hpos := one_le_sum_of_ne_zero hω
    by_cases hge2 : 2 ≤ ω.sum fun _ k ↦ k
    · exact (pow_dvd_pow π hge2).trans (pow_sum_dvd_coeff_affineShift π P f ω)
    · obtain ⟨i, rfl⟩ := eq_single_one_of_sum_eq_one
        (le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hge2)) hpos)
      rw [coeff_single_one_affineShift, sq]; refine mul_dvd_mul_left π ?_
      rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff,
        residue_aeval_eq_aeval_reducePoly, reducePoly_def, ← MvPolynomial.pderiv_map,
        ← reducePoly_def]; exact hP.2 i
  have hconst : reducePoly (stepPoly π f P) = C ((reducePoly (stepPoly π f P)).coeff 0) :=
    MvPolynomial.ext _ _ fun ω ↦ by
      by_cases hω : ω = 0
      · subst hω; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hω),
          reducePoly_def, MvPolynomial.coeff_map, IsLocalRing.residue_eq_zero_iff,
          hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
        have hmul := congrArg (fun p ↦ p.coeff ω) (C_pow_mul_stepPoly hπ f P)
        rw [heq, pow_one, MvPolynomial.coeff_C_mul] at hmul
        obtain ⟨c, hc⟩ := hsq ω hω; rw [← hmul, sq, mul_assoc] at hc
        exact ⟨c, mul_left_cancel₀ hπ.ne_zero hc⟩
  obtain ⟨Q, hQ⟩ := hQ; rw [isSingularPoint_def, hconst, MvPolynomial.aeval_C] at hQ
  exact reducePoly_stepPoly_ne_zero hπ hf P
    (by rw [hconst, show (reducePoly (stepPoly π f P)).coeff 0 = 0 from hQ.1, map_zero])

/-- Along any prefix `Ps` of `Ps ++ [Q] ∈ I_{k+1}`, `2 * Ps.length ≤ iterExpSum π f Ps`. -/
theorem two_mul_le_iterExpSum_of_mem_iterSingularSet (hπ : Irreducible π) {R : Set 𝒪[K]}
    (hf : f ≠ 0) {Dbar : Set (ι → 𝓀[K])} {k : ℕ} {Ps : List (ι → 𝒪[K])} {Q : ι → 𝒪[K]}
    (hmem : Ps ++ [Q] ∈ iterSingularSet π R f Dbar (k + 1)) :
    2 * Ps.length ≤ iterExpSum π f Ps := by
  induction k generalizing Ps Q with
  | zero =>
    have hlen : Ps.length = 0 := by simpa using length_eq_of_mem_iterSingularSet hmem
    simp [List.length_eq_zero_iff.mp hlen]
  | succ m ih =>
    rw [iterSingularSet_succ_succ] at hmem; rcases hmem with ⟨Ps', hPs', Q', hQ', heq⟩
    obtain ⟨rfl, _⟩ := List.append_inj heq (by simpa using congrArg List.length heq)
    cases m with
    | zero =>
      rw [iterSingularSet_one] at hPs'; rcases hPs' with ⟨P, hP, rfl⟩
      rw [iterPoly_cons, iterPoly_nil] at hQ'
      simpa using two_le_stepExp_of_next_singular hπ hf (mem_singularLiftSet_iff.mp hP).2.2
        ⟨_, (mem_singularLiftSet_iff.mp hQ').2.2⟩
    | succ j =>
      rw [iterSingularSet_succ_succ] at hPs'; rcases hPs' with ⟨Rs, hRs, P, hP, rfl⟩
      have hih := ih (by rw [iterSingularSet_succ_succ]; exact ⟨Rs, hRs, P, hP, rfl⟩)
      rw [iterPoly_append_singleton] at hQ'
      have h2 := two_le_stepExp_of_next_singular hπ (iterPoly_ne_zero_of_ne_zero hπ hf Rs)
        (mem_singularLiftSet_iff.mp hP).2.2 ⟨_, (mem_singularLiftSet_iff.mp hQ').2.2⟩
      rw [iterExpSum_append_singleton, List.length_append, List.length_singleton]; omega

end StepAndIter

/-! ### Part 2: Zuniga-Galindo Proposition and Corollary -/

private theorem mem_integer_iff_val_le_one (x : K) : x ∈ 𝒪[K] ↔ valuation K x ≤ 1 := by
  rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one,
    ← map_one (TauCeti.normalizedAbsoluteValue K),
    TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff, map_one]
private theorem isUnit_iff_valuation_eq_one (x : 𝒪[K]) : IsUnit x ↔ valuation K (x : K) = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (TauCeti.normalizedAbsoluteValue_eq_one_iff ((u : 𝒪[K]) : K)).mp
      (TauCeti.normalizedAbsoluteValue_coe_unit u), fun hv ↦ ?_⟩
  have hx0 : (x : K) ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, map_zero] at hv)
  exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, by rw [mem_integer_iff_val_le_one, map_inv₀, hv,
    inv_one]⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
private theorem valuation_lt_one_iff_not_isUnit (x : 𝒪[K]) :
    valuation K (x : K) < 1 ↔ ¬ IsUnit x := by
  rw [isUnit_iff_valuation_eq_one]
  exact ⟨ne_of_lt, lt_of_le_of_ne ((mem_integer_iff_val_le_one _).mp x.2)⟩
private theorem addVal_le_iff_valuation_pow_le {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ)
    (a : 𝒪[K]) : addVal 𝒪[K] a ≤ (n : ℕ∞) ↔ valuation K (π : K) ^ n ≤ valuation K (a : K) := by
  have hπpos : (0 : ValueGroupWithZero K) < valuation K (π : K) :=
    pos_iff_ne_zero.mpr (by rw [ne_eq, map_eq_zero]; exact fun h ↦ hπ.ne_zero (Subtype.ext h))
  have hπlt : valuation K (π : K) < 1 := (valuation_lt_one_iff_not_isUnit π).mpr hπ.not_isUnit
  by_cases ha : a = 0
  · subst ha; rw [addVal_zero, ZeroMemClass.coe_zero, map_zero]
    exact ⟨fun h ↦ absurd (top_unique h) (ENat.natCast_ne_top n),
      fun h ↦ absurd h (not_le_of_gt (pow_pos hπpos n))⟩
  · obtain ⟨m, u, rfl⟩ := eq_unit_mul_pow_irreducible ha hπ
    rw [addVal_def' u hπ m, Nat.cast_le,
      show valuation K (((u : 𝒪[K]) * π ^ m : 𝒪[K]) : K) = valuation K (π : K) ^ m by
        simp [(isUnit_iff_valuation_eq_one (u : 𝒪[K])).mp u.isUnit],
      pow_le_pow_iff_right_of_lt_one₀ hπpos hπlt]
private theorem continuous_eval_coe (g : MvPolynomial ι 𝒪[K]) :
    Continuous (fun P : ι → 𝒪[K] ↦ ((aeval P g : 𝒪[K]) : K)) := by
  induction g using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.aeval_C] using (continuous_const : Continuous fun _ : ι → 𝒪[K] ↦ _)
  | add p q hp hq => convert hp.add hq using 1; ext P; simp
  | mul_X p i hp =>
    convert hp.mul (continuous_subtype_val.comp (continuous_apply i)) using 1; ext P; simp
open WithZeroTopology in
private theorem isOpen_addVal_aeval_le (g : MvPolynomial ι 𝒪[K]) (n : ℕ) :
    IsOpen {P : ι → 𝒪[K] | addVal 𝒪[K] (aeval P g) ≤ n} := by
  obtain ⟨π, hπ⟩ := exists_irreducible (R := 𝒪[K])
  rw [show {P : ι → 𝒪[K] | addVal 𝒪[K] (aeval P g) ≤ n} =
      (fun P : ι → 𝒪[K] ↦ valuation K ((aeval P g : 𝒪[K]) : K)) ⁻¹'
        Set.Ici (valuation K (π : K) ^ n) from
      Set.ext fun P ↦ addVal_le_iff_valuation_pow_le hπ n (aeval P g)]
  have hγ : valuation K (π : K) ^ n ≠ 0 :=
    pow_ne_zero n (by rw [ne_eq, map_eq_zero]; exact fun h ↦ hπ.ne_zero (Subtype.ext h))
  exact (WithZeroTopology.isOpen_iff.mpr (Or.inl fun h0 ↦ hγ (le_antisymm h0 zero_le))).preimage
    (IsValuativeTopology.continuous_valuation.comp (continuous_eval_coe g))
private theorem finset_inf_le_nat_iff {α : Type*} (s : Finset α) (φ : α → ℕ∞) (n : ℕ) :
    s.inf φ ≤ (n : ℕ∞) ↔ ∃ a ∈ s, φ a ≤ (n : ℕ∞) := by
  refine ⟨fun h ↦ by_contra fun hall ↦ ?_, fun ⟨a, ha, hle⟩ ↦ (Finset.inf_le ha).trans hle⟩
  push Not at hall
  exact (show (n : ℕ∞) < s.inf φ by
    by_cases hne : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf s hne φ; exact hmin ▸ hall a ha
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.inf_empty]; exact ENat.natCast_lt_top n
  ).not_ge h
omit [IsNonarchimedeanLocalField K] in
private theorem iSup₂_lt_top_of_compact {D : Set (ι → 𝒪[K])} (hD : IsCompact D)
    (φ : (ι → 𝒪[K]) → ℕ∞) (hopen : ∀ n : ℕ, IsOpen {P | φ P ≤ (n : ℕ∞)})
    (hfin : ∀ P ∈ D, φ P ≠ ⊤) : (⨆ P ∈ D, φ P) < ⊤ := by
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover _ hopen fun P hP ↦
    let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hfin P hP); Set.mem_iUnion.mpr ⟨n, by simp [← hn]⟩
  exact (iSup₂_le fun P hP ↦ let ⟨n, hn, hPn⟩ := Set.mem_iUnion₂.mp (ht hP)
    hPn.trans (Nat.cast_le.mpr (Finset.le_sup (f := id) hn))).trans_lt (ENat.natCast_lt_top _)

open WithZeroTopology in
/-- The integral preimage `preimageResidueInt K Dbar ⊆ 𝒪[K]^ι` is compact for finite `ι`. -/
theorem isCompact_preimageResidueInt [Finite ι] (Dbar : Set (ι → 𝓀[K])) :
    IsCompact (preimageResidueInt K Dbar) := by
  have hfiber : ∀ r : 𝓀[K], IsClosed {y : 𝒪[K] | IsLocalRing.residue 𝒪[K] y = r} := fun r ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    rw [show {y : 𝒪[K] | IsLocalRing.residue 𝒪[K] y = IsLocalRing.residue 𝒪[K] a} =
        (fun y : 𝒪[K] ↦ valuation K ((y : K) - (a : K))) ⁻¹' Set.Iio 1 from Set.ext fun y ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, ← valuation_lt_one_iff_not_isUnit]; rfl]
    exact (WithZeroTopology.isClosed_iff.mpr (Or.inl (Set.mem_Iio.mpr zero_lt_one))).preimage
      (IsValuativeTopology.continuous_valuation.comp (continuous_subtype_val.sub continuous_const))
  rw [show preimageResidueInt K Dbar = ⋃ r ∈ Dbar, ⋂ i : ι, (fun y : ι → 𝒪[K] ↦ y i) ⁻¹'
      {z : 𝒪[K] | IsLocalRing.residue 𝒪[K] z = r i} from Set.ext fun y ↦ by
    simp only [mem_preimageResidueInt_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, h, fun _ ↦ rfl⟩, fun ⟨r, hr, hreq⟩ ↦ funext hreq ▸ hr⟩]
  exact (Set.toFinite Dbar |>.isClosed_biUnion fun r _ ↦
    isClosed_iInter fun i ↦ (hfiber (r i)).preimage (continuous_apply i)).isCompact

/-- Zuniga-Galindo Proposition: if `f` has no singular points in compact `D`, `C(f, D) < ∞`. -/
theorem supSingIndex_lt_top [Fintype ι] {D : Set (ι → 𝒪[K])} (hD : IsCompact D)
    (f : MvPolynomial ι 𝒪[K]) (hns : ∀ P ∈ D, ¬ IsSingularPoint f P) : supSingIndex f D < ⊤ := by
  rw [supSingIndex_def]
  refine iSup₂_lt_top_of_compact hD (singIndex f) (fun n ↦ ?_) (fun P hP htop ↦ hns P hP ?_)
  · rw [show {P | singIndex f P ≤ (n : ℕ∞)} = {P | addVal 𝒪[K] (aeval P f) ≤ n} ∪
        ⋃ i : ι, {P | addVal 𝒪[K] (aeval P (pderiv i f)) ≤ n} from Set.ext fun P ↦ by
      simp only [singIndex_def, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
        min_le_iff, finset_inf_le_nat_iff, Finset.mem_univ, true_and]]
    exact (isOpen_addVal_aeval_le f n).union
      (isOpen_iUnion fun i ↦ isOpen_addVal_aeval_le (pderiv i f) n)
  · rw [singIndex_def, min_eq_top, Finset.inf_eq_top_iff] at htop
    rw [isSingularPoint_def, isCriticalPoint_def]
    exact ⟨addVal_eq_top_iff.mp htop.1, fun i ↦ addVal_eq_top_iff.mp (htop.2 i (Finset.mem_univ i))⟩

/-- Zuniga-Galindo Corollary: if `f` has no critical points in compact `D`, `c(f, D) < ∞`. -/
theorem supCritIndex_lt_top [Fintype ι] {D : Set (ι → 𝒪[K])} (hD : IsCompact D)
    (f : MvPolynomial ι 𝒪[K]) (hnc : ∀ P ∈ D, ¬ IsCriticalPoint f P) : supCritIndex f D < ⊤ := by
  rw [supCritIndex_def]
  refine iSup₂_lt_top_of_compact hD (critIndex f) (fun n ↦ ?_) (fun P hP htop ↦ hnc P hP ?_)
  · rw [show {P | critIndex f P ≤ (n : ℕ∞)} =
        ⋃ i : ι, {P | addVal 𝒪[K] (aeval P (pderiv i f)) ≤ n} from Set.ext fun P ↦ by
      simp only [critIndex_def, Set.mem_ofPred_eq, Set.mem_iUnion, finset_inf_le_nat_iff,
        Finset.mem_univ, true_and]]
    exact isOpen_iUnion fun i ↦ isOpen_addVal_aeval_le (pderiv i f) n
  · rw [critIndex_def, Finset.inf_eq_top_iff] at htop; rw [isCriticalPoint_def]
    exact fun i ↦ addVal_eq_top_iff.mp (htop i (Finset.mem_univ i))

/-! ### Part 3: Zuniga-Galindo Lemma ZG2 -/

section LemmaZG2AndPerturbation

variable {π : 𝒪[K]} {R : Set 𝒪[K]} {f g F : MvPolynomial ι 𝒪[K]} {Dbar : Set (ι → 𝓀[K])}

private theorem head_mem_preimageResidueInt_of_mem_iterSingularSet {k : ℕ} (hk : 1 ≤ k)
    {Ps : List (ι → 𝒪[K])} (hPs : Ps ∈ iterSingularSet π R f Dbar k) :
    ∃ P₁ Qs, Ps = P₁ :: Qs ∧ P₁ ∈ preimageResidueInt K Dbar := by
  induction k generalizing Ps with
  | zero => omega
  | succ m ih => cases m with
    | zero =>
      rw [iterSingularSet_one] at hPs; rcases hPs with ⟨P, hP, rfl⟩
      exact ⟨P, [], rfl, mem_preimageResidueInt_iff.mpr (mem_singularLiftSet_iff.mp hP).2.1⟩
    | succ j =>
      rw [iterSingularSet_succ_succ] at hPs; rcases hPs with ⟨Rs, hRs, Q, _, rfl⟩
      obtain ⟨P₁, Qs, rfl, hP₁⟩ := ih (Nat.succ_pos j) hRs; exact ⟨P₁, Qs ++ [Q], rfl, hP₁⟩

/-- Every iterated point `iterPoint π Ps` from `I_k(f, D)` (`k ≥ 1`) lies in `D`. -/
theorem iterPoint_mem_preimageResidueInt (hπ : Irreducible π) {k : ℕ} (hk : 1 ≤ k)
    {Ps : List (ι → 𝒪[K])} (hPs : Ps ∈ iterSingularSet π R f Dbar k) :
    iterPoint π Ps ∈ preimageResidueInt K Dbar := by
  obtain ⟨P₁, Qs, rfl, hP₁⟩ := head_mem_preimageResidueInt_of_mem_iterSingularSet hk hPs
  have hπ0 : IsLocalRing.residue 𝒪[K] π = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl
  rw [mem_preimageResidueInt_iff, show (fun i ↦ IsLocalRing.residue 𝒪[K] (iterPoint π (P₁ :: Qs) i))
    = (fun i ↦ IsLocalRing.residue 𝒪[K] (P₁ i)) from funext fun i ↦ by simp [iterPoint_cons, hπ0]]
  exact mem_preimageResidueInt_iff.mp hP₁
/-- If `f` has no singular points in `D` and `I_k(f, D)` (`k ≥ 1`) is nonempty, then `f ≠ 0`. -/
theorem ne_zero_of_no_singular_of_mem_iterSingularSet
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {k : ℕ} (hk : 1 ≤ k) {Ps : List (ι → 𝒪[K])}
    (hPs : Ps ∈ iterSingularSet π R f Dbar k) : f ≠ 0 := by
  rintro rfl; obtain ⟨P₁, _, _, hP₁⟩ := head_mem_preimageResidueInt_of_mem_iterSingularSet hk hPs
  exact hns P₁ hP₁ ((isSingularPoint_def _ _).mpr ⟨by simp, (isCriticalPoint_def _ _).mpr fun _ ↦
    by simp⟩)

/-- Zuniga-Galindo Lemma `ZG2` (i) (additive): `L(f_{Ps}, 0) + k ≤ L(f, iterPoint π Ps)`. -/
theorem singIndex_iterPoly_zero_add_le [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {k : ℕ} (hk : 1 ≤ k) {Ps : List (ι → 𝒪[K])} {Q : ι → 𝒪[K]}
    (hmem : Ps ++ [Q] ∈ iterSingularSet π R f Dbar (k + 1)) :
    singIndex (iterPoly π f Ps) 0 + (k : ℕ∞) ≤ singIndex f (iterPoint π Ps) := by
  have hlen : Ps.length = k := by simpa using length_eq_of_mem_iterSingularSet hmem
  have h2k : 2 * k ≤ iterExpSum π f Ps := hlen ▸ two_mul_le_iterExpSum_of_mem_iterSingularSet hπ
    (ne_zero_of_no_singular_of_mem_iterSingularSet hns (by omega) hmem) hmem
  have hfac := C_pow_mul_iterPoly hπ f Ps; rw [hlen] at hfac
  have hval0 : (iterExpSum π f Ps : ℕ∞) + addVal 𝒪[K] (aeval 0 (iterPoly π f Ps)) =
      addVal 𝒪[K] (aeval (iterPoint π Ps) f) := by
    have hc := congrArg (fun p ↦ addVal 𝒪[K] (p.coeff 0)) hfac
    rwa [MvPolynomial.coeff_C_mul, coeff_zero_affineShift, coeff_zero_eq_aeval_zero,
      addVal_mul, addVal_pow_irreducible hπ] at hc
  have hvali : ∀ i : ι, ((iterExpSum π f Ps - k : ℕ) : ℕ∞) +
      addVal 𝒪[K] (aeval 0 (pderiv i (iterPoly π f Ps))) =
      addVal 𝒪[K] (aeval (iterPoint π Ps) (pderiv i f)) := fun i ↦ by
    have hv := congrArg (fun p ↦ addVal 𝒪[K] (p.coeff (Finsupp.single i 1))) hfac
    rw [MvPolynomial.coeff_C_mul, coeff_single_one_affineShift,
      coeff_single_one_eq_aeval_zero_pderiv, addVal_mul, addVal_mul, addVal_pow_irreducible hπ,
      addVal_pow_irreducible hπ,
      show (iterExpSum π f Ps : ℕ∞) = (k : ℕ∞) + ((iterExpSum π f Ps - k : ℕ) : ℕ∞) by
        rw [← Nat.cast_add]; congr 1; omega, add_assoc] at hv
    exact WithTop.add_left_cancel (ENat.natCast_ne_top k) hv
  rw [singIndex_def, singIndex_def]
  refine le_min ((add_le_add (min_le_left _ _) le_rfl).trans
      ((add_le_add le_rfl (Nat.cast_le.mpr (show k ≤ iterExpSum π f Ps by omega))).trans_eq
        (by rw [add_comm, hval0])))
    (Finset.le_inf fun i _ ↦ (add_le_add ((min_le_right _ _).trans
        (Finset.inf_le (Finset.mem_univ i))) le_rfl).trans
      ((add_le_add le_rfl (Nat.cast_le.mpr (show k ≤ iterExpSum π f Ps - k by omega))).trans_eq
        (by rw [add_comm, hvali i])))
/-- Zuniga-Galindo Lemma `ZG2` (i): `L(f_{Ps}, 0) ≤ L(f, iterPoint π Ps) - k`. -/
theorem singIndex_iterPoly_zero_le [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {k : ℕ} (hk : 1 ≤ k) {Ps : List (ι → 𝒪[K])} {Q : ι → 𝒪[K]}
    (hmem : Ps ++ [Q] ∈ iterSingularSet π R f Dbar (k + 1)) :
    singIndex (iterPoly π f Ps) 0 ≤ singIndex f (iterPoint π Ps) - (k : ℕ∞) := by
  have h := singIndex_iterPoly_zero_add_le hπ hns hk hmem
  cases ha : singIndex (iterPoly π f Ps) 0 with
  | top => rw [ha, top_add] at h; rw [top_unique h]; simp
  | coe a => cases hb : singIndex f (iterPoint π Ps) with
    | top => simp
    | coe b => rw [ha, hb, ← Nat.cast_add] at h; rw [← ENat.natCast_sub]
               exact Nat.cast_le.mpr (Nat.le_sub_of_add_le (Nat.cast_le.mp h))
/-- Zuniga-Galindo Lemma `ZG2` (ii): if `k > C(f, D) + 1`, then `I_k(f, D) = ∅`. -/
theorem iterSingularSet_eq_empty_of_gt [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {k : ℕ} (hk : supSingIndex f (preimageResidueInt K Dbar) + 1 < (k : ℕ∞)) :
    iterSingularSet π R f Dbar k = ∅ := by
  have hk2 : 2 ≤ k := by have : 1 < k := Nat.cast_lt.mp ((le_add_left le_rfl).trans_lt hk); omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [Set.eq_empty_iff_forall_notMem]; intro Qs hQs
  have hQs' := hQs; rw [iterSingularSet_succ_succ] at hQs'
  rcases hQs' with ⟨Ps, hPs, Q, _, rfl⟩
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ supSingIndex f (preimageResidueInt K Dbar) :=
    le_add_self.trans ((singIndex_iterPoly_zero_add_le hπ hns (Nat.succ_pos m) hQs).trans
      (supSingIndex_def f _ ▸ le_biSup (singIndex f)
        (iterPoint_mem_preimageResidueInt hπ (Nat.succ_pos m) hPs)))
  exact hk.not_ge ((show ((m + 2 : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) + 1 by push_cast; ring) ▸
    add_le_add hle le_rfl)
private theorem bddAbove_iterSingularDepth [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P) :
    ∃ C : ℕ, supSingIndex f (preimageResidueInt K Dbar) = (C : ℕ∞) ∧
      ∀ k ∈ {k : ℕ | 1 ≤ k ∧ (iterSingularSet π R f Dbar k).Nonempty}, k ≤ C + 1 := by
  obtain ⟨C, hC⟩ :=
    ENat.ne_top_iff_exists.mp (supSingIndex_lt_top (isCompact_preimageResidueInt Dbar) f hns).ne
  refine ⟨C, hC.symm, fun k hk ↦ by_contra fun hgt ↦ hk.2.ne_empty
    (iterSingularSet_eq_empty_of_gt hπ hns (by rw [← hC]; exact_mod_cast not_le.mp hgt))⟩
/-- The maximum stationary-phase depth satisfies `m(f, D) ≤ C(f, D) + 1`. -/
theorem maxIterDepth_le_supSingIndex_add_one [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P) :
    (maxIterDepth π R f Dbar : ℕ∞) ≤ supSingIndex f (preimageResidueInt K Dbar) + 1 := by
  obtain ⟨C, hC, hbound⟩ := bddAbove_iterSingularDepth hπ (R := R) hns
  rw [hC, maxIterDepth_def]; exact_mod_cast (csSup_le' hbound : sSup _ ≤ C + 1)
/-- Above `maxIterDepth π R f Dbar`, every iterated singular set `I_k(f, D)` is empty. -/
theorem iterSingularSet_eq_empty_of_gt_maxIterDepth [Finite ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {k : ℕ} (hk : maxIterDepth π R f Dbar < k) : iterSingularSet π R f Dbar k = ∅ := by
  have := Fintype.ofFinite ι
  obtain ⟨C, _, hbound⟩ := bddAbove_iterSingularDepth hπ (R := R) hns
  rw [Set.eq_empty_iff_forall_notMem]; intro Ps hPs
  exact hk.not_ge (maxIterDepth_def π R f Dbar ▸ le_csSup ⟨C + 1, hbound⟩ ⟨by omega, ⟨Ps, hPs⟩⟩)

/-! ### Part 4: Perturbation Invariance and Thom--Sebastiani Criticality Bounds -/

/-- Taylor-expansion bound on the accumulated exponent: `E_{Ps}(f) ≤ L(f, iterPoint π Ps) + k`. -/
theorem iterExpSum_le_singIndex_add_length [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {k : ℕ} (hk : 1 ≤ k) {Ps : List (ι → 𝒪[K])}
    (hPs : Ps ∈ iterSingularSet π R f Dbar k) :
    (iterExpSum π f Ps : ℕ∞) ≤ singIndex f (iterPoint π Ps) + (k : ℕ∞) := by
  have hlen := length_eq_of_mem_iterSingularSet hPs
  have hne : Ps ≠ [] := fun h0 ↦ by simp [h0] at hlen; omega
  rw [iterExpSum_eq_minCoeffVal_toNat hπ
    (ne_zero_of_no_singular_of_mem_iterSingularSet hns hk hPs) hne, hlen, singIndex_def]
  rcases le_total (addVal 𝒪[K] (aeval (iterPoint π Ps) f))
      (Finset.univ.inf fun i : ι ↦ addVal 𝒪[K] (aeval (iterPoint π Ps) (pderiv i f))) with h | h
  · rw [min_eq_left h]
    exact (minCoeffVal_le_addVal_coeff _ 0).trans
      (by rw [coeff_zero_affineShift]; exact le_self_add)
  · rw [min_eq_right h]
    by_cases hneι : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨i, _, hmin⟩ := Finset.exists_mem_eq_inf Finset.univ hneι
        (fun i : ι ↦ addVal 𝒪[K] (aeval (iterPoint π Ps) (pderiv i f)))
      exact hmin ▸ (minCoeffVal_le_addVal_coeff _ (Finsupp.single i 1)).trans_eq
        (by rw [coeff_single_one_affineShift, addVal_mul, addVal_pow_irreducible hπ, add_comm])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneι, Finset.inf_empty, top_add]; exact le_top
/-- Under `C(f, D) + m(f, D) < β`, every iterated exponent `iterExpSum π f Ps` is `< β`. -/
theorem iterExpSum_lt_of_pert [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P) {β : ℕ}
    (hβ : supSingIndex f (preimageResidueInt K Dbar) + (maxIterDepth π R f Dbar : ℕ∞) < (β : ℕ∞))
    {k : ℕ} (hk : 1 ≤ k) {Ps : List (ι → 𝒪[K])}
    (hPs : Ps ∈ iterSingularSet π R f Dbar k) : iterExpSum π f Ps < β := by
  have hk_le : k ≤ maxIterDepth π R f Dbar := by_contra fun hgt ↦
    (Set.eq_empty_iff_forall_notMem.mp
      (iterSingularSet_eq_empty_of_gt_maxIterDepth hπ hns (not_le.mp hgt)) Ps) hPs
  exact Nat.cast_lt.mp ((iterExpSum_le_singIndex_add_length hπ hns hk hPs).trans_lt
    ((add_le_add (supSingIndex_def f _ ▸ le_biSup (singIndex f)
      (iterPoint_mem_preimageResidueInt hπ hk hPs)) (Nat.cast_le.mpr hk_le)).trans_lt hβ))
private theorem reducePoly_add_C_pow_mul (hπ : Irreducible π) {e : ℕ} (he : 1 ≤ e)
    (p q : MvPolynomial ι 𝒪[K]) : reducePoly (p + C (π ^ e) * q) = reducePoly p := by
  have hπ0 : IsLocalRing.residue 𝒪[K] π = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl
  rw [reducePoly_add, reducePoly_mul, reducePoly_def (C (π ^ e)), MvPolynomial.map_C, map_pow,
    hπ0, zero_pow (by omega), map_zero, zero_mul, add_zero]
private theorem perturbation_step_eq [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {β : ℕ} (hF : F = f + C (π ^ β) * g)
    (hβ : supSingIndex f (preimageResidueInt K Dbar) + (maxIterDepth π R f Dbar : ℕ∞) < (β : ℕ∞))
    {k : ℕ} (hk : 1 ≤ k) {Ps : List (ι → 𝒪[K])} (hPs : Ps ∈ iterSingularSet π R f Dbar k) :
    iterExpSum π F Ps = iterExpSum π f Ps ∧
      reducePoly (iterPoly π F Ps) = reducePoly (iterPoly π f Ps) := by
  have hne : Ps ≠ [] := fun h0 ↦ by
    have := length_eq_of_mem_iterSingularSet hPs; simp [h0] at this; omega
  have hElt := iterExpSum_lt_of_pert hπ hns hβ hk hPs
  let gk := affineShift (π ^ Ps.length) (iterPoint π Ps) g
  have hFk : affineShift (π ^ Ps.length) (iterPoint π Ps) F =
      affineShift (π ^ Ps.length) (iterPoint π Ps) f + C (π ^ β) * gk := by
    rw [hF, affineShift_add, affineShift_C_mul]
  have hmin_f : minCoeffVal (affineShift (π ^ Ps.length) (iterPoint π Ps) f) =
      (iterExpSum π f Ps : ℕ∞) := (iterExpSum_eq_minCoeffVal_toNat hπ
    (ne_zero_of_no_singular_of_mem_iterSingularSet hns hk hPs) hne).symm
  have hmin_F : minCoeffVal (affineShift (π ^ Ps.length) (iterPoint π Ps) F) =
      (iterExpSum π f Ps : ℕ∞) := by
    rw [hFk, minCoeffVal_add_eq_left_of_lt (by
      rw [hmin_f, minCoeffVal_C_pow_mul hπ]; exact (Nat.cast_lt.mpr hElt).trans_le le_self_add),
      hmin_f]
  have hF_ne : F ≠ 0 := fun h0 ↦ ENat.natCast_ne_top _ (by
    rw [h0, affineShift_zero, (minCoeffVal_eq_top_iff 0).mpr rfl] at hmin_F; exact hmin_F.symm)
  have hEeq : iterExpSum π F Ps = iterExpSum π f Ps :=
    Nat.cast_injective ((iterExpSum_eq_minCoeffVal_toNat hπ hF_ne hne).trans hmin_F)
  refine ⟨hEeq, ?_⟩
  have hfac_F := C_pow_mul_iterPoly hπ F Ps
  rw [hEeq, hFk, ← C_pow_mul_iterPoly hπ f Ps] at hfac_F
  rw [show iterPoly π F Ps = iterPoly π f Ps + C (π ^ (β - iterExpSum π f Ps)) * gk from
    mul_left_cancel₀ (a := C (π ^ iterExpSum π f Ps))
      (by rw [ne_eq, MvPolynomial.C_eq_zero]; exact pow_ne_zero _ hπ.ne_zero)
      (by rw [hfac_F, show π ^ β = π ^ iterExpSum π f Ps * π ^ (β - iterExpSum π f Ps) by
        rw [← pow_add, Nat.add_sub_of_le hElt.le], map_mul, mul_add, mul_assoc])]
  exact reducePoly_add_C_pow_mul hπ (by omega) _ _
/-- Perturbation invariance of the stationary-phase tree for `F = f + π^β g` when
`C(f, D) + m(f, D) < β` (core algebraic engine for Proposition `ezlemma`). -/
theorem perturbation_iter_eq [Fintype ι] (hπ : Irreducible π)
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {β : ℕ} (hF : F = f + C (π ^ β) * g)
    (hβ : supSingIndex f (preimageResidueInt K Dbar) + (maxIterDepth π R f Dbar : ℕ∞) < (β : ℕ∞)) :
    reducePoly F = reducePoly f ∧
    (∀ k, 1 ≤ k → k ≤ maxIterDepth π R f Dbar →
      iterSingularSet π R F Dbar k = iterSingularSet π R f Dbar k) ∧
    (∀ k, 1 ≤ k → k ≤ maxIterDepth π R f Dbar →
      ∀ Ps ∈ iterSingularSet π R f Dbar k,
        iterExpSum π F Ps = iterExpSum π f Ps ∧
        reducePoly (iterPoly π F Ps) = reducePoly (iterPoly π f Ps)) ∧
    iterSingularSet π R F Dbar (maxIterDepth π R f Dbar + 1) = ∅ := by
  have hred : reducePoly F = reducePoly f := hF ▸ reducePoly_add_C_pow_mul hπ
    (by have : 0 < β := Nat.cast_lt.mp (zero_le.trans_lt hβ); omega) f g
  have hset_le : ∀ k, 1 ≤ k → k ≤ maxIterDepth π R f Dbar + 1 →
      iterSingularSet π R F Dbar k = iterSingularSet π R f Dbar k := fun k hk hkle ↦ by
    induction k with
    | zero => omega
    | succ m ih => cases m with
      | zero => rw [iterSingularSet_one, iterSingularSet_one, singularLiftSet_def,
          singularLiftSet_def, hred]
      | succ j =>
        rw [iterSingularSet_succ_succ, iterSingularSet_succ_succ, ih (Nat.succ_pos j) (by omega)]
        ext Qs; simp only [Set.mem_ofPred_eq]
        refine exists_congr fun Ps ↦ and_congr_right fun hPs ↦ ?_
        rw [singularLiftSet_def, singularLiftSet_def,
          (perturbation_step_eq hπ hns hF hβ (Nat.succ_pos j) hPs).2]
  refine ⟨hred, fun k hk hkle ↦ hset_le k hk (by omega),
    fun k hk _ Ps hPs ↦ perturbation_step_eq hπ hns hF hβ hk hPs, ?_⟩
  rw [hset_le (maxIterDepth π R f Dbar + 1) (Nat.succ_pos _) le_rfl]
  exact iterSingularSet_eq_empty_of_gt_maxIterDepth hπ hns (Nat.lt_succ_self _)

end LemmaZG2AndPerturbation

/-- The criticality index of `f ⊕ g` splits as the minimum of the criticality indices. -/
theorem critIndex_thomSebastiani {κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K]) (x : ι → 𝒪[K]) (y : κ → 𝒪[K]) :
    critIndex (thomSebastiani f g) (Sum.elim x y) = min (critIndex f x) (critIndex g y) := by
  rw [critIndex_def, critIndex_def, critIndex_def]
  refine le_antisymm (le_min
      (Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ (Sum.inl i))).trans_eq
        (by simp only [pderiv_inl_thomSebastiani, MvPolynomial.aeval_rename]; rfl))
      (Finset.le_inf fun j _ ↦ (Finset.inf_le (Finset.mem_univ (Sum.inr j))).trans_eq
        (by simp only [pderiv_inr_thomSebastiani, MvPolynomial.aeval_rename]; rfl)))
    (Finset.le_inf fun s _ ↦ by cases s with
      | inl i => exact (min_le_left _ _).trans ((Finset.inf_le (Finset.mem_univ i)).trans_eq
          (by simp only [pderiv_inl_thomSebastiani, MvPolynomial.aeval_rename]; rfl))
      | inr j => exact (min_le_right _ _).trans ((Finset.inf_le (Finset.mem_univ j)).trans_eq
          (by simp only [pderiv_inr_thomSebastiani, MvPolynomial.aeval_rename]; rfl)))
/-- Upper bound `c(f ⊕ g, D₁ × D₂) ≤ c(f, D₁)` on the supremum criticality index. -/
theorem supCritIndex_thomSebastiani_le_left {κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (D₁ : Set (ι → 𝒪[K])) (D₂ : Set (κ → 𝒪[K])) :
    supCritIndex (thomSebastiani f g)
        {z : ι ⊕ κ → 𝒪[K] | (z ∘ Sum.inl) ∈ D₁ ∧ (z ∘ Sum.inr) ∈ D₂} ≤ supCritIndex f D₁ := by
  rw [supCritIndex_def, supCritIndex_def]; refine iSup₂_le fun z hz ↦ ?_
  rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from funext fun s ↦ by cases s <;> rfl,
    critIndex_thomSebastiani]; exact (min_le_left _ _).trans (le_biSup (critIndex f) hz.1)
/-- Upper bound `c(f ⊕ g, D₁ × D₂) ≤ c(g, D₂)` on the supremum criticality index. -/
theorem supCritIndex_thomSebastiani_le_right {κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (D₁ : Set (ι → 𝒪[K])) (D₂ : Set (κ → 𝒪[K])) :
    supCritIndex (thomSebastiani f g)
        {z : ι ⊕ κ → 𝒪[K] | (z ∘ Sum.inl) ∈ D₁ ∧ (z ∘ Sum.inr) ∈ D₂} ≤ supCritIndex g D₂ := by
  rw [supCritIndex_def, supCritIndex_def]; refine iSup₂_le fun z hz ↦ ?_
  rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from funext fun s ↦ by cases s <;> rfl,
    critIndex_thomSebastiani]; exact (min_le_right _ _).trans (le_biSup (critIndex g) hz.2)

end LocalField

end Papers.arxiv_2412_08354
