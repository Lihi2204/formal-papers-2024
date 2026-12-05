module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Nir Lev, Máté
   Matolcsi, "Maximality and completeness of orthogonal exponentials on the cube",
   arXiv:2410.12387v1, https://arxiv.org/abs/2410.12387v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12387.CubeOrthogonality
public import Papers.arxiv_2410_12387.DiscreteCubeSpectra

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spectral Interval Unions with Maximal Incomplete Orthogonal Sets

Formalizes the continuous half of Section 7 (`\label{sec:no-cube}`) of Kolountzakis, Lev, and
Matolcsi, *Maximality and completeness of orthogonal exponentials on the cube* (`arXiv:2410.12387`):
lifting the discrete cube $H_0$, spectrum $\Gamma_0'$, and maximal incomplete orthogonal set
$\Lambda_0'$ in $\mathbb{Z}_N$ ($N = p^2 q^2 r^2$) to a finite union of unit integer-endpoint
intervals $H = \bigcup_{h \in S} [h, h+1) \subset \mathbb{R}$, proving $\Gamma = \frac{1}{N}
\Gamma_0' + \mathbb{Z}$ is a spectrum of $H$, proving $\Lambda = \frac{1}{N} \Lambda_0' +
\mathbb{Z}$ is maximal orthogonal yet incomplete in $L^2(H)$, and instantiating at $(p, q, r) =
(3, 5, 7)$ (`\label{thm:intervals}`).

## Main declarations

* `MeasureTheory.intervalUnionH`: finite union $\bigcup_{h \in S} [h, h + 1) \subset \mathbb{R}$.
* `MeasureTheory.periodicLiftSet`, `MeasureTheory.periodicLiftSetEquiv`: periodic lift
  $\frac{1}{N} S + \mathbb{Z} \subset \mathbb{R}$ and bijection $(S \times \mathbb{Z}) \simeq
  \text{periodicLiftSet } N S$.
* `MeasureTheory.fourierMeasure_intervalUnionH`,
  `MeasureTheory.fourierMeasure_unitCubeIco_one_eq_zero_iff`: product factorization
  (`\label{new-zeros}`) and unit interval Fourier zero set.
* `MeasureTheory.isSpectrumExpSetReal_intervalUnionH_gamma0'`: $\Gamma$ is a spectrum of $H$.
* `MeasureTheory.isMaximalOrthogonalExpSetReal_intervalUnionH_lambda0'`: $\Lambda$ is a maximal
  orthogonal exponential set for $H$.
* `MeasureTheory.not_isSpectrumExpSetReal_intervalUnionH_lambda0'`: $\Lambda$ is incomplete in
  $L^2(H)$.
* `MeasureTheory.exists_isSpectralSetReal_finite_intervals_isMaximalOrthogonal_not_isSpectrum`:
  `\label{thm:intervals}` instantiated at $(p, q, r) = (3, 5, 7)$.

## Source correspondence

* `main.tex` (`arXiv:2410.12387v1`), §7 (`\label{sec:no-cube}`,
  lines 972–1162): `\label{new-zeros}` and `\label{thm:intervals}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2410_12387

namespace MeasureTheory

section ContinuousIntervals

open _root_.Papers.arxiv_2410_12387.ZMod _root_.ZMod

/-- Finite union of unit half-open integer-endpoint intervals `⋃ h ∈ S, [h, h + 1)`. -/
def intervalUnionH (S : Finset ℤ) : Set ℝ := ⋃ h ∈ S, Set.Ico (h : ℝ) (h + 1 : ℝ)

lemma intervalUnionH_def (S : Finset ℤ) :
    intervalUnionH S = ⋃ h ∈ S, Set.Ico (h : ℝ) (h + 1 : ℝ) := rfl

@[simp, grind =] lemma mem_intervalUnionH_iff {S : Finset ℤ} {x : ℝ} :
    x ∈ intervalUnionH S ↔ ∃ h ∈ S, x ∈ Set.Ico (h : ℝ) (h + 1 : ℝ) := by
  simp only [intervalUnionH_def, Set.mem_iUnion, exists_prop]

/-- `intervalUnionH S` is Borel measurable. -/
theorem measurableSet_intervalUnionH (S : Finset ℤ) : MeasurableSet (intervalUnionH S) :=
  Finset.measurableSet_biUnion S fun _ _ ↦ measurableSet_Ico

/-- Unit half-open intervals `[h, h + 1)` with distinct integer left endpoints are disjoint. -/
theorem pairwiseDisjoint_ico_int :
    Pairwise fun h₁ h₂ : ℤ ↦
      Disjoint (Set.Ico (h₁ : ℝ) (h₁ + 1 : ℝ)) (Set.Ico (h₂ : ℝ) (h₂ + 1 : ℝ)) := by
  intro h₁ h₂ hne; rw [Set.disjoint_left]; intro x hx1 hx2
  exact hne ((Int.floor_eq_iff.mpr hx1).symm.trans (Int.floor_eq_iff.mpr hx2))

@[simp] theorem volume_intervalUnionH (S : Finset ℤ) :
    volume (intervalUnionH S) = (S.card : ℝ≥0∞) := by
  rw [intervalUnionH_def, measure_biUnion_finset (fun _ _ _ _ hne ↦ pairwiseDisjoint_ico_int hne)
    (fun _ _ ↦ measurableSet_Ico)]; simp [Real.volume_Ico]

/-- `intervalUnionH S` has finite Lebesgue measure. -/
theorem volume_intervalUnionH_ne_top (S : Finset ℤ) : volume (intervalUnionH S) ≠ ⊤ := by simp

/-- `intervalUnionH S` has positive Lebesgue measure when `S` is nonempty. -/
theorem volume_intervalUnionH_pos {S : Finset ℤ} (hS : S.Nonempty) :
    0 < volume (intervalUnionH S) := by simp [hS.card_pos]

/-- `ℤ`-periodic lift `(1 / N) * S + ℤ ⊂ ℝ` of `S ⊆ ZMod N`. -/
def periodicLiftSet (N : ℕ) (S : Finset (ZMod N)) : Set ℝ :=
  {x : ℝ | ∃ k ∈ S, ∃ n : ℤ, x = (k.val : ℝ) / (N : ℝ) + (n : ℝ)}

lemma periodicLiftSet_def (N : ℕ) (S : Finset (ZMod N)) :
    periodicLiftSet N S =
      {x : ℝ | ∃ k ∈ S, ∃ n : ℤ, x = (k.val : ℝ) / (N : ℝ) + (n : ℝ)} := rfl

@[simp, grind =] lemma mem_periodicLiftSet_iff {N : ℕ} {S : Finset (ZMod N)} {x : ℝ} :
    x ∈ periodicLiftSet N S ↔ ∃ k ∈ S, ∃ n : ℤ, x = (k.val : ℝ) / (N : ℝ) + (n : ℝ) := Iff.rfl

/-- `0 ∈ periodicLiftSet N S` whenever `0 ∈ S`. -/
theorem zero_mem_periodicLiftSet {N : ℕ} {S : Finset (ZMod N)} (h0 : 0 ∈ S) :
    (0 : ℝ) ∈ periodicLiftSet N S := ⟨0, h0, 0, by simp⟩

/-- `ℤ`-periodicity of `periodicLiftSet N S`. -/
theorem add_intCast_mem_periodicLiftSet_iff {N : ℕ} {S : Finset (ZMod N)} {x : ℝ} (m : ℤ) :
    x + (m : ℝ) ∈ periodicLiftSet N S ↔ x ∈ periodicLiftSet N S :=
  ⟨fun ⟨k, hk, n, hn⟩ ↦ ⟨k, hk, n - m, by push_cast; linarith⟩,
   fun ⟨k, hk, n, hn⟩ ↦ ⟨k, hk, n + m, by push_cast; linarith⟩⟩

private lemma periodicLift_injective {N : ℕ} [NeZero N] :
    Function.Injective (fun p : ZMod N × ℤ ↦ (p.1.val : ℝ) / (N : ℝ) + (p.2 : ℝ)) := by
  rintro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ heq
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : (k₁.val : ℝ) + (N : ℝ) * (n₁ : ℝ) = (k₂.val : ℝ) + (N : ℝ) * (n₂ : ℝ) := by
    have := congrArg (· * (N : ℝ)) heq; field_simp [hN] at this; linarith
  have hz : (k₁.val : ℤ) + (N : ℤ) * n₁ = (k₂.val : ℤ) + (N : ℤ) * n₂ := by exact_mod_cast hmul
  have hk1_0 : (0 : ℤ) ≤ k₁.val := Int.natCast_nonneg _
  have hk2_0 : (0 : ℤ) ≤ k₂.val := Int.natCast_nonneg _
  have hk1 : (k₁.val : ℤ) < N := Int.ofNat_lt.mpr (ZMod.val_lt k₁)
  have hk2 : (k₂.val : ℤ) < N := Int.ofNat_lt.mpr (ZMod.val_lt k₂)
  have hn : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with h | rfl | h <;> [exfalso; rfl; exfalso] <;> nlinarith
  subst hn
  have hv : k₁.val = k₂.val := Int.ofNat.inj (add_right_cancel hz)
  exact Prod.ext (by rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, hv]) rfl

/-- Bijection `(S × ℤ) ≃ periodicLiftSet N S`. -/
def periodicLiftSetEquiv (N : ℕ) [NeZero N] (S : Finset (ZMod N)) :
    (S × ℤ) ≃ periodicLiftSet N S :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.1.1.val : ℝ) / (N : ℝ) + (p.2 : ℝ), p.1.1, p.1.2, p.2, rfl⟩)
    ⟨fun p₁ p₂ h ↦ by
      have hi := periodicLift_injective (a₁ := (p₁.1.1, p₁.2)) (a₂ := (p₂.1.1, p₂.2))
        (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (Prod.ext_iff.mp hi).1) (Prod.ext_iff.mp hi).2,
     fun ⟨_, k, hk, n, rfl⟩ ↦ ⟨(⟨k, hk⟩, n), rfl⟩⟩

@[simp] lemma coe_periodicLiftSetEquiv {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (p : S × ℤ) :
    (periodicLiftSetEquiv N S p : ℝ) = (p.1.1.val : ℝ) / (N : ℝ) + (p.2 : ℝ) := rfl

private lemma volume_image_finOneOfReal' (Ω : Set ℝ) : volume (finOneOfReal '' Ω) = volume Ω := by
  have hmap := (finOneOfReal.toMeasurableEquiv.map_apply (μ := volume) (finOneOfReal '' Ω)).symm
  rw [show Measure.map finOneOfReal.toMeasurableEquiv volume = volume from
      finOneOfReal.measurePreserving.map_eq,
    show finOneOfReal.toMeasurableEquiv ⁻¹' (finOneOfReal '' Ω) = Ω by ext t; simp] at hmap
  exact hmap.symm

private lemma unitCubeIco_one_eq_image : unitCubeIco 1 = finOneOfReal '' Set.Ico (0 : ℝ) 1 := by
  ext x; simp only [mem_unitCubeIco_iff, Fin.forall_fin_one, Set.mem_image]
  exact ⟨fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; rfl⟩, fun ⟨t, ht, htx⟩ ↦ htx ▸ ht⟩

private lemma fourierMeasure_image_finOneOfReal (U : Set ℝ) (η : ℝ) :
    fourierMeasure (volume.restrict (finOneOfReal '' U)) (finOneOfReal η) =
      ∫ x in U, Complex.exp (-(2 * Real.pi * Complex.I) * ((η * x : ℝ) : ℂ)) := by
  have hf := finOneOfReal.measurePreserving.restrict_image_emb
    finOneOfReal.toMeasurableEquiv.measurableEmbedding U
  rw [fourierMeasure_def, ← hf.map_eq,
    integral_map hf.measurable.aemeasurable (measurable_expChar _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [expChar_def, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, finOneOfReal_apply, finOneOfReal_apply, RCLike.inner_apply, conj_trivial,
    mul_comm x η]

private lemma integral_Ico_int_shift (h : ℤ) (f : ℝ → ℂ) :
    ∫ x in Set.Ico (h : ℝ) (h + 1 : ℝ), f x = ∫ t in (0 : ℝ)..1, f ((h : ℝ) + t) := by
  have hs := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1) f (h : ℝ)
  rw [add_zero] at hs
  rw [setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (h : ℝ) ≤ h + 1), ← hs]

/-- Product factorization of the Fourier transform of `intervalUnionH S`. -/
theorem fourierMeasure_intervalUnionH (S : Finset ℤ) (η : ℝ) :
    fourierMeasure (volume.restrict (finOneOfReal '' intervalUnionH S)) (finOneOfReal η) =
      (∑ h ∈ S, Complex.exp (-(2 * Real.pi * Complex.I) * ((η * (h : ℝ) : ℝ) : ℂ))) *
        fourierMeasure (volume.restrict (unitCubeIco 1)) (finOneOfReal η) := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((η * x : ℝ) : ℂ))
  have hg_int : ∀ s : Set ℝ, volume s < ⊤ → IntegrableOn g s volume := fun s hs ↦ by
    have : IsFiniteMeasure (volume.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((η * x : ℝ) : ℂ) =
      ((-(2 * Real.pi * (η * x)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [fourierMeasure_image_finOneOfReal, intervalUnionH_def,
    integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ico)
      (fun _ _ _ _ hne ↦ pairwiseDisjoint_ico_int hne)
      (fun h _ ↦ hg_int _ (by simp [Real.volume_Ico])),
    unitCubeIco_one_eq_image, fourierMeasure_image_finOneOfReal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [integral_Ico_int_shift h g, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [g]; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Zero set of the Fourier transform of `unitCubeIco 1`: vanishes iff `η ∈ ℤ \ {0}`. -/
theorem fourierMeasure_unitCubeIco_one_eq_zero_iff (η : ℝ) :
    fourierMeasure (volume.restrict (unitCubeIco 1)) (finOneOfReal η) = 0 ↔
      ∃ k : ℤ, k ≠ 0 ∧ η = (k : ℝ) := by
  rw [unitCubeIco_one_eq_image, fourierMeasure_image_finOneOfReal,
    setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hη : η = 0
  · subst hη; norm_num; exact fun k hk h ↦ hk (by exact_mod_cast h.symm)
  · let c : ℂ := -(2 * Real.pi * η : ℝ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hη))) Complex.I_ne_zero
    have hint : (∫ x in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * Complex.I) * ((η * x : ℝ) : ℂ))) =
        (Complex.exp c - 1) / c := by
      have heq : (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((η * x : ℝ) : ℂ))) =
          fun x : ℝ ↦ Complex.exp (c * x) := funext fun x ↦ by
        congr 1; dsimp only [c]; push_cast; ring
      rw [heq, _root_.integral_exp_mul_complex hc]; simp
    rw [hint, div_eq_zero_iff, or_iff_left hc, sub_eq_zero, Complex.exp_eq_one_iff]
    have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    constructor
    · rintro ⟨k, hk⟩
      have hmul_eq : (-(η : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp only [c] at hk; rw [← hk]; push_cast; ring
      have hdiv := mul_right_cancel₀ hpi hmul_eq
      have hre := Complex.ofReal_injective (by simpa using hdiv : ((-η : ℝ) : ℂ) = ((k : ℝ) : ℂ))
      refine ⟨-k, fun hk0 ↦ hη ?_, by push_cast; linarith⟩
      rw [neg_eq_zero.mp hk0, Int.cast_zero] at hre; exact neg_eq_zero.mp hre
    · rintro ⟨k, _, rfl⟩; refine ⟨-k, ?_⟩; dsimp only [c]; push_cast; ring

private lemma exp_phiH0IntSet_eq_star_stdAddChar {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (k : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) (n : ℤ) (h : ℤ) :
    Complex.exp (-(2 * Real.pi * Complex.I) *
        ((((k.val : ℝ) / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ) + (n : ℝ)) * (h : ℝ) : ℝ) : ℂ)) =
      star (stdAddChar ((h : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) * k)) := by
  let N := p ^ 2 * q ^ 2 * r ^ 2
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN_eq : (N : ℂ) = (p : ℂ) ^ 2 * (q : ℂ) ^ 2 * (r : ℂ) ^ 2 := by
    dsimp [N]; push_cast; ring
  have hchar : stdAddChar ((h : ZMod N) * k) =
      Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) * (k.val : ℂ) / (N : ℂ))) := by
    rw [show (h : ZMod N) * k = ((h * (k.val : ℤ) : ℤ) : ZMod N) by simp, ZMod.stdAddChar_coe]
    push_cast
    congr 1; ring
  rw [hchar, Complex.star_def, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_intCast]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-n * h, ?_⟩; push_cast; rw [← hN_eq]; field_simp [hN0]; ring

private lemma sum_phiH0IntSet_eq_phiH0 {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r)
    (k : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) (n : ℤ) (ξ : ℝ) :
    (∑ h ∈ phiH0IntSet p q r, Complex.exp (-(2 * Real.pi * Complex.I) *
        (((ξ + (k.val : ℝ) / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ) + (n : ℝ)) *
          (h : ℝ) : ℝ) : ℂ))) =
      ∑ x ∈ phiH0 p q r, star (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2) k x) *
        Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * (x.val : ℝ))) := by
  let eqv := phiH0IntSetEquivPhiH0 hp_odd hpq hqr hcop_pq hcop_pr hcop_qr
  rw [← Finset.sum_coe_sort (phiH0IntSet p q r)]
  refine (Fintype.sum_equiv eqv _
    (fun x ↦ star (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2) k x.1) *
      Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * (x.1.val : ℝ))))
    fun h ↦ ?_).trans (Finset.sum_coe_sort (phiH0 p q r)
      (fun x ↦ star (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2) k x) *
        Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * (x.val : ℝ)))))
  have hm := mem_Ico_of_mem_phiH0IntSet hp_odd hpq hqr h.2
  have hval : ((h.1 : ZMod (p ^ 2 * q ^ 2 * r ^ 2)).val : ℝ) = (h.1 : ℝ) := by
    obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le hm.1
    have hvn : (h.1 : ZMod (p ^ 2 * q ^ 2 * r ^ 2)).val = m := by
      rw [hm_eq, Int.cast_natCast, ZMod.val_natCast_of_lt (Int.ofNat_lt.mp (hm_eq ▸ hm.2))]
    rw [hvn, hm_eq, Int.cast_natCast]
  rw [stdAddCharEquiv_apply, stdAddCharHom_apply, coe_phiH0IntSetEquivPhiH0, hval,
    show -(2 * (Real.pi : ℂ) * Complex.I) *
      (((ξ + (k.val : ℝ) / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ) + (n : ℝ)) *
        (h.1 : ℝ) : ℝ) : ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I) *
        ((((k.val : ℝ) / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ) + (n : ℝ)) *
          (h.1 : ℝ) : ℝ) : ℂ) +
      -(2 * (Real.pi : ℂ) * Complex.I) * ((ξ * (h.1 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_phiH0IntSet_eq_star_stdAddChar]
  congr 1; push_cast; rfl

/-- The periodic lift `periodicLiftSet N gamma0'` is a spectrum of
`intervalUnionH (phiH0IntSet p q r)`. -/
theorem isSpectrumExpSetReal_intervalUnionH_gamma0' {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r) :
    IsSpectrumExpSetReal (intervalUnionH (phiH0IntSet p q r))
      (periodicLiftSet (p ^ 2 * q ^ 2 * r ^ 2) (gamma0' p q r hcop_pq hcop_pr hcop_qr)) := by
  let N := p ^ 2 * q ^ 2 * r ^ 2
  let S := phiH0IntSet p q r
  let H := intervalUnionH S
  let G0 := gamma0' p q r hcop_pq hcop_pr hcop_qr
  let Γ := periodicLiftSet N G0
  rw [isSpectrumExpSetReal_iff_spectralSum_eq_one]
  refine ⟨measurableSet_intervalUnionH S, volume_intervalUnionH_pos nonempty_phiH0IntSet,
    (volume_intervalUnionH_ne_top S).lt_top, fun ξ ↦ ?_⟩
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr nonempty_phiH0IntSet.card_pos
  have hinv_real : ((volume (finOneOfReal '' H))⁻¹).toReal = (S.card : ℝ)⁻¹ := by
    rw [volume_image_finOneOfReal', volume_intervalUnionH,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [spectralSum_def]
  let e : (G0 × ℤ) ≃ (finOneOfReal '' Γ) :=
    (periodicLiftSetEquiv N G0).trans (Equiv.Set.image finOneOfReal Γ finOneOfReal.injective)
  rw [← e.tsum_eq]
  let f : ZMod N → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (ξ * (x.val : ℝ)))
  let C : ZMod N → ℂ := fun k ↦ ∑ x ∈ phiH0 p q r, star (stdAddCharEquiv N k x) * f x
  have hterm : ∀ p₀ : G0 × ℤ,
      ‖fourierMeasure ((volume (finOneOfReal '' H))⁻¹ • volume.restrict (finOneOfReal '' H))
          (finOneOfReal ξ + (e p₀).1)‖ ^ 2 =
        ((S.card : ℝ)⁻¹ ^ 2 * ‖C p₀.1.1‖ ^ 2) *
          ‖fourierMeasure (volume.restrict (unitCubeIco 1))
            (finOneOfReal (ξ + (p₀.1.1.val : ℝ) / (N : ℝ)) +
              zLatticeVec (fun _ ↦ p₀.2))‖ ^ 2 := fun ⟨⟨k, hk⟩, n⟩ ↦ by
    have harg : finOneOfReal ξ + (e (⟨k, hk⟩, n)).1 =
        finOneOfReal (ξ + (k.val : ℝ) / (N : ℝ) + (n : ℝ)) := by ext i; simp [e]; ring
    have harg2 : finOneOfReal (ξ + (k.val : ℝ) / (N : ℝ) + (n : ℝ)) =
        finOneOfReal (ξ + (k.val : ℝ) / (N : ℝ)) + zLatticeVec (fun _ ↦ n) := by
      ext i; simp [add_assoc]
    dsimp only
    rw [harg, fourierMeasure_smul, hinv_real, fourierMeasure_intervalUnionH,
      sum_phiH0IntSet_eq_phiH0 hp_odd hpq hqr hcop_pq hcop_pr hcop_qr k n ξ, harg2,
      norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
    change _ = (S.card : ℝ)⁻¹ ^ 2 * ‖C k‖ ^ 2 * _
    ring
  rw [tsum_congr hterm]
  have hparseval_1d : ∀ k : G0,
      (∑' n : ℤ, ‖fourierMeasure (volume.restrict (unitCubeIco 1))
        (finOneOfReal (ξ + (k.1.val : ℝ) / (N : ℝ)) + zLatticeVec (fun _ ↦ n))‖ ^ 2) = 1 :=
      fun k ↦ by
    have : IsProbabilityMeasure (volume.restrict (unitCubeIco 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]⟩
    have hQ := (isSpectralPair_iff_spectralSum_eq_one _ _).mp
      (isSpectralPair_restrict_unitCubeIco 1) (finOneOfReal (ξ + (k.1.val : ℝ) / (N : ℝ)))
    rw [spectralSum_def] at hQ
    let e1 : ℤ ≃ Set.range (zLatticeVec (d := 1)) := Equiv.ofBijective
      (fun n ↦ ⟨zLatticeVec (fun _ ↦ n), ⟨fun _ ↦ n, rfl⟩⟩)
      ⟨fun _ _ h ↦ by simpa using congrArg (fun x : Set.range (zLatticeVec (d := 1)) ↦ x.1 0) h,
       fun ⟨_, c, rfl⟩ ↦ ⟨c 0, Subtype.ext (by ext i; fin_cases i; rfl)⟩⟩
    rwa [← e1.tsum_eq] at hQ
  have hG0_sum : ∑ k : G0, (S.card : ℝ)⁻¹ ^ 2 * ‖C k.1‖ ^ 2 = 1 := by
    have hpar := (isFiniteGroupSpectrum_gamma0' p q r hcop_pq hcop_pr
      hcop_qr).sum_norm_sum_star_mul_sq_eq (nonempty_phiH0 p q r) f
    have hmap_sum : ∑ k : G0, ‖C k.1‖ ^ 2 =
        ∑ χ ∈ G0.map (stdAddCharEquiv N).toEquiv.toEmbedding,
          ‖∑ x ∈ phiH0 p q r, star (χ x) * f x‖ ^ 2 := by
      rw [Finset.sum_map, Finset.sum_coe_sort G0 (fun x ↦ ‖C x‖ ^ 2)]; rfl
    have hf_sq : ∑ x ∈ phiH0 p q r, ‖f x‖ ^ 2 = (S.card : ℝ) := by
      have h1 : ∀ x : ZMod N, ‖f x‖ ^ 2 = 1 := fun x ↦ by
        dsimp only [f]
        rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((ξ : ℂ) * ((x.val : ℝ) : ℂ)) =
          ((-(2 * Real.pi * (ξ * (x.val : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_phiH0 p q r hcop_pq hcop_pr hcop_qr, ← card_phiH0IntSet hcop_pq hcop_pr hcop_qr]
    rw [← Finset.mul_sum, hmap_sum, hpar, card_phiH0 p q r hcop_pq hcop_pr hcop_qr, hf_sq,
      show (S.card : ℝ) = ((p * q * r : ℕ) : ℝ) by
        rw [card_phiH0IntSet hcop_pq hcop_pr hcop_qr]]
    have hpqr0 : (((p * q * r : ℕ) : ℝ)) ≠ 0 := by
      rw [← card_phiH0IntSet hcop_pq hcop_pr hcop_qr]; exact hS_pos.ne'
    field_simp [hpqr0]
  let g_enn : G0 × ℤ → ℝ≥0∞ := fun p₀ ↦ ENNReal.ofReal (((S.card : ℝ)⁻¹ ^ 2 * ‖C p₀.1.1‖ ^ 2) *
    ‖fourierMeasure (volume.restrict (unitCubeIco 1))
      (finOneOfReal (ξ + (p₀.1.1.val : ℝ) / (N : ℝ)) + zLatticeVec (fun _ ↦ p₀.2))‖ ^ 2)
  have henn : (∑' p₀ : G0 × ℤ, g_enn p₀) = 1 := by
    rw [tsum_prod']
    have hinner : ∀ k : G0, (∑' n : ℤ, g_enn (k, n)) =
        ENNReal.ofReal ((S.card : ℝ)⁻¹ ^ 2 * ‖C k.1‖ ^ 2) := fun k ↦ by
      have hsumm : Summable fun n : ℤ ↦
          ‖fourierMeasure (volume.restrict (unitCubeIco 1))
            (finOneOfReal (ξ + (k.1.val : ℝ) / (N : ℝ)) + zLatticeVec (fun _ ↦ n))‖ ^ 2 := by
        by_contra hns; have := hparseval_1d k; rw [tsum_eq_zero_of_not_summable hns] at this
        norm_num at this
      simp_rw [g_enn, ENNReal.ofReal_mul (by positivity : 0 ≤ (S.card : ℝ)⁻¹ ^ 2 * ‖C k.1‖ ^ 2),
        ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm,
        hparseval_1d k, ENNReal.ofReal_one, mul_one]
    rw [tsum_congr hinner, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), hG0_sum, ENNReal.ofReal_one]
  have hs : Summable fun p₀ : G0 × ℤ ↦ ((S.card : ℝ)⁻¹ ^ 2 * ‖C p₀.1.1‖ ^ 2) *
      ‖fourierMeasure (volume.restrict (unitCubeIco 1))
        (finOneOfReal (ξ + (p₀.1.1.val : ℝ) / (N : ℝ)) + zLatticeVec (fun _ ↦ p₀.2))‖ ^ 2 :=
    summable_of_sum_le (c := 1) (fun _ ↦ by positivity) fun u ↦ ENNReal.ofReal_le_one.mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← henn]; exact sum_le_tsum u
  have htr := congrArg ENNReal.toReal
    (henn ▸ ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs)
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity), ENNReal.toReal_one] at htr

private lemma isOrthogonalExpSetReal_iff_fourierMeasure {Ω Λ : Set ℝ} :
    IsOrthogonalExpSetReal Ω Λ ↔ MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        fourierMeasure (volume.restrict (finOneOfReal '' Ω)) (finOneOfReal (l₁ - l₂)) = 0 := by
  rw [← isOrthogonalExpSet_image_finOneOfReal_iff, isOrthogonalExpSet_iff_fourierMeasure,
    show MeasurableSet (finOneOfReal '' Ω) ↔ MeasurableSet Ω from
      finOneOfReal.toMeasurableEquiv.measurableEmbedding.measurableSet_image,
    volume_image_finOneOfReal']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h l₁ hl₁ l₂ hl₂ hne
    simpa using h _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ fun heq ↦ hne (finOneOfReal.injective heq)
  · rintro h _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ hne
    rw [← map_sub]; exact h l₁ hl₁ l₂ hl₂ fun heq ↦ hne (congrArg finOneOfReal heq)

private lemma sum_phiH0IntSet_diff_eq {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r)
    (k₁ k₂ : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) (m : ℤ) :
    (∑ h ∈ phiH0IntSet p q r, Complex.exp (-(2 * Real.pi * Complex.I) *
        ((((k₁.val : ℝ) / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ) -
          (k₂.val : ℝ) / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ) + (m : ℝ)) * (h : ℝ) : ℝ) : ℂ))) =
      ∑ x ∈ phiH0 p q r, star (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2) k₁ x) *
        stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2) k₂ x := by
  let N := p ^ 2 * q ^ 2 * r ^ 2
  have h1 := sum_phiH0IntSet_eq_phiH0 hp_odd hpq hqr hcop_pq hcop_pr hcop_qr k₁ m
    (-(k₂.val : ℝ) / (N : ℝ))
  rw [show (∑ h ∈ phiH0IntSet p q r, Complex.exp (-(2 * Real.pi * Complex.I) *
        ((((k₁.val : ℝ) / (N : ℝ) - (k₂.val : ℝ) / (N : ℝ) + (m : ℝ)) * (h : ℝ) : ℝ) : ℂ))) =
      ∑ h ∈ phiH0IntSet p q r, Complex.exp (-(2 * Real.pi * Complex.I) *
        (((-(k₂.val : ℝ) / (N : ℝ) + (k₁.val : ℝ) / (N : ℝ) + (m : ℝ)) * (h : ℝ) : ℝ) : ℂ)) from
      Finset.sum_congr rfl fun h _ ↦ by congr 2; push_cast; ring, h1]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
  have hx := exp_phiH0IntSet_eq_star_stdAddChar (p := p) (q := q) (r := r) k₂ 0 (x.val : ℤ)
  have hx' := congrArg star hx
  rw [star_star, Complex.star_def, ← Complex.exp_conj] at hx'
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I] at hx'
  rw [show ((x.val : ℤ) : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) = x by simp] at hx'
  rw [stdAddCharEquiv_apply, stdAddCharHom_apply, ← hx']
  dsimp only [N]; congr 1; push_cast; ring

/-- `periodicLiftSet N lambda0'` is a maximal orthogonal exponential set for `intervalUnionH`. -/
theorem isMaximalOrthogonalExpSetReal_intervalUnionH_lambda0' {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r) :
    IsMaximalOrthogonalExpSetReal (intervalUnionH (phiH0IntSet p q r))
      (periodicLiftSet (p ^ 2 * q ^ 2 * r ^ 2) (lambda0' p q r hcop_pq hcop_pr hcop_qr)) := by
  let N := p ^ 2 * q ^ 2 * r ^ 2
  let S := phiH0IntSet p q r
  let H := intervalUnionH S
  let L0 := lambda0' p q r hcop_pq hcop_pr hcop_qr
  let Λ := periodicLiftSet N L0
  have hmax := isFiniteGroupMaximalOrthogonal_lambda0' (by omega : 2 ≤ p)
    (by omega : 2 ≤ q) (by omega : 2 ≤ r) hcop_pq hcop_pr hcop_qr
  have horth_Λ : IsOrthogonalExpSetReal H Λ := by
    rw [isOrthogonalExpSetReal_iff_fourierMeasure]
    refine ⟨measurableSet_intervalUnionH S, volume_intervalUnionH_pos nonempty_phiH0IntSet,
      (volume_intervalUnionH_ne_top S).lt_top, ?_⟩
    rintro l₁ ⟨k₁, hk₁, n₁, rfl⟩ l₂ ⟨k₂, hk₂, n₂, rfl⟩ hne
    rw [fourierMeasure_intervalUnionH]
    by_cases hk : k₁ = k₂
    · subst hk; have hn : n₁ - n₂ ≠ 0 := fun h0 ↦ hne (by simp [sub_eq_zero.mp h0])
      rw [(fourierMeasure_unitCubeIco_one_eq_zero_iff _).mpr ⟨n₁ - n₂, hn, by push_cast; ring⟩,
        mul_zero]
    · have hsum_z :
          ∑ x ∈ phiH0 p q r, star (stdAddCharEquiv N k₁ x) * stdAddCharEquiv N k₂ x = 0 :=
        hmax.1 (Finset.mem_map.mpr ⟨k₁, hk₁, rfl⟩) (Finset.mem_map.mpr ⟨k₂, hk₂, rfl⟩)
          (fun heq ↦ hk ((stdAddCharEquiv N).injective heq))
      rw [show (k₁.val : ℝ) / (N : ℝ) + (n₁ : ℝ) - ((k₂.val : ℝ) / (N : ℝ) + (n₂ : ℝ)) =
          (k₁.val : ℝ) / (N : ℝ) - (k₂.val : ℝ) / (N : ℝ) + ((n₁ - n₂ : ℤ) : ℝ) by
        push_cast; ring, sum_phiH0IntSet_diff_eq hp_odd hpq hqr hcop_pq hcop_pr hcop_qr k₁ k₂ _,
        hsum_z, zero_mul]
  rw [isMaximalOrthogonalExpSetReal_iff]
  refine ⟨horth_Λ, fun x hxΛ hins ↦ ?_⟩
  have hfm := (isOrthogonalExpSetReal_iff_fourierMeasure.mp hins).2.2.2
  let x₀ := Int.fract x
  have hx₀_Ico : 0 ≤ x₀ ∧ x₀ < 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hx₀_eq_sub : x₀ = x - (⌊x⌋ : ℝ) := rfl
  have hx₀_notMem : x₀ ∉ Λ := fun hm ↦ hxΛ <| by
    rw [← add_intCast_mem_periodicLiftSet_iff (-⌊x⌋)]
    convert hm using 1; rw [hx₀_eq_sub]; push_cast; ring
  have hx₀_orth : ∀ l ∈ Λ,
      fourierMeasure (volume.restrict (finOneOfReal '' H)) (finOneOfReal (x₀ - l)) = 0 := by
    intro l hl; have hl' : l + (⌊x⌋ : ℝ) ∈ Λ := (add_intCast_mem_periodicLiftSet_iff ⌊x⌋).mpr hl
    rw [show x₀ - l = x - (l + (⌊x⌋ : ℝ)) by rw [hx₀_eq_sub]; ring]
    exact hfm x (Set.mem_insert x Λ) _ (Set.mem_insert_of_mem x hl') fun heq ↦ hxΛ (heq ▸ hl')
  have hunit0 : fourierMeasure (volume.restrict (unitCubeIco 1)) (finOneOfReal x₀) ≠ 0 := by
    rw [ne_eq, fourierMeasure_unitCubeIco_one_eq_zero_iff]; rintro ⟨m, hm0, hmx⟩
    have hm_ge : (0 : ℤ) ≤ m := by exact_mod_cast (hmx ▸ hx₀_Ico.1)
    have hm_lt : m < 1 := by exact_mod_cast (hmx ▸ hx₀_Ico.2)
    omega
  have hS0 := hx₀_orth 0 (zero_mem_periodicLiftSet
    (zero_mem_lambda0' p q r hcop_pq hcop_pr hcop_qr))
  rw [sub_zero, fourierMeasure_intervalUnionH, mul_eq_zero, or_iff_left hunit0] at hS0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp0_C : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq0_C : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr0_C : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  let ξ₀ : ℝ := ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ) * x₀
  have hS0' : ∑ h ∈ S, Complex.exp (-(2 * Real.pi * Complex.I) *
      ((h : ℝ) * (ξ₀ / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ)))) = 0 := by
    rw [← hS0]; refine Finset.sum_congr rfl fun h _ ↦ ?_; congr 1
    dsimp only [ξ₀]; push_cast; field_simp [hp0_C, hq0_C, hr0_C]
  obtain ⟨m, hm⟩ := exists_int_of_fourier_phiH0IntSet_eq_zero hcop_pq hcop_pr hcop_qr hS0'
  have hm_eq : (N : ℝ) * x₀ = (m : ℝ) := hm
  have hm0 : 0 ≤ m := by exact_mod_cast (hm_eq ▸ mul_nonneg hNpos.le hx₀_Ico.1)
  have hmN : m < N := by
    have hlt : (m : ℝ) < (N : ℝ) := by rw [← hm_eq]; nlinarith [hx₀_Ico.2]
    exact_mod_cast hlt
  let k₀ : ZMod N := (m.toNat : ZMod N)
  have hk₀_val : (k₀.val : ℝ) = (m : ℝ) := by
    rw [ZMod.val_natCast_of_lt (by omega)]; exact_mod_cast Int.toNat_of_nonneg hm0
  have hx₀_eq : x₀ = (k₀.val : ℝ) / (N : ℝ) + ((0 : ℤ) : ℝ) := by
    rw [hk₀_val, ← hm_eq, Int.cast_zero, add_zero]; field_simp [hNpos.ne']
  have hk₀_not : k₀ ∉ L0 := fun hk₀L ↦ hx₀_notMem ⟨k₀, hk₀L, 0, hx₀_eq⟩
  have horth_k₀ : ∀ χ ∈ L0.map (stdAddCharEquiv N).toEquiv.toEmbedding,
      ∑ x ∈ phiH0 p q r, star (stdAddCharEquiv N k₀ x) * χ x = 0 := by
    rintro _ hmem; obtain ⟨k, hkL, rfl⟩ := Finset.mem_map.mp hmem
    let l := (k.val : ℝ) / (N : ℝ) + ((0 : ℤ) : ℝ)
    have hunit_d :
        fourierMeasure (volume.restrict (unitCubeIco 1)) (finOneOfReal (x₀ - l)) ≠ 0 := by
      rw [ne_eq, fourierMeasure_unitCubeIco_one_eq_zero_iff]; rintro ⟨j, hj0, hj⟩
      rw [show x₀ - l = ((k₀.val : ℝ) - (k.val : ℝ)) / (N : ℝ) by
        dsimp [l]; rw [hx₀_eq]; ring] at hj
      have hk1_lt : (k₀.val : ℝ) < N := Nat.cast_lt.mpr (ZMod.val_lt k₀)
      have hk2_lt : (k.val : ℝ) < N := Nat.cast_lt.mpr (ZMod.val_lt k)
      have hj_lt : j < 1 := by
        exact_mod_cast (hj ▸ (div_lt_one hNpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k.val]))
      have hj_gt : (-1 : ℤ) < j := by
        exact_mod_cast (by
          rw [← hj, lt_div_iff₀ hNpos]; linarith [Nat.cast_nonneg (α := ℝ) k₀.val] :
          (-1 : ℝ) < j)
      omega
    have hfm0 := hx₀_orth l ⟨k, hkL, 0, rfl⟩
    rw [fourierMeasure_intervalUnionH, mul_eq_zero, or_iff_left hunit_d] at hfm0
    rwa [show x₀ - l = (k₀.val : ℝ) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) + ((0 : ℤ) : ℝ) by
      dsimp only [l]; rw [hx₀_eq]; ring,
      sum_phiH0IntSet_diff_eq hp_odd hpq hqr hcop_pq hcop_pr hcop_qr k₀ k 0] at hfm0
  obtain ⟨ψ, hψ, hne⟩ :=
    (AddChar.isFiniteGroupMaximalOrthogonal_iff_exists_sum_ne_zero.mp hmax).2
      (stdAddCharEquiv N k₀) fun hmem ↦ by
        obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hmem
        exact hk₀_not ((stdAddCharEquiv N).injective hae ▸ ha)
  exact hne (horth_k₀ ψ hψ)

/-- `periodicLiftSet N lambda0'` is not a spectrum of `intervalUnionH (phiH0IntSet p q r)`. -/
theorem not_isSpectrumExpSetReal_intervalUnionH_lambda0' {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r) :
    ¬ IsSpectrumExpSetReal (intervalUnionH (phiH0IntSet p q r))
      (periodicLiftSet (p ^ 2 * q ^ 2 * r ^ 2) (lambda0' p q r hcop_pq hcop_pr hcop_qr)) := by
  let N := p ^ 2 * q ^ 2 * r ^ 2
  let S := phiH0IntSet p q r
  let H := intervalUnionH S
  let L0 := lambda0' p q r hcop_pq hcop_pr hcop_qr
  rintro hspec
  obtain ⟨_, _, _, hH, b, hb⟩ := isSpectrumExpSetReal_iff.mp hspec
  let v : L0 → EuclideanSpace ℂ S :=
    fun k ↦ WithLp.toLp 2 fun h : S ↦ stdAddChar ((h.1 : ZMod N) * k.1)
  let W : Submodule ℂ (EuclideanSpace ℂ S) := Submodule.span ℂ (Set.range v)
  have hfin_W : Module.finrank ℂ W ≤ L0.card := by
    have h1 := finrank_span_le_card (R := ℂ) (M := EuclideanSpace ℂ S) (Set.range v)
    rw [Set.toFinset_card] at h1
    exact h1.trans (by simpa [Fintype.card_coe] using Fintype.card_range_le v)
  have hfin_E : Module.finrank ℂ (EuclideanSpace ℂ S) = S.card := by
    rw [finrank_euclideanSpace, Fintype.card_coe]
  have hcard_lt : L0.card < S.card := by
    rw [card_phiH0IntSet hcop_pq hcop_pr hcop_qr, ← card_phiH0 p q r hcop_pq hcop_pr hcop_qr]
    exact card_lambda0'_lt hp_odd hpq hqr hcop_pq hcop_pr hcop_qr
  have hW_orth : 0 < Module.finrank ℂ Wᗮ := by
    have := W.finrank_add_finrank_orthogonal; omega
  have hbot : Wᗮ ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hW_orth; omega
  obtain ⟨c, hc_mem, hc_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let F : ℝ → ℂ := fun t ↦ ∑ h : S, (Set.Ico (h.1 : ℝ) (h.1 + 1 : ℝ)).indicator (fun _ ↦ c h) t
  have hF_meas : Measurable F := Finset.measurable_sum _ fun h _ ↦
    measurable_const.indicator measurableSet_Ico
  have hF_mem : MemLp F 2 (volume.restrict H) := by
    have : IsFiniteMeasure (volume.restrict H) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_intervalUnionH_ne_top S).lt_top⟩
    refine MemLp.of_bound hF_meas.aestronglyMeasurable (∑ h : S, ‖c h‖) (ae_of_all _ fun t ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    by_cases ht : t ∈ Set.Ico (h.1 : ℝ) (h.1 + 1 : ℝ) <;> simp [ht]
  have hF_on : ∀ (h : S), ∀ t ∈ Set.Ico (h.1 : ℝ) (h.1 + 1 : ℝ), F t = c h := fun h t ht ↦ by
    dsimp only [F]; rw [Finset.sum_eq_single h]
    · exact Set.indicator_of_mem ht (fun _ ↦ c h)
    · intro h₁ _ hne
      exact Set.indicator_of_notMem (fun ht₁ ↦ Set.disjoint_left.mp
        (pairwiseDisjoint_ico_int (fun heq ↦ hne (Subtype.ext heq.symm))) ht ht₁) (fun _ ↦ c h₁)
    · intro hm; exact absurd (Finset.mem_univ h) hm
  let FLp : Lp ℂ 2 (volume.restrict H) := hF_mem.toLp F
  have hFLp_ne0 : FLp ≠ 0 := by
    intro h0
    have hc_coord : ∃ h₀ : S, c h₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne0 (by ext h; exact hall h)
    obtain ⟨h₀, hh₀⟩ := hc_coord
    have hae0 : (FLp : ℝ → ℂ) =ᵐ[volume.restrict H] 0 :=
      h0 ▸ Lp.coeFn_zero ℂ 2 (volume.restrict H)
    have hae : F =ᵐ[volume.restrict H] 0 := (MemLp.coeFn_toLp hF_mem).symm.trans hae0
    have hnull : volume {t ∈ Set.Ico (h₀.1 : ℝ) (h₀.1 + 1 : ℝ) | F t ≠ 0} = 0 := by
      refine measure_mono_null (t := H ∩ {t | F t ≠ 0})
        (fun t ⟨htI, hFt⟩ ↦ ⟨mem_intervalUnionH_iff.mpr ⟨h₀.1, h₀.2, htI⟩, hFt⟩) ?_
      have hbad : volume.restrict H {t | F t ≠ 0} = 0 := ae_iff.mp hae
      have hmeas_ne : MeasurableSet {t : ℝ | F t ≠ 0} :=
        (measurableSet_singleton (0 : ℂ)).compl.preimage hF_meas
      rwa [Measure.restrict_apply₀ hmeas_ne.nullMeasurableSet, Set.inter_comm] at hbad
    have hset_eq : {t ∈ Set.Ico (h₀.1 : ℝ) (h₀.1 + 1 : ℝ) | F t ≠ 0} =
        Set.Ico (h₀.1 : ℝ) (h₀.1 + 1 : ℝ) := by
      ext t; exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, by rw [hF_on h₀ t ht]; exact hh₀⟩⟩
    rw [hset_eq, Real.volume_Ico] at hnull; norm_num at hnull
  have hrepr0 : b.repr FLp = 0 := by
    ext ⟨l, hlΛ⟩
    rw [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, hb ⟨l, hlΛ⟩, inner_smul_left]
    obtain ⟨k, hkL, n, rfl⟩ := hlΛ
    have hin : ⟪expBasisLpReal H hH ((k.val : ℝ) / (N : ℝ) + (n : ℝ)), FLp⟫_ℂ = 0 := by
      rw [L2.inner_def]
      have hae_in :
          (fun t ↦ ⟪(expBasisLpReal H hH ((k.val : ℝ) / (N : ℝ) + (n : ℝ)) : ℝ → ℂ) t,
            (FLp : ℝ → ℂ) t⟫_ℂ) =ᵐ[volume.restrict H]
          fun t ↦ star (expBasisFunReal ((k.val : ℝ) / (N : ℝ) + (n : ℝ)) t) * F t := by
        filter_upwards [coeFn_expBasisLpReal H hH _, MemLp.coeFn_toLp hF_mem] with t h1 h2
        rw [h1, h2, RCLike.inner_apply, mul_comm, Complex.star_def]
      rw [integral_congr_ae hae_in]
      let g : ℝ → ℂ := fun t ↦ star (expBasisFunReal ((k.val : ℝ) / (N : ℝ) + (n : ℝ)) t) * F t
      have hg_int : ∀ h : ℤ, IntegrableOn g (Set.Ico (h : ℝ) (h + 1 : ℝ)) volume := fun h ↦ by
        have : IsFiniteMeasure (volume.restrict (Set.Ico (h : ℝ) (h + 1 : ℝ))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
        refine Integrable.mono' (integrable_const (∑ h' : S, ‖c h'‖))
          ((continuous_star.comp (continuous_expBasisFunReal _)).measurable.mul
            hF_meas).aestronglyMeasurable
          (ae_of_all _ fun t ↦ ?_)
        dsimp only [g]; rw [norm_mul, norm_star, norm_expBasisFunReal, one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h' _ ↦ ?_)
        by_cases ht : t ∈ Set.Ico (h'.1 : ℝ) (h'.1 + 1 : ℝ) <;> simp [ht]
      dsimp only [H]
      rw [intervalUnionH_def, integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ico)
        (fun _ _ _ _ hne ↦ pairwiseDisjoint_ico_int hne) (fun h _ ↦ hg_int h)]
      let I0 := ∫ u in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * Complex.I) *
        ((((k.val : ℝ) / (N : ℝ) + (n : ℝ)) * u : ℝ) : ℂ))
      have hterm : ∀ h : S, (∫ t in Set.Ico (h.1 : ℝ) (h.1 + 1 : ℝ), g t) =
          (I0 * star (stdAddChar ((h.1 : ZMod N) * k))) * c h := fun h ↦ by
        have hcongr : ∫ t in Set.Ico (h.1 : ℝ) (h.1 + 1 : ℝ), g t =
            ∫ t in Set.Ico (h.1 : ℝ) (h.1 + 1 : ℝ),
              Complex.exp (-(2 * Real.pi * Complex.I) *
                ((((k.val : ℝ) / (N : ℝ) + (n : ℝ)) * t : ℝ) : ℂ)) * c h := by
          refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
          dsimp only [g]; rw [hF_on h t ht, expBasisFunReal_apply, Complex.star_def,
            ← Complex.exp_conj]
          congr 1; simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        rw [hcongr, integral_Ico_int_shift h.1]
        have heq_fn :
            (fun u : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) *
              ((((k.val : ℝ) / (N : ℝ) + (n : ℝ)) * ((h.1 : ℝ) + u) : ℝ) : ℂ)) * c h) =
            fun u : ℝ ↦ (Complex.exp (-(2 * Real.pi * Complex.I) *
                ((((k.val : ℝ) / (N : ℝ) + (n : ℝ)) * (h.1 : ℝ) : ℝ) : ℂ)) * c h) *
              Complex.exp (-(2 * Real.pi * Complex.I) *
                ((((k.val : ℝ) / (N : ℝ) + (n : ℝ)) * u : ℝ) : ℂ)) := funext fun u ↦ by
          rw [show -(2 * (Real.pi : ℂ) * Complex.I) *
              ((((k.val : ℝ) / (N : ℝ) + (n : ℝ)) * ((h.1 : ℝ) + u) : ℝ) : ℂ) =
              -(2 * (Real.pi : ℂ) * Complex.I) *
                ((((k.val : ℝ) / (N : ℝ) + (n : ℝ)) * (h.1 : ℝ) : ℝ) : ℂ) +
              -(2 * (Real.pi : ℂ) * Complex.I) *
                ((((k.val : ℝ) / (N : ℝ) + (n : ℝ)) * u : ℝ) : ℂ) by push_cast; ring,
            Complex.exp_add]; ring
        rw [heq_fn, intervalIntegral.integral_const_mul,
          exp_phiH0IntSet_eq_star_stdAddChar (p := p) (q := q) (r := r) k n h.1]
        dsimp only [I0]; ring
      rw [← Finset.sum_coe_sort S, Finset.sum_congr rfl fun h _ ↦ hterm h]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hinner0 : ∑ h : S, star (stdAddChar ((h.1 : ZMod N) * k)) * c h = 0 := by
        have h0 := (Submodule.mem_orthogonal W c).mp hc_mem _
          (Submodule.subset_span ⟨⟨k, hkL⟩, rfl⟩)
        rw [PiLp.inner_apply] at h0; simpa [v, RCLike.inner_apply, mul_comm] using h0
      rw [hinner0, mul_zero]
    rw [hin, mul_zero]
  exact hFLp_ne0 (b.repr.injective (by simpa using hrepr0))

/-- There exists a spectral set $H \subset \mathbb{R}$ which is a union of finitely many
half-open intervals with integer endpoints and admits a maximal yet incomplete orthogonal
exponential set $\Lambda \subset \mathbb{R}$. -/
theorem exists_isSpectralSetReal_finite_intervals_isMaximalOrthogonal_not_isSpectrum :
    ∃ H : Set ℝ, (∃ I : Finset (ℤ × ℤ), H = ⋃ ab ∈ I, Set.Ico (ab.1 : ℝ) (ab.2 : ℝ)) ∧
      IsSpectralSetReal H ∧
      ∃ Λ : Set ℝ, IsMaximalOrthogonalExpSetReal H Λ ∧ ¬ IsSpectrumExpSetReal H Λ := by
  have hp : Nat.Prime 3 := by decide
  have hq : Nat.Prime 5 := by decide
  have hr : Nat.Prime 7 := by decide
  have hcop35 : Nat.Coprime 3 5 := (Nat.coprime_primes hp hq).mpr (by decide)
  have hcop37 : Nat.Coprime 3 7 := (Nat.coprime_primes hp hr).mpr (by decide)
  have hcop57 : Nat.Coprime 5 7 := (Nat.coprime_primes hq hr).mpr (by decide)
  let S := phiH0IntSet 3 5 7
  let H := intervalUnionH S
  let Λ := periodicLiftSet (3 ^ 2 * 5 ^ 2 * 7 ^ 2) (lambda0' 3 5 7 hcop35 hcop37 hcop57)
  refine ⟨H, ⟨S.image fun h ↦ (h, h + 1), ?_⟩, ?_, Λ, ?_, ?_⟩
  · ext x; simp [H, intervalUnionH_def]
  · exact (isSpectrumExpSetReal_intervalUnionH_gamma0' (by omega) (by omega) (by omega)
      hcop35 hcop37 hcop57).isSpectralSetReal
  · exact isMaximalOrthogonalExpSetReal_intervalUnionH_lambda0' (by omega) (by omega) (by omega)
      hcop35 hcop37 hcop57
  · exact not_isSpectrumExpSetReal_intervalUnionH_lambda0' (by omega) (by omega) (by omega)
      hcop35 hcop37 hcop57

end ContinuousIntervals

end MeasureTheory

end Papers.arxiv_2410_12387
