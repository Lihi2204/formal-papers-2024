module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16347.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Appendix A (Part 1): Generalized Hölder, Indefinite Integrals, and Matrix Inverse Regularity

This module formalizes the functional-analytic and regularity results of Appendix A of
Riccardo Morandin and Dorothea Hinsen, *Dissipative energy functionals of passive linear
time-varying systems* (`arXiv:2412.16347`), under standard Lean axioms:

* Generalized Hölder inequality for matrix-valued functions (`genHolder_matrix`, Theorem A.1)
  and local `L^p` product corollaries (`memLpLocReal_mul_matrix`, `memLpLocReal_mulVec`,
  `memLpLocReal_supplyRate`, `memLpLocReal_of_continuousOn`, `memLpLocReal_mono_exp`),
* Local absolute continuity of indefinite integrals (`integralIsAC_Icc`, `integralIsAC_Icc_vec`,
  `integralIsAC`, `integralIsAC_vec`, Lemma A.5),
* Regularity of invertible matrix functions and their inverses (`inverseContinuous_cont`,
  `inverseContinuous_W11Loc`, Lemma A.6) together with algebra and a.e. product rules for
  locally absolutely continuous matrix and vector functions.

The Carathéodory linear ODE well-posedness results (Theorem A.2, Corollary A.3, Lemma A.4) and
fundamental solution matrix theory (Theorem A.7) are formalized in
`Papers.arxiv_2412_16347.FundamentalSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal

/-! ### Auxiliary norm bounds and open-interval a.e. reduction -/

/-- Entrywise bound relating the sup-norm of a matrix-vector product to the spectral norm of the
matrix and the sup-norm of the vector. -/
theorem norm_mulVec_le_card_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (v : Fin n → ℂ) : ‖A *ᵥ v‖ ≤ (n : ℝ) * ‖A‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc
    ‖(A *ᵥ v) i‖ = ‖∑ j : Fin n, A i j * v j‖ := by rfl
    _ ≤ ∑ j : Fin n, ‖A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, ‖A i j‖ * ‖v j‖ := by simp_rw [norm_mul]
    _ ≤ ∑ _j : Fin n, ‖A‖ * ‖v‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (Matrix.norm_apply_le_l2_opNorm A i j) (norm_le_pi_norm v j)
        (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖A‖ * ‖v‖ := by simp [mul_assoc]

private theorem norm_supplyRate_le {m : ℕ} (y u : Fin m → ℂ) :
    ‖(star y ⬝ᵥ u).re‖ ≤ (m : ℝ) * ‖y‖ * ‖u‖ := by
  calc
    ‖(star y ⬝ᵥ u).re‖ ≤ ‖star y ⬝ᵥ u‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i : Fin m, star (y i) * u i‖ := by rfl
    _ ≤ ∑ i : Fin m, ‖star (y i) * u i‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, ‖y i‖ * ‖u i‖ := by simp
    _ ≤ ∑ _i : Fin m, ‖y‖ * ‖u‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul (norm_le_pi_norm y i) (norm_le_pi_norm u i)
        (norm_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * ‖y‖ * ‖u‖ := by simp [mul_assoc]

private theorem continuous_matrix_mul {l m n : ℕ} :
    Continuous (fun p : Matrix (Fin l) (Fin m) ℂ × Matrix (Fin m) (Fin n) ℂ => p.1 * p.2) := by
  have hB : IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin l) (Fin m) ℂ × Matrix (Fin m) (Fin n) ℂ => p.1 * p.2) :=
    { add_left := fun x₁ x₂ y => Matrix.add_mul x₁ x₂ y
      smul_left := fun c x y => Matrix.smul_mul c x y
      add_right := fun x y₁ y₂ => Matrix.mul_add x y₁ y₂
      smul_right := fun c x y => Matrix.mul_smul x c y
      bound := ⟨1, zero_lt_one, fun x y => by simpa using Matrix.l2_opNorm_mul x y⟩ }
  exact hB.continuous

/-- Joint continuity of matrix-vector multiplication under the spectral matrix norm. -/
theorem continuous_matrix_mulVec {m n : ℕ} :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℂ × (Fin n → ℂ) => p.1 *ᵥ p.2) := by
  have hB : IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin m) (Fin n) ℂ × (Fin n → ℂ) => p.1 *ᵥ p.2) :=
    { add_left := fun x₁ x₂ y => Matrix.add_mulVec x₁ x₂ y
      smul_left := fun c x y => Matrix.smul_mulVec c x y
      add_right := fun x y₁ y₂ => Matrix.mulVec_add x y₁ y₂
      smul_right := fun c x y => Matrix.mulVec_smul x c y
      bound := ⟨(n : ℝ) + 1, by positivity, fun x y => by
        calc
          ‖x *ᵥ y‖ ≤ (n : ℝ) * ‖x‖ * ‖y‖ := norm_mulVec_le_card_mul x y
          _ ≤ ((n : ℝ) + 1) * ‖x‖ * ‖y‖ := by
            have : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
            gcongr⟩ }
  exact hB.continuous

private theorem continuous_supplyRate_pair {m : ℕ} :
    Continuous (fun p : (Fin m → ℂ) × (Fin m → ℂ) => (star p.1 ⬝ᵥ p.2).re) := by
  have hB : IsBoundedBilinearMap ℝ
      (fun p : (Fin m → ℂ) × (Fin m → ℂ) => (star p.1 ⬝ᵥ p.2).re) :=
    { add_left := fun x₁ x₂ y => by simp [add_dotProduct]
      smul_left := fun c x y => by simp [smul_dotProduct]
      add_right := fun x y₁ y₂ => by simp [dotProduct_add]
      smul_right := fun c x y => by simp [dotProduct_smul]
      bound := ⟨(m : ℝ) + 1, by positivity, fun x y => by
        calc
          ‖(star x ⬝ᵥ y).re‖ ≤ (m : ℝ) * ‖x‖ * ‖y‖ := norm_supplyRate_le x y
          _ ≤ ((m : ℝ) + 1) * ‖x‖ * ‖y‖ := by
            have : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
            gcongr⟩ }
  exact hB.continuous

/-- A pointwise property holding Lebesgue-almost everywhere on every compact subinterval of an
open set `T ⊆ ℝ` holds Lebesgue-almost everywhere on `T`. -/
theorem ae_restrict_of_forall_Icc_subset {T : Set ℝ} (hT : IsOpen T) {P : ℝ → Prop}
    (hP : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ∀ᵐ t ∂volume.restrict (Icc a b), P t) :
    ∀ᵐ t ∂volume.restrict T, P t := by
  let S : Set (ℚ × ℚ) := {q | (q.1 : ℝ) ≤ q.2 ∧ Icc (q.1 : ℝ) q.2 ⊆ T}
  have hcov : T = ⋃ q ∈ S, Icc (q.1 : ℝ) q.2 := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun q hq => hq.2)
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT x hx
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self x hε)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    refine mem_biUnion (show (q₁, q₂) ∈ S from ⟨(hq₁b.trans hq₂a).le, fun y hy => hball ?_⟩)
      ⟨hq₁b.le, hq₂a.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  rw [hcov, ae_restrict_biUnion_iff _ (Set.to_countable S)]
  intro q hq
  exact hP q.1 q.2 hq.1 hq.2

/-! ### Section A.1: Generalized Hölder inequality and local `L^p` corollaries -/

/-- Generalized Hölder inequality for matrix-valued functions under the spectral norm. -/
theorem genHolder_matrix {l m n : ℕ} {T : Set ℝ}
    {F : ℝ → Matrix (Fin l) (Fin m) ℂ} {G : ℝ → Matrix (Fin m) (Fin n) ℂ}
    {p q r : ℝ≥0∞} (hr : 1 ≤ r) [ENNReal.HolderTriple p q r]
    (hF : MemLp F p (volume.restrict T)) (hG : MemLp G q (volume.restrict T)) :
    MemLp (fun t => F t * G t) r (volume.restrict T) ∧
      eLpNorm (fun t => F t * G t) r (volume.restrict T) ≤
        eLpNorm F p (volume.restrict T) * eLpNorm G q (volume.restrict T) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hle : eLpNorm (fun t => F t * G t) r (volume.restrict T) ≤
      (1 : ℝ≥0) * eLpNorm F p (volume.restrict T) * eLpNorm G q (volume.restrict T) :=
    MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
      (fun A B => A * B) (1 : ℝ≥0) continuous_matrix_mul
      (Filter.Eventually.of_forall fun t => by
        simpa using Matrix.l2_opNorm_mul (F t) (G t)) hr_pos
  have hle' : eLpNorm (fun t => F t * G t) r (volume.restrict T) ≤
      eLpNorm F p (volume.restrict T) * eLpNorm G q (volume.restrict T) := by
    simpa using hle
  have hmem : MemLp (fun t => F t * G t) r (volume.restrict T) :=
    MemLp.of_bilin (fun A B => A * B) (1 : ℝ≥0) hF hG continuous_matrix_mul
      (Filter.Eventually.of_forall fun t => by
        rw [← NNReal.coe_le_coe]
        simpa using Matrix.l2_opNorm_mul (F t) (G t))
  exact ⟨hmem, hle'⟩

/-- Product of two locally `L^p` / `L^q` matrix-valued functions is locally `L^r`. -/
theorem memLpLocReal_mul_matrix {l m n : ℕ} {T : Set ℝ}
    {F : ℝ → Matrix (Fin l) (Fin m) ℂ} {G : ℝ → Matrix (Fin m) (Fin n) ℂ}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hF : TauCeti.MemLpLocReal p T F) (hG : TauCeti.MemLpLocReal q T G) :
    TauCeti.MemLpLocReal r T (fun t => F t * G t) := by
  rw [TauCeti.memLpLocReal_iff] at hF hG ⊢
  intro K hKT hK
  exact MemLp.of_bilin (fun A B => A * B) (1 : ℝ≥0) (hF K hKT hK) (hG K hKT hK)
    continuous_matrix_mul (Filter.Eventually.of_forall fun t => by
      rw [← NNReal.coe_le_coe]
      simpa using Matrix.l2_opNorm_mul (F t) (G t))

/-- Matrix-vector product of locally `L^p` matrix and locally `L^q` vector functions is
locally `L^r`. -/
theorem memLpLocReal_mulVec {m n : ℕ} {T : Set ℝ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℂ} {v : ℝ → Fin n → ℂ}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hF : TauCeti.MemLpLocReal p T F) (hv : TauCeti.MemLpLocReal q T v) :
    TauCeti.MemLpLocReal r T (fun t => F t *ᵥ v t) := by
  rw [TauCeti.memLpLocReal_iff] at hF hv ⊢
  intro K hKT hK
  exact MemLp.of_bilin (fun A x => A *ᵥ x) (n : ℝ≥0) (hF K hKT hK) (hv K hKT hK)
    continuous_matrix_mulVec (Filter.Eventually.of_forall fun t => by
      rw [← NNReal.coe_le_coe]
      simpa using norm_mulVec_le_card_mul (F t) (v t))

/-- The impedance supply rate of two locally `L^2` signals is locally integrable. -/
theorem memLpLocReal_supplyRate {m : ℕ} {T : Set ℝ} {u y : ℝ → Fin m → ℂ}
    (hu : TauCeti.MemLpLocReal 2 T u) (hy : TauCeti.MemLpLocReal 2 T y) :
    TauCeti.MemLpLocReal 1 T (supplyRate u y) := by
  rw [supplyRate_def]
  rw [TauCeti.memLpLocReal_iff] at hu hy ⊢
  intro K hKT hK
  exact MemLp.of_bilin (r := 1) (fun (a b : Fin m → ℂ) => (star a ⬝ᵥ b).re) (m : ℝ≥0)
    (hy K hKT hK) (hu K hKT hK) continuous_supplyRate_pair
    (Filter.Eventually.of_forall fun t => by
      rw [← NNReal.coe_le_coe]
      simpa using norm_supplyRate_le (y t) (u t))

/-- Every continuous function on `T` belongs to `L^∞_loc(T)`. -/
theorem memLpLocReal_of_continuousOn {E : Type*} [NormedAddCommGroup E] {T : Set ℝ}
    {f : ℝ → E} (hf : ContinuousOn f T) : TauCeti.MemLpLocReal ⊤ T f :=
  hf.memLpLocReal

/-- Monotonicity of local `L^p` spaces in the exponent on `ℝ`. -/
theorem memLpLocReal_mono_exp {E : Type*} [NormedAddCommGroup E] {T : Set ℝ}
    {f : ℝ → E} {p q : ℝ≥0∞} (hf : TauCeti.MemLpLocReal p T f) (hqp : q ≤ p) :
    TauCeti.MemLpLocReal q T f :=
  hf.mono_exponent hqp

/-! ### Section A.2: Absolute continuity of indefinite integrals (Lemma A.5) -/

private theorem integralIsAC_Icc_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    (hf : IntegrableOn f (Icc a b) volume) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in t₀..t, f s) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t => ∫ s in t₀..t, f s) t = f t := by
  have hint : IntervalIntegrable f volume a b := by
    rw [← uIcc_of_le hab] at hf
    exact hf.intervalIntegrable
  have ht₀' : t₀ ∈ uIcc a b := by rwa [uIcc_of_le hab]
  refine ⟨hint.absolutelyContinuousOnInterval_intervalIntegral' ht₀', ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
  have ht' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
  exact (ht ht' t₀ ht₀').deriv

private theorem integralIsAC_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : Set ℝ} (hT : IsOpenInterval T) {f : ℝ → E}
    (hf : TauCeti.MemLpLocReal 1 T f) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    LocallyAbsolutelyContinuousOn (fun t => ∫ s in t₀..t, f s) T ∧
      ∀ᵐ t ∂volume.restrict T, deriv (fun t => ∫ s in t₀..t, f s) t = f t := by
  have hIcc : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
      AbsolutelyContinuousOnInterval (fun t => ∫ s in t₀..t, f s) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t => ∫ s in t₀..t, f s) t = f t := by
    intro a b hab habT
    set c := min a t₀
    set d := max b t₀
    have hc : c ∈ T := by
      rcases le_total a t₀ with h | h
      · simpa [c, min_eq_left h] using habT ⟨le_rfl, hab⟩
      · simpa [c, min_eq_right h] using ht₀
    have hd : d ∈ T := by
      rcases le_total t₀ b with h | h
      · simpa [d, max_eq_left h] using habT ⟨hab, le_rfl⟩
      · simpa [d, max_eq_right h] using ht₀
    have hcd : c ≤ d := le_trans (min_le_right a t₀) (le_max_right b t₀)
    have hcdT : Icc c d ⊆ T := hT.Icc_subset hc hd
    have hf_cd : IntegrableOn f (Icc c d) volume :=
      memLp_one_iff_integrable.mp ((TauCeti.memLpLocReal_iff.mp hf) (Icc c d) hcdT isCompact_Icc)
    have ht₀_cd : t₀ ∈ Icc c d := ⟨min_le_right a t₀, le_max_right b t₀⟩
    have hsub : Icc a b ⊆ Icc c d :=
      Icc_subset_Icc (min_le_left a t₀) (le_max_left b t₀)
    obtain ⟨hac, hderiv⟩ := integralIsAC_Icc_gen hcd ht₀_cd hf_cd
    refine ⟨hac.mono (by rwa [uIcc_of_le hab, uIcc_of_le hcd]), ?_⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub hderiv
  refine ⟨locallyAbsolutelyContinuousOn_iff.mpr fun a b hab habT => (hIcc a b hab habT).1, ?_⟩
  exact ae_restrict_of_forall_Icc_subset hT.isOpen fun a b hab habT => (hIcc a b hab habT).2

/-- Indefinite integral of an integrable matrix function on `[a, b]` is absolutely continuous
with a.e. derivative equal to the integrand. -/
theorem integralIsAC_Icc {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin m) ℂ} {a b t₀ : ℝ}
    (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hA : IntegrableOn A (Icc a b) volume) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in t₀..t, A s) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t => ∫ s in t₀..t, A s) t = A t :=
  integralIsAC_Icc_gen hab ht₀ hA

/-- Indefinite integral of an integrable vector function on `[a, b]` is absolutely continuous
with a.e. derivative equal to the integrand. -/
theorem integralIsAC_Icc_vec {n : ℕ} {f : ℝ → Fin n → ℂ} {a b t₀ : ℝ}
    (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hf : IntegrableOn f (Icc a b) volume) :
    AbsolutelyContinuousOnInterval (fun t => ∫ s in t₀..t, f s) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t => ∫ s in t₀..t, f s) t = f t :=
  integralIsAC_Icc_gen hab ht₀ hf

/-- Indefinite integral of a locally integrable matrix function on an open interval `T` is
locally absolutely continuous with a.e. derivative equal to the integrand. -/
theorem integralIsAC {n m : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {A : ℝ → Matrix (Fin n) (Fin m) ℂ} (hA : TauCeti.MemLpLocReal 1 T A)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    LocallyAbsolutelyContinuousOn (fun t => ∫ s in t₀..t, A s) T ∧
      ∀ᵐ t ∂volume.restrict T, deriv (fun t => ∫ s in t₀..t, A s) t = A t :=
  integralIsAC_gen hT hA ht₀

/-- Indefinite integral of a locally integrable vector function on an open interval `T` is
locally absolutely continuous with a.e. derivative equal to the integrand. -/
theorem integralIsAC_vec {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {f : ℝ → Fin n → ℂ} (hf : TauCeti.MemLpLocReal 1 T f) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    LocallyAbsolutelyContinuousOn (fun t => ∫ s in t₀..t, f s) T ∧
      ∀ᵐ t ∂volume.restrict T, deriv (fun t => ∫ s in t₀..t, f s) t = f t :=
  integralIsAC_gen hT hf ht₀

/-! ### Section A.3: Algebra of locally AC functions and inverse regularity (Lemma A.6) -/

private theorem absolutelyContinuousOnInterval_bilinear {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (B : E → F → G) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ e₁ e₂ f₁ f₂, ‖B e₁ f₁ - B e₂ f₂‖ ≤ C * (‖e₁ - e₂‖ * ‖f₁‖ + ‖e₂‖ * ‖f₁ - f₂‖))
    {u : ℝ → E} {v : ℝ → F} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => B (u t) (v t)) a b := by
  obtain ⟨Cu, hCu⟩ := hu.exists_bound
  obtain ⟨Cv, hCv⟩ := hv.exists_bound
  set M := max (max Cu Cv) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCuM : ∀ x ∈ uIcc a b, ‖u x‖ ≤ M := fun x hx =>
    (hCu x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCvM : ∀ x ∈ uIcc a b, ‖v x‖ ≤ M := fun x hx =>
    (hCv x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  rw [absolutelyContinuousOnInterval_iff] at hu hv ⊢
  intro ε hε
  set K := (C + 1) * M
  have hK_pos : 0 < K := mul_pos (by linarith) hM_pos
  obtain ⟨δ₁, hδ₁, huδ⟩ := hu (ε / (2 * K)) (by positivity)
  obtain ⟨δ₂, hδ₂, hvδ⟩ := hv (ε / (2 * K)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hlen => ?_⟩
  have h1 := huδ E hE (lt_of_lt_of_le hlen (min_le_left _ _))
  have h2 := hvδ E hE (lt_of_lt_of_le hlen (min_le_right _ _))
  have hsum : ∑ i ∈ Finset.range E.1, dist (B (u (E.2 i).1) (v (E.2 i).1))
      (B (u (E.2 i).2) (v (E.2 i).2)) ≤
      K * (∑ i ∈ Finset.range E.1, dist (u (E.2 i).1) (u (E.2 i).2) +
        ∑ i ∈ Finset.range E.1, dist (v (E.2 i).1) (v (E.2 i).2)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hmem1 : (E.2 i).1 ∈ uIcc a b := (hE.1 i hi).1
    have hmem2 : (E.2 i).2 ∈ uIcc a b := (hE.1 i hi).2
    simp only [dist_eq_norm]
    calc
      ‖B (u (E.2 i).1) (v (E.2 i).1) - B (u (E.2 i).2) (v (E.2 i).2)‖
          ≤ C * (‖u (E.2 i).1 - u (E.2 i).2‖ * ‖v (E.2 i).1‖ +
            ‖u (E.2 i).2‖ * ‖v (E.2 i).1 - v (E.2 i).2‖) := hB _ _ _ _
      _ ≤ (C + 1) * (‖u (E.2 i).1 - u (E.2 i).2‖ * M +
            M * ‖v (E.2 i).1 - v (E.2 i).2‖) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hCvM _ hmem1) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hCuM _ hmem2) (norm_nonneg _))
      _ = K * (‖u (E.2 i).1 - u (E.2 i).2‖ + ‖v (E.2 i).1 - v (E.2 i).2‖) := by ring
  calc
    ∑ i ∈ Finset.range E.1, dist (B (u (E.2 i).1) (v (E.2 i).1))
        (B (u (E.2 i).2) (v (E.2 i).2))
        ≤ K * (∑ i ∈ Finset.range E.1, dist (u (E.2 i).1) (u (E.2 i).2) +
          ∑ i ∈ Finset.range E.1, dist (v (E.2 i).1) (v (E.2 i).2)) := hsum
    _ < K * (ε / (2 * K) + ε / (2 * K)) := by
      exact mul_lt_mul_of_pos_left (add_lt_add h1 h2) hK_pos
    _ = ε := by field_simp; ring

/-- Every locally absolutely continuous function into a finite-dimensional real normed space on
an open set is differentiable a.e. -/
theorem LocallyAbsolutelyContinuousOn.ae_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : Set ℝ} (hT : IsOpen T) {f : ℝ → E}
    (hf : LocallyAbsolutelyContinuousOn f T) :
    ∀ᵐ t ∂volume.restrict T, DifferentiableAt ℝ f t := by
  refine ae_restrict_of_forall_Icc_subset hT fun a b hab habT => ?_
  have hbv : BoundedVariationOn f (uIcc a b) :=
    (locallyAbsolutelyContinuousOn_iff.mp hf hab habT).boundedVariationOn
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hbv.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  exact ht (by rwa [uIcc_of_le hab])

/-- Sum of two locally absolutely continuous functions is locally absolutely continuous. -/
theorem LocallyAbsolutelyContinuousOn.add {E : Type*} [NormedAddCommGroup E] {T : Set ℝ}
    {f g : ℝ → E} (hf : LocallyAbsolutelyContinuousOn f T)
    (hg : LocallyAbsolutelyContinuousOn g T) :
    LocallyAbsolutelyContinuousOn (f + g) T :=
  locallyAbsolutelyContinuousOn_iff.mpr fun _ _ hab habT =>
    (locallyAbsolutelyContinuousOn_iff.mp hf hab habT).add
      (locallyAbsolutelyContinuousOn_iff.mp hg hab habT)

/-- Difference of two locally absolutely continuous functions is locally absolutely continuous. -/
theorem LocallyAbsolutelyContinuousOn.sub {E : Type*} [NormedAddCommGroup E] {T : Set ℝ}
    {f g : ℝ → E} (hf : LocallyAbsolutelyContinuousOn f T)
    (hg : LocallyAbsolutelyContinuousOn g T) :
    LocallyAbsolutelyContinuousOn (f - g) T :=
  locallyAbsolutelyContinuousOn_iff.mpr fun _ _ hab habT =>
    (locallyAbsolutelyContinuousOn_iff.mp hf hab habT).sub
      (locallyAbsolutelyContinuousOn_iff.mp hg hab habT)

/-- Scalar multiple of a locally absolutely continuous function is locally absolutely
continuous. -/
theorem LocallyAbsolutelyContinuousOn.const_smul {M E : Type*} [SeminormedRing M]
    [NormedAddCommGroup E] [Module M E] [NormSMulClass M E] {T : Set ℝ} (c : M) {f : ℝ → E}
    (hf : LocallyAbsolutelyContinuousOn f T) :
    LocallyAbsolutelyContinuousOn (fun t => c • f t) T :=
  locallyAbsolutelyContinuousOn_iff.mpr fun _ _ hab habT =>
    (locallyAbsolutelyContinuousOn_iff.mp hf hab habT).const_smul c

/-- Matrix product of two locally absolutely continuous matrix functions is locally absolutely
continuous. -/
theorem LocallyAbsolutelyContinuousOn.mul_matrix {l m n : ℕ} {T : Set ℝ}
    {X : ℝ → Matrix (Fin l) (Fin m) ℂ} {Y : ℝ → Matrix (Fin m) (Fin n) ℂ}
    (hX : LocallyAbsolutelyContinuousOn X T) (hY : LocallyAbsolutelyContinuousOn Y T) :
    LocallyAbsolutelyContinuousOn (fun t => X t * Y t) T := by
  refine locallyAbsolutelyContinuousOn_iff.mpr fun a b hab habT => ?_
  refine absolutelyContinuousOnInterval_bilinear (· * ·) 1 zero_le_one (fun A₁ A₂ B₁ B₂ => ?_)
    (locallyAbsolutelyContinuousOn_iff.mp hX hab habT)
    (locallyAbsolutelyContinuousOn_iff.mp hY hab habT)
  have hdecomp : A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) := by
    simp [Matrix.sub_mul, Matrix.mul_sub]
  rw [hdecomp, one_mul]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))

/-- Matrix-vector product of locally absolutely continuous matrix and vector functions is
locally absolutely continuous. -/
theorem LocallyAbsolutelyContinuousOn.mulVec {m n : ℕ} {T : Set ℝ}
    {X : ℝ → Matrix (Fin m) (Fin n) ℂ} {v : ℝ → Fin n → ℂ}
    (hX : LocallyAbsolutelyContinuousOn X T) (hv : LocallyAbsolutelyContinuousOn v T) :
    LocallyAbsolutelyContinuousOn (fun t => X t *ᵥ v t) T := by
  refine locallyAbsolutelyContinuousOn_iff.mpr fun a b hab habT => ?_
  refine absolutelyContinuousOnInterval_bilinear (· *ᵥ ·) (n : ℝ) (Nat.cast_nonneg n)
    (fun A₁ A₂ v₁ v₂ => ?_)
    (locallyAbsolutelyContinuousOn_iff.mp hX hab habT)
    (locallyAbsolutelyContinuousOn_iff.mp hv hab habT)
  have hdecomp : A₁ *ᵥ v₁ - A₂ *ᵥ v₂ = (A₁ - A₂) *ᵥ v₁ + A₂ *ᵥ (v₁ - v₂) := by
    simp [Matrix.sub_mulVec, Matrix.mulVec_sub]
  rw [hdecomp]
  calc
    ‖(A₁ - A₂) *ᵥ v₁ + A₂ *ᵥ (v₁ - v₂)‖
        ≤ ‖(A₁ - A₂) *ᵥ v₁‖ + ‖A₂ *ᵥ (v₁ - v₂)‖ := norm_add_le _ _
    _ ≤ (n : ℝ) * ‖A₁ - A₂‖ * ‖v₁‖ + (n : ℝ) * ‖A₂‖ * ‖v₁ - v₂‖ :=
      add_le_add (norm_mulVec_le_card_mul _ _) (norm_mulVec_le_card_mul _ _)
    _ = (n : ℝ) * (‖A₁ - A₂‖ * ‖v₁‖ + ‖A₂‖ * ‖v₁ - v₂‖) := by ring

/-- Conjugate transpose of a locally absolutely continuous matrix function is locally
absolutely continuous. -/
theorem LocallyAbsolutelyContinuousOn.conjTranspose {m n : ℕ} {T : Set ℝ}
    {X : ℝ → Matrix (Fin m) (Fin n) ℂ} (hX : LocallyAbsolutelyContinuousOn X T) :
    LocallyAbsolutelyContinuousOn (fun t => (X t)ᴴ) T := by
  have hlip : LipschitzWith 1 (Matrix.conjTranspose : Matrix (Fin m) (Fin n) ℂ →
      Matrix (Fin n) (Fin m) ℂ) := by
    refine LipschitzWith.of_dist_le_mul fun A B => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← Matrix.conjTranspose_sub]
    exact le_of_eq (Matrix.l2_opNorm_conjTranspose (A - B))
  exact locallyAbsolutelyContinuousOn_iff.mpr fun _ _ hab habT =>
    hlip.comp_absolutelyContinuousOnInterval (locallyAbsolutelyContinuousOn_iff.mp hX hab habT)

private theorem hasDerivAt_mul_matrix {l m n : ℕ} {X : ℝ → Matrix (Fin l) (Fin m) ℂ}
    {Y : ℝ → Matrix (Fin m) (Fin n) ℂ} {X' : Matrix (Fin l) (Fin m) ℂ}
    {Y' : Matrix (Fin m) (Fin n) ℂ} {t : ℝ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => X s * Y s) (X' * Y t + X t * Y') t := by
  let B : Matrix (Fin l) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin n) ℂ →L[ℝ]
      Matrix (Fin l) (Fin n) ℂ :=
    LinearMap.mkContinuous₂
      { toFun := fun A =>
          { toFun := fun B => A * B
            map_add' := fun B₁ B₂ => Matrix.mul_add A B₁ B₂
            map_smul' := fun c B => Matrix.mul_smul A c B }
        map_add' := fun A₁ A₂ => by ext B i j; simp [Matrix.add_mul]
        map_smul' := fun c A => by ext B i j; simp [Matrix.smul_mul] }
      1 (fun A B => by simpa using Matrix.l2_opNorm_mul A B)
  have hB : HasDerivAt (fun s => B (X s) (Y s)) (B X' (Y t) + B (X t) Y') t :=
    (B.hasFDerivAt.comp_hasDerivAt t hX).clm_apply hY
  simpa [B] using hB

private theorem hasDerivAt_mulVec {m n : ℕ} {X : ℝ → Matrix (Fin m) (Fin n) ℂ}
    {v : ℝ → Fin n → ℂ} {X' : Matrix (Fin m) (Fin n) ℂ} {v' : Fin n → ℂ} {t : ℝ}
    (hX : HasDerivAt X X' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => X s *ᵥ v s) (X' *ᵥ v t + X t *ᵥ v') t := by
  let B : Matrix (Fin m) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) →L[ℝ] (Fin m → ℂ) :=
    LinearMap.mkContinuous₂
      { toFun := fun A =>
          { toFun := fun x => A *ᵥ x
            map_add' := fun x₁ x₂ => Matrix.mulVec_add A x₁ x₂
            map_smul' := fun c x => Matrix.mulVec_smul A c x }
        map_add' := fun A₁ A₂ => by ext x i; simp [Matrix.add_mulVec]
        map_smul' := fun c A => by ext x i; simp [Matrix.smul_mulVec] }
      (n : ℝ) (fun A x => norm_mulVec_le_card_mul A x)
  have hB : HasDerivAt (fun s => B (X s) (v s)) (B X' (v t) + B (X t) v') t :=
    (B.hasFDerivAt.comp_hasDerivAt t hX).clm_apply hv
  simpa [B] using hB

/-- Almost-everywhere product rule for locally absolutely continuous matrix functions. -/
theorem deriv_mul_matrix_ae {l m n : ℕ} {T : Set ℝ} (hT : IsOpen T)
    {X : ℝ → Matrix (Fin l) (Fin m) ℂ} {Y : ℝ → Matrix (Fin m) (Fin n) ℂ}
    (hX : LocallyAbsolutelyContinuousOn X T) (hY : LocallyAbsolutelyContinuousOn Y T) :
    ∀ᵐ t ∂volume.restrict T, deriv (fun s => X s * Y s) t = deriv X t * Y t + X t * deriv Y t := by
  filter_upwards [LocallyAbsolutelyContinuousOn.ae_differentiableAt hT hX,
    LocallyAbsolutelyContinuousOn.ae_differentiableAt hT hY] with t hXt hYt
  exact (hasDerivAt_mul_matrix hXt.hasDerivAt hYt.hasDerivAt).deriv

/-- Almost-everywhere product rule for locally absolutely continuous matrix-vector products. -/
theorem deriv_mulVec_ae {m n : ℕ} {T : Set ℝ} (hT : IsOpen T)
    {X : ℝ → Matrix (Fin m) (Fin n) ℂ} {v : ℝ → Fin n → ℂ}
    (hX : LocallyAbsolutelyContinuousOn X T) (hv : LocallyAbsolutelyContinuousOn v T) :
    ∀ᵐ t ∂volume.restrict T,
      deriv (fun s => X s *ᵥ v s) t = deriv X t *ᵥ v t + X t *ᵥ deriv v t := by
  filter_upwards [LocallyAbsolutelyContinuousOn.ae_differentiableAt hT hX,
    LocallyAbsolutelyContinuousOn.ae_differentiableAt hT hv] with t hXt hvt
  exact (hasDerivAt_mulVec hXt.hasDerivAt hvt.hasDerivAt).deriv

/-- Continuity of the pointwise inverse of an invertible continuous matrix function. -/
theorem inverseContinuous_cont {n : ℕ} {T : Set ℝ} {X : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hX_unit : ∀ t ∈ T, IsUnit (X t)) (hX_cont : ContinuousOn X T) :
    ContinuousOn (fun t => (X t)⁻¹) T := by
  have hformula : Set.EqOn (fun t => (X t)⁻¹) (fun t => Ring.inverse (X t)) T := by
    intro t ht
    dsimp only
    obtain ⟨u, hu⟩ := hX_unit t ht
    rw [← hu, Ring.inverse_unit]
    have hdet : IsUnit (u : Matrix (Fin n) (Fin n) ℂ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ⟨u, rfl⟩
    calc
      (u : Matrix (Fin n) (Fin n) ℂ)⁻¹
          = (u : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (u * (u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) := by
            simp
      _ = ((u : Matrix (Fin n) (Fin n) ℂ)⁻¹ * u) * (u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
            rw [Matrix.mul_assoc]
      _ = (u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  refine ContinuousOn.congr ?_ hformula
  intro t ht
  obtain ⟨u, hu⟩ := hX_unit t ht
  have hinv_at : ContinuousAt Ring.inverse (X t) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact hinv_at.comp_continuousWithinAt (hX_cont t ht)

/-- Local absolute continuity and a.e. derivative formula for the pointwise inverse of an
invertible locally absolutely continuous matrix function. -/
theorem inverseContinuous_W11Loc {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {X : ℝ → Matrix (Fin n) (Fin n) ℂ} (hX_unit : ∀ t ∈ T, IsUnit (X t))
    (hX_ac : LocallyAbsolutelyContinuousOn X T) :
    LocallyAbsolutelyContinuousOn (fun t => (X t)⁻¹) T ∧
      ∀ᵐ t ∂volume.restrict T,
        deriv (fun s => (X s)⁻¹) t = -((X t)⁻¹ * deriv X t * (X t)⁻¹) := by
  have hX_cont : ContinuousOn X T := hX_ac.continuousOn hT.isOpen
  have hXinv_cont : ContinuousOn (fun t => (X t)⁻¹) T := inverseContinuous_cont hX_unit hX_cont
  have hXinv_ac : LocallyAbsolutelyContinuousOn (fun t => (X t)⁻¹) T := by
    refine locallyAbsolutelyContinuousOn_iff.mpr fun a b hab habT => ?_
    have hcont_ab : ContinuousOn (fun t => ‖(X t)⁻¹‖) (Icc a b) :=
      continuous_norm.comp_continuousOn (hXinv_cont.mono habT)
    obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont_ab
    set M := max ‖(X tM)⁻¹‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hbound : ∀ t ∈ uIcc a b, ‖(X t)⁻¹‖ ≤ M := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (htM ht).trans (le_max_left _ _)
    have hXab := locallyAbsolutelyContinuousOn_iff.mp hX_ac hab habT
    rw [absolutelyContinuousOnInterval_iff] at hXab ⊢
    intro ε hε
    obtain ⟨δ, hδ, hXδ⟩ := hXab (ε / M ^ 2) (by positivity)
    refine ⟨δ, hδ, fun E hE hlen => ?_⟩
    have hsum : ∑ i ∈ Finset.range E.1, dist (X (E.2 i).1)⁻¹ (X (E.2 i).2)⁻¹ ≤
        M ^ 2 * ∑ i ∈ Finset.range E.1, dist (X (E.2 i).1) (X (E.2 i).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h1 : (E.2 i).1 ∈ uIcc a b := (hE.1 i hi).1
      have h2 : (E.2 i).2 ∈ uIcc a b := (hE.1 i hi).2
      have hu1 : IsUnit (X (E.2 i).1).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hX_unit _ (habT (by rwa [uIcc_of_le hab] at h1)))
      have hu2 : IsUnit (X (E.2 i).2).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hX_unit _ (habT (by rwa [uIcc_of_le hab] at h2)))
      have hdiff : (X (E.2 i).1)⁻¹ - (X (E.2 i).2)⁻¹ =
          -((X (E.2 i).1)⁻¹ * (X (E.2 i).1 - X (E.2 i).2) * (X (E.2 i).2)⁻¹) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hu1,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu2,
          Matrix.mul_one, neg_sub]
      simp only [dist_eq_norm]
      rw [hdiff, norm_neg]
      calc
        ‖(X (E.2 i).1)⁻¹ * (X (E.2 i).1 - X (E.2 i).2) * (X (E.2 i).2)⁻¹‖
            ≤ ‖(X (E.2 i).1)⁻¹ * (X (E.2 i).1 - X (E.2 i).2)‖ * ‖(X (E.2 i).2)⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
        _ ≤ ‖(X (E.2 i).1)⁻¹‖ * ‖X (E.2 i).1 - X (E.2 i).2‖ * ‖(X (E.2 i).2)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ M * ‖X (E.2 i).1 - X (E.2 i).2‖ * M := by
          refine mul_le_mul ?_ (hbound _ h2) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (hbound _ h1) (norm_nonneg _)
        _ = M ^ 2 * ‖X (E.2 i).1 - X (E.2 i).2‖ := by ring
    calc
      ∑ i ∈ Finset.range E.1, dist (X (E.2 i).1)⁻¹ (X (E.2 i).2)⁻¹
          ≤ M ^ 2 * ∑ i ∈ Finset.range E.1, dist (X (E.2 i).1) (X (E.2 i).2) := hsum
      _ < M ^ 2 * (ε / M ^ 2) := mul_lt_mul_of_pos_left (hXδ E hE hlen) (by positivity)
      _ = ε := by field_simp
  refine ⟨hXinv_ac, ?_⟩
  rw [ae_restrict_iff' hT.isOpen.measurableSet]
  filter_upwards
    [(ae_restrict_iff' hT.isOpen.measurableSet).mp
      (LocallyAbsolutelyContinuousOn.ae_differentiableAt hT.isOpen hX_ac),
    (ae_restrict_iff' hT.isOpen.measurableSet).mp
      (LocallyAbsolutelyContinuousOn.ae_differentiableAt hT.isOpen hXinv_ac)]
    with t hXt hXinvt ht
  have hprod_deriv : HasDerivAt (fun s => X s * (X s)⁻¹)
      (deriv X t * (X t)⁻¹ + X t * deriv (fun s => (X s)⁻¹) t) t :=
    hasDerivAt_mul_matrix (hXt ht).hasDerivAt (hXinvt ht).hasDerivAt
  have hprod_eq : (fun s => X s * (X s)⁻¹) =ᶠ[𝓝 t] (fun _ => (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    filter_upwards [hT.mem_nhds ht] with s hs
    exact Matrix.mul_nonsing_inv (X s) ((Matrix.isUnit_iff_isUnit_det _).mp (hX_unit s hs))
  have hzero : deriv X t * (X t)⁻¹ + X t * deriv (fun s => (X s)⁻¹) t = 0 := by
    have h1 := hprod_deriv.congr_of_eventuallyEq hprod_eq.symm
    exact h1.unique (hasDerivAt_const t (1 : Matrix (Fin n) (Fin n) ℂ))
  have hmul := congrArg (fun M => (X t)⁻¹ * M) hzero
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hX_unit t ht)),
    Matrix.one_mul] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

end Papers.arxiv_2412_16347
