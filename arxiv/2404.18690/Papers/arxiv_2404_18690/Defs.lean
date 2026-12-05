module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yali Zheng, Yingqing Xiao, "On the
   spectrality of a class of Moran measures", arXiv:2404.18690,
   https://arxiv.org/abs/2404.18690. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.Fourier.SpectralMeasure.HadamardTriple
public import PaperLib.Probability.Independence.InfiniteConvolution.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Core Definitions for Moran Measures and Conditions (T1)–(T3)

Defines the 1D Euclidean embedding `vec1`, Moran measures `moranMeasure p D` as infinite
convolutions of scaled uniform discrete measures on `EuclideanSpace ℝ (Fin 1)`, their partial
convolutions `moranPartial` and tails `moranTail`, existence and compact-support theorems, the
paper's conditions **(T1)**–**(T3)** (`SatisfiesT1`, `SatisfiesT2Step`, `SatisfiesT3`,
`SatisfiesT123`, `SatisfiesT23`, `SatisfiesT23Relaxed`), and the dual-tower spectrum construction
`paperDual`, `towerSpectrumFinset`, `towerSpectrum` corresponding to $\Lambda_n^{\sigma,\alpha}$
and $\Lambda^{\sigma,\alpha}$ in `main.tex`.

## Main declarations

* `vec1`, `vec1Equiv`, `mat1`, `fin1`, `finset1`
* `scaleProd`, `maskPoly`, `moranFactor`, `moranPartial`, `moranTail`, `moranMeasure`
* `infiniteConvExists_moranFactor`, `moranMeasure_eq_conv_tail`,
  `moranMeasure_closedBall_compl_eq_zero`, `fourierMeasure_moranFactor`,
  `fourierMeasure_moranPartial`, `fourierMeasure_moranMeasure_eq_mul_tail`,
  `tendsto_fourierMeasure_moranPartial`
* `SatisfiesT1`, `SatisfiesT2Step`, `SatisfiesT3`, `SatisfiesT123`, `SatisfiesT23`,
  `SatisfiesT23Relaxed`
* `centeredDigits`, `twoPowVal`, `paperDual`, `towerSpectrumFinset`, `towerSpectrum`
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace BigOperators

namespace Papers.arxiv_2404_18690

/-! ### 1. One-Dimensional Euclidean Embedding -/

/-- Canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

lemma vec1_def (x : ℝ) : vec1 x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by rfl

@[simp] lemma vec1_apply (x : ℝ) (i : Fin 1) : vec1 x i = x := by rfl

@[simp] lemma vec1_zero : vec1 0 = 0 := by ext i; simp [vec1_def]

@[simp] lemma vec1_add (x y : ℝ) : vec1 (x + y) = vec1 x + vec1 y := by ext i; simp [vec1_def]

@[simp] lemma vec1_sub (x y : ℝ) : vec1 (x - y) = vec1 x - vec1 y := by ext i; simp [vec1_def]

@[simp] lemma vec1_neg (x : ℝ) : vec1 (-x) = -vec1 x := by ext i; simp [vec1_def]

@[simp] lemma vec1_smul (r x : ℝ) : vec1 (r * x) = r • vec1 x := by ext i; simp [vec1_def]

@[simp] lemma vec1_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    vec1 (∑ i ∈ s, f i) = ∑ i ∈ s, vec1 (f i) := by
  ext j; simp [vec1_def]

@[simp] lemma inner_vec1 (x y : ℝ) : ⟪vec1 x, vec1 y⟫_ℝ = x * y := by
  rw [PiLp.inner_apply]; simp [vec1_def, mul_comm]

@[simp] lemma norm_vec1 (x : ℝ) : ‖vec1 x‖ = |x| := by
  rw [EuclideanSpace.norm_eq]; simp [vec1_def, Real.sqrt_sq_eq_abs]

@[simp] lemma dist_vec1 (x y : ℝ) : dist (vec1 x) (vec1 y) = |x - y| := by
  rw [dist_eq_norm, ← vec1_sub, norm_vec1]

lemma vec1_injective : Function.Injective vec1 := fun _ _ h ↦ by
  simpa [vec1_def] using congrFun (congrArg WithLp.ofLp h) 0

@[simp] lemma vec1_inj {x y : ℝ} : vec1 x = vec1 y ↔ x = y := vec1_injective.eq_iff

lemma vec1_surjective : Function.Surjective vec1 := fun v ↦
  ⟨v 0, by ext i; fin_cases i; rfl⟩

/-- Linear isometric equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)` with forward map `vec1`. -/
def vec1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := vec1
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  map_add' := vec1_add
  map_smul' r x := by simp [vec1_smul]
  norm_map' x := norm_vec1 x

@[simp] lemma vec1Equiv_apply (x : ℝ) : vec1Equiv x = vec1 x := by rfl

@[simp] lemma vec1Equiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) : vec1Equiv.symm v = v 0 := by
  rfl

@[fun_prop] lemma continuous_vec1 : Continuous vec1 := vec1Equiv.continuous

@[fun_prop] lemma measurable_vec1 : Measurable vec1 := continuous_vec1.measurable

lemma expChar_vec1 (ξ x : ℝ) :
    expChar (vec1 ξ) (vec1 x) = Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ * x : ℝ) : ℂ)) := by
  rw [expChar_def, inner_vec1]

/-- 1×1 integer scaling matrix `p • 1`. -/
def mat1 (p : ℤ) : Matrix (Fin 1) (Fin 1) ℤ := p • (1 : Matrix (Fin 1) (Fin 1) ℤ)

/-- Constant `Fin 1 → ℤ` vector. -/
def fin1 (d : ℤ) : Fin 1 → ℤ := fun _ ↦ d

/-- Embed a finite integer digit set into `Finset (Fin 1 → ℤ)`. -/
def finset1 (D : Finset ℤ) : Finset (Fin 1 → ℤ) := D.image fin1

lemma mat1_def (p : ℤ) : mat1 p = p • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by rfl
lemma fin1_def (d : ℤ) : fin1 d = fun _ ↦ d := by rfl
lemma finset1_def (D : Finset ℤ) : finset1 D = D.image fin1 := by rfl

lemma fin1_injective : Function.Injective fin1 := fun _ _ h ↦ congrFun h 0

@[simp] lemma fin1_inj {a b : ℤ} : fin1 a = fin1 b ↔ a = b := fin1_injective.eq_iff
@[simp] lemma fin1_zero : fin1 0 = 0 := by rfl
@[simp] lemma fin1_add (a b : ℤ) : fin1 (a + b) = fin1 a + fin1 b := by rfl
@[simp] lemma fin1_sub (a b : ℤ) : fin1 (a - b) = fin1 a - fin1 b := by rfl
@[simp] lemma card_finset1 (D : Finset ℤ) : (finset1 D).card = D.card :=
  Finset.card_image_of_injective D fin1_injective
@[simp] lemma zLatticeVec_fin1 (k : ℤ) : zLatticeVec (fin1 k) = vec1 (k : ℝ) := by
  ext i; simp [zLatticeVec_apply, fin1_def, vec1_def]

lemma range_zLatticeVec_one :
    Set.range (zLatticeVec (d := 1)) = (fun k : ℤ ↦ vec1 (k : ℝ)) '' Set.univ := by
  ext v; constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k 0, trivial, by ext i; fin_cases i; simp [zLatticeVec_apply, vec1_def]⟩
  · rintro ⟨k, -, rfl⟩; exact ⟨fin1 k, zLatticeVec_fin1 k⟩

/-! ### 2. Scaling Products, Mask Polynomials, and Moran Measures -/

/-- Partial scaling product $P_n = \prod_{k=0}^{n-1} p_k$ (with $P_0 = 1$). -/
def scaleProd (p : ℕ → ℤ) (n : ℕ) : ℤ := ∏ k ∈ Finset.range n, p k

lemma scaleProd_def (p : ℕ → ℤ) (n : ℕ) : scaleProd p n = ∏ k ∈ Finset.range n, p k := by rfl

@[simp] lemma scaleProd_zero (p : ℕ → ℤ) : scaleProd p 0 = 1 := by simp [scaleProd_def]

@[simp] lemma scaleProd_succ (p : ℕ → ℤ) (n : ℕ) :
    scaleProd p (n + 1) = scaleProd p n * p n := by
  rw [scaleProd_def, Finset.prod_range_succ, scaleProd_def]

lemma scaleProd_add (p : ℕ → ℤ) (m n : ℕ) :
    scaleProd p (m + n) = scaleProd p m * scaleProd (fun j ↦ p (m + j)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, scaleProd_succ, ih, scaleProd_succ, mul_assoc]

lemma scaleProd_pos {p : ℕ → ℤ} (hp : ∀ k, 0 < p k) (n : ℕ) : 0 < scaleProd p n := by
  induction n with
  | zero => simp
  | succ n ih => rw [scaleProd_succ]; exact mul_pos ih (hp n)

lemma scaleProd_ne_zero {p : ℕ → ℤ} (hp : ∀ k, p k ≠ 0) (n : ℕ) : scaleProd p n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [scaleProd_succ]; exact mul_ne_zero ih (hp n)

lemma two_pow_le_abs_scaleProd {p : ℕ → ℤ} (hp : ∀ k, 2 ≤ |p k|) (n : ℕ) :
    (2 : ℤ) ^ n ≤ |scaleProd p n| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scaleProd_succ, abs_mul, pow_succ]
    exact mul_le_mul ih (hp n) (by positivity) (abs_nonneg _)

lemma two_pow_le_scaleProd {p : ℕ → ℤ} (hp : ∀ k, 1 < p k) (n : ℕ) :
    (2 : ℤ) ^ n ≤ scaleProd p n := by
  have hpos := scaleProd_pos (fun k ↦ by linarith [hp k]) n
  have habs := two_pow_le_abs_scaleProd (p := p) (fun k ↦ by
    have hk := hp k
    rw [abs_of_pos (by linarith)]; omega) n
  rwa [abs_of_pos hpos] at habs

lemma scaleProd_dvd_scaleProd {p : ℕ → ℤ} {m n : ℕ} (hmn : m ≤ n) :
    scaleProd p m ∣ scaleProd p n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact ⟨scaleProd (fun j ↦ p (m + j)) k, scaleProd_add p m k⟩

/-- Discrete Fourier mask polynomial $m_D(x) = (\# D)^{-1} \sum_{d \in D} e^{-2\pi i d x}$. -/
def maskPoly (D : Finset ℤ) (x : ℝ) : ℂ :=
  (D.card : ℂ)⁻¹ * ∑ d ∈ D, Complex.exp (-(2 * Real.pi * Complex.I) * ((d : ℝ) * x : ℝ))

lemma maskPoly_def (D : Finset ℤ) (x : ℝ) :
    maskPoly D x =
      (D.card : ℂ)⁻¹ * ∑ d ∈ D, Complex.exp (-(2 * Real.pi * Complex.I) * ((d : ℝ) * x : ℝ)) := by
  rfl

lemma maskPoly_eq_discreteFourierMask (D : Finset ℤ) (x : ℝ) :
    maskPoly D x = discreteFourierMask (finset1 D) (vec1 x) := by
  rw [maskPoly_def, discreteFourierMask_def, finset1_def,
    Finset.card_image_of_injective D fin1_injective,
    Finset.sum_image (fun _ _ _ _ h ↦ fin1_injective h)]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [zLatticeVec_fin1, expChar_vec1]

lemma norm_maskPoly_le_one (D : Finset ℤ) (x : ℝ) : ‖maskPoly D x‖ ≤ 1 := by
  rw [maskPoly_eq_discreteFourierMask]; exact norm_discreteFourierMask_le_one _ _

lemma maskPoly_zero {D : Finset ℤ} (hD : D.Nonempty) : maskPoly D 0 = 1 := by
  rw [maskPoly_eq_discreteFourierMask, vec1_zero]
  exact discreteFourierMask_zero (hD.image fin1)

lemma maskPoly_neg (D : Finset ℤ) (x : ℝ) : maskPoly D (-x) = star (maskPoly D x) := by
  rw [maskPoly_eq_discreteFourierMask, vec1_neg, discreteFourierMask_neg,
    maskPoly_eq_discreteFourierMask]

lemma maskPoly_add_int (D : Finset ℤ) (x : ℝ) (k : ℤ) : maskPoly D (x + k) = maskPoly D x := by
  rw [maskPoly_eq_discreteFourierMask, vec1_add, ← zLatticeVec_fin1,
    discreteFourierMask_add_zLatticeVec, ← maskPoly_eq_discreteFourierMask]

lemma norm_maskPoly_neg (D : Finset ℤ) (x : ℝ) : ‖maskPoly D (-x)‖ = ‖maskPoly D x‖ := by
  rw [maskPoly_neg, norm_star]

/-- The `k`-th discrete uniform factor $\delta_{P_{k+1}^{-1}\mathcal{D}_k}$ on
`EuclideanSpace ℝ (Fin 1)`. -/
def moranFactor (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (k : ℕ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  uniformOn ((fun d : ℤ ↦ vec1 ((d : ℝ) / (scaleProd p (k + 1) : ℝ))) '' (D k : Set ℤ))

/-- The `n`-th partial convolution $\mu_n = \delta_{P_1^{-1}\mathcal{D}_0} * \cdots *
\delta_{P_n^{-1}\mathcal{D}_{n-1}}$. -/
def moranPartial (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  seqConv (moranFactor p D) n

/-- The tail infinite convolution $\mu_{>n} = \delta_{P_{n+1}^{-1}\mathcal{D}_n} * \cdots$. -/
def moranTail (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  infiniteConv (fun j ↦ moranFactor p D (n + j))

/-- The Moran measure $\mu_{\mathcal{P},\mathcal{D}} = \delta_{P_1^{-1}\mathcal{D}_0} * \cdots$. -/
def moranMeasure (p : ℕ → ℤ) (D : ℕ → Finset ℤ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  infiniteConv (moranFactor p D)

lemma moranFactor_def (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (k : ℕ) :
    moranFactor p D k =
      uniformOn ((fun d : ℤ ↦ vec1 ((d : ℝ) / (scaleProd p (k + 1) : ℝ))) '' (D k : Set ℤ)) := by
  rfl

lemma moranPartial_def (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (n : ℕ) :
    moranPartial p D n = seqConv (moranFactor p D) n := by rfl

lemma moranTail_def (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (n : ℕ) :
    moranTail p D n = infiniteConv (fun j ↦ moranFactor p D (n + j)) := by rfl

lemma moranMeasure_def (p : ℕ → ℤ) (D : ℕ → Finset ℤ) :
    moranMeasure p D = infiniteConv (moranFactor p D) := by rfl

lemma moranTail_zero (p : ℕ → ℤ) (D : ℕ → Finset ℤ) :
    moranTail p D 0 = moranMeasure p D := by
  simp [moranTail_def, moranMeasure_def]

private lemma moranFactor_finset_eq (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (k : ℕ) :
    moranFactor p D k =
      uniformOn (((D k).image (fun d : ℤ ↦ vec1 ((d : ℝ) / (scaleProd p (k + 1) : ℝ))) :
        Finset (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [moranFactor_def, Finset.coe_image]

lemma isProbabilityMeasure_moranFactor {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hD : ∀ k, (D k).Nonempty) (k : ℕ) : IsProbabilityMeasure (moranFactor p D k) := by
  rw [moranFactor_finset_eq]
  exact isProbabilityMeasure_uniformOn_finset ((hD k).image _)

lemma isProbabilityMeasure_moranPartial {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hD : ∀ k, (D k).Nonempty) (n : ℕ) : IsProbabilityMeasure (moranPartial p D n) :=
  isProbabilityMeasure_seqConv (isProbabilityMeasure_moranFactor hD) n

/-- Fourier transform of a single Moran factor in terms of `maskPoly`. -/
theorem fourierMeasure_moranFactor {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, p k ≠ 0) (hD : ∀ k, (D k).Nonempty) (k : ℕ) (ξ : ℝ) :
    fourierMeasure (moranFactor p D k) (vec1 ξ) =
      maskPoly (D k) (ξ / (scaleProd p (k + 1) : ℝ)) := by
  have hPne : (scaleProd p (k + 1) : ℝ) ≠ 0 := by exact_mod_cast scaleProd_ne_zero hp (k + 1)
  have hinj : Function.Injective (fun d : ℤ ↦ vec1 ((d : ℝ) / (scaleProd p (k + 1) : ℝ))) := by
    intro a b h
    have h' := vec1_injective h
    exact Int.cast_injective ((div_left_inj₀ hPne).mp h')
  rw [moranFactor_finset_eq, fourierMeasure_uniformOn_finset _ ((hD k).image _),
    Finset.card_image_of_injective _ hinj,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h), maskPoly_def]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [expChar_vec1]; congr 2; push_cast; ring

/-- Fourier transform of the `n`-th partial Moran convolution. -/
theorem fourierMeasure_moranPartial {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, p k ≠ 0) (hD : ∀ k, (D k).Nonempty) (n : ℕ) (ξ : ℝ) :
    fourierMeasure (moranPartial p D n) (vec1 ξ) =
      ∏ k ∈ Finset.range n, maskPoly (D k) (ξ / (scaleProd p (k + 1) : ℝ)) := by
  have : ∀ k, IsProbabilityMeasure (moranFactor p D k) := isProbabilityMeasure_moranFactor hD
  rw [moranPartial_def, fourierMeasure_eq_charFun, charFun_seqConv]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← fourierMeasure_eq_charFun, fourierMeasure_moranFactor hp hD k ξ]

private lemma ae_norm_le_moranFactor {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) (k : ℕ) :
    ∀ᵐ x ∂moranFactor p D k, ‖x‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  rw [moranFactor_finset_eq, uniformOn_finset_eq_finset_sum_dirac, ae_iff]
  have hsum_apply : ∀ (s : Finset (EuclideanSpace ℝ (Fin 1))) (t : Set (EuclideanSpace ℝ (Fin 1))),
      (∑ a ∈ s, Measure.dirac a) t = ∑ a ∈ s, Measure.dirac a t := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [smul_apply, hsum_apply]
  have h0 : ∑ a ∈ (D k).image (fun d : ℤ ↦ vec1 ((d : ℝ) / (scaleProd p (k + 1) : ℝ))),
      Measure.dirac a {x | ¬ ‖x‖ ≤ C * (1 / 2 : ℝ) ^ k} = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ¬ ‖x‖ ≤ C * (1 / 2 : ℝ) ^ k} :=
      (measurableSet_le measurable_norm measurable_const).compl
    rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    simp only [Set.mem_ofPred_eq, not_not, norm_vec1, abs_div]
    have h2 : (2 : ℝ) ^ k ≤ |(scaleProd p k : ℝ)| := by
      exact_mod_cast two_pow_le_abs_scaleProd hp k
    rw [scaleProd_succ, Int.cast_mul, abs_mul, ← div_div, div_eq_mul_inv (|(d : ℝ)| / _)]
    calc |(d : ℝ)| / |(scaleProd p k : ℝ)| * |(p k : ℝ)|⁻¹
        = (|(d : ℝ)| / |(p k : ℝ)|) * |(scaleProd p k : ℝ)|⁻¹ := by ring
      _ ≤ C * (1 / 2 : ℝ) ^ k := by
          rw [one_div, inv_pow]
          exact mul_le_mul (hbound k d hd) (inv_anti₀ (pow_pos (by norm_num) k) h2)
            (by positivity) hC
  rw [h0, smul_zero]

private lemma ae_all_norm_le_infinitePi {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) :
    ∀ᵐ ω ∂Measure.infinitePi (moranFactor p D), ∀ k, ‖ω k‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  have : ∀ k, IsProbabilityMeasure (moranFactor p D k) := isProbabilityMeasure_moranFactor hD
  rw [ae_all_iff]; intro k
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ C * (1 / 2 : ℝ) ^ k} :=
    measurableSet_le measurable_norm measurable_const
  rw [ae_iff]
  have hpre : {ω : ℕ → EuclideanSpace ℝ (Fin 1) | ¬ ‖ω k‖ ≤ C * (1 / 2 : ℝ) ^ k} =
      Function.eval k ⁻¹' {x | ¬ ‖x‖ ≤ C * (1 / 2 : ℝ) ^ k} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hmeas.compl,
    Measure.infinitePi_map_eval (moranFactor p D) k]
  exact ae_iff.mp (ae_norm_le_moranFactor hp hC hbound k)

/-- Existence of the Moran infinite convolution under uniform boundedness of $|d| / |p_k|$ and
$|p_k| \ge 2$. -/
theorem infiniteConvExists_moranFactor {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) :
    InfiniteConvExists (moranFactor p D) := by
  have : ∀ k, IsProbabilityMeasure (moranFactor p D k) := isProbabilityMeasure_moranFactor hD
  rw [infiniteConvExists_iff_ae_exists_tendsto_infinitePi]
  filter_upwards [ae_all_norm_le_infinitePi hp hD hC hbound] with ω hω
  have hsum : Summable (fun k ↦ ‖ω k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hω (summable_geometric_two.mul_left C)
  exact ⟨∑' k, ω k, hsum.of_norm.hasSum.tendsto_sum_nat⟩

lemma isProbabilityMeasure_moranMeasure {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) :
    IsProbabilityMeasure (moranMeasure p D) :=
  isProbabilityMeasure_infiniteConv (infiniteConvExists_moranFactor hp hD hC hbound)

lemma isProbabilityMeasure_moranTail {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) (n : ℕ) :
    IsProbabilityMeasure (moranTail p D n) :=
  isProbabilityMeasure_infiniteConv ((infiniteConvExists_moranFactor hp hD hC hbound).tail n)

/-- Factorization $\mu_{\mathcal{P},\mathcal{D}} = \mu_n * \mu_{>n}$. -/
theorem moranMeasure_eq_conv_tail {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) (n : ℕ) :
    moranMeasure p D = moranPartial p D n ∗ moranTail p D n := by
  have hex := infiniteConvExists_moranFactor hp hD hC hbound
  obtain ⟨μ_tail, htail, hconv⟩ := (hasInfiniteConv_infiniteConv hex).exists_tail n
  rw [moranMeasure_def, moranPartial_def, moranTail_def, htail.eq_infiniteConv] at *
  exact hconv

/-- Tail factorization $\mu_{>n} = \delta_{P_{n+1}^{-1}\mathcal{D}_n} * \mu_{>n+1}$. -/
theorem moranTail_eq_conv_succ {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) (n : ℕ) :
    moranTail p D n = moranFactor p D n ∗ moranTail p D (n + 1) := by
  have hex := (infiniteConvExists_moranFactor hp hD hC hbound).tail n
  have : ∀ k, IsProbabilityMeasure (moranFactor p D k) := isProbabilityMeasure_moranFactor hD
  obtain ⟨μ_tail, htail, hconv⟩ := (hasInfiniteConv_infiniteConv hex).exists_tail 1
  have hseq1 : seqConv (fun j ↦ moranFactor p D (n + j)) 1 = moranFactor p D n := by
    rw [seqConv_one]; simp
  have hshift : (fun j ↦ moranFactor p D (n + (1 + j))) = fun j ↦ moranFactor p D (n + 1 + j) := by
    ext j; ring_nf
  rw [hshift] at htail
  rw [moranTail_def, moranTail_def, hconv, hseq1, htail.eq_infiniteConv]

/-- Fourier factorization $\widehat{\mu}(\xi) = \widehat{\mu_n}(\xi)\,\widehat{\mu_{>n}}(\xi)$. -/
theorem fourierMeasure_moranMeasure_eq_mul_tail {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    (n : ℕ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    fourierMeasure (moranMeasure p D) ξ =
      fourierMeasure (moranPartial p D n) ξ * fourierMeasure (moranTail p D n) ξ := by
  have := isProbabilityMeasure_moranPartial (p := p) hD n
  have := isProbabilityMeasure_moranTail hp hD hC hbound n
  rw [moranMeasure_eq_conv_tail hp hD hC hbound n, fourierMeasure_conv]

/-- Fourier factorization of the tail: $\widehat{\mu_{>n}}(\xi) =
\widehat{\delta_{P_{n+1}^{-1}\mathcal{D}_n}}(\xi)\,\widehat{\mu_{>n+1}}(\xi)$. -/
theorem fourierMeasure_moranTail_eq_mul_succ {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    (n : ℕ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    fourierMeasure (moranTail p D n) ξ =
      fourierMeasure (moranFactor p D n) ξ * fourierMeasure (moranTail p D (n + 1)) ξ := by
  have := isProbabilityMeasure_moranFactor (p := p) hD n
  have := isProbabilityMeasure_moranTail hp hD hC hbound (n + 1)
  rw [moranTail_eq_conv_succ hp hD hC hbound n, fourierMeasure_conv]

/-- Convergence of partial Fourier transforms to the Moran Fourier transform. -/
theorem tendsto_fourierMeasure_moranPartial {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun n ↦ fourierMeasure (moranPartial p D n) ξ) atTop
      (𝓝 (fourierMeasure (moranMeasure p D) ξ)) := by
  have : ∀ k, IsProbabilityMeasure (moranFactor p D k) := isProbabilityMeasure_moranFactor hD
  have hconv := hasInfiniteConv_infiniteConv (infiniteConvExists_moranFactor hp hD hC hbound)
  have ht := hconv.tendsto_prod_charFun (-(2 * Real.pi) • ξ)
  simpa only [moranPartial_def, moranMeasure_def, fourierMeasure_eq_charFun, charFun_seqConv]
    using ht

/-- Convergence of the infinite product of mask polynomials to
`fourierMeasure (moranMeasure p D)`. -/
theorem tendsto_prod_maskPoly_moranMeasure {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) (ξ : ℝ) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range n, maskPoly (D k) (ξ / (scaleProd p (k + 1) : ℝ)))
      atTop (𝓝 (fourierMeasure (moranMeasure p D) (vec1 ξ))) := by
  have hpne : ∀ k, p k ≠ 0 := fun k h ↦ by have := hp k; rw [h, abs_zero] at this; omega
  simpa only [fourierMeasure_moranPartial hpne hD] using
    tendsto_fourierMeasure_moranPartial hp hD hC hbound (vec1 ξ)

/-- Convergence of the shifted infinite product of mask polynomials to `moranTail`. -/
theorem tendsto_prod_maskPoly_moranTail {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C)
    (n : ℕ) (ξ : ℝ) :
    Tendsto
      (fun m ↦ ∏ j ∈ Finset.range m,
        maskPoly (D (n + j)) (ξ / (scaleProd p (n + j + 1) : ℝ)))
      atTop (𝓝 (fourierMeasure (moranTail p D n) (vec1 ξ))) := by
  have : ∀ k, IsProbabilityMeasure (moranFactor p D k) := isProbabilityMeasure_moranFactor hD
  have hpne : ∀ k, p k ≠ 0 := fun k h ↦ by have := hp k; rw [h, abs_zero] at this; omega
  have hconv := hasInfiniteConv_infiniteConv
    ((infiniteConvExists_moranFactor hp hD hC hbound).tail n)
  have ht := hconv.tendsto_prod_charFun (-(2 * Real.pi) • vec1 ξ)
  rw [moranTail_def, fourierMeasure_eq_charFun]
  refine ht.congr fun m ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← fourierMeasure_eq_charFun, fourierMeasure_moranFactor hpne hD (n + j) ξ]

/-- Compact support of `moranMeasure p D`: it is supported inside the closed ball of radius `2C`. -/
theorem moranMeasure_closedBall_compl_eq_zero {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 2 ≤ |p k|) (hD : ∀ k, (D k).Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ C) :
    moranMeasure p D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * C))ᶜ = 0 := by
  have : ∀ k, IsProbabilityMeasure (moranFactor p D k) := isProbabilityMeasure_moranFactor hD
  have hconv := hasInfiniteConv_infiniteConv (infiniteConvExists_moranFactor hp hD hC hbound)
  set P := Measure.infinitePi (moranFactor p D)
  have hlaw := hasLaw_limUnder_of_hasInfiniteConv
    (fun k ↦ (measurable_pi_apply k).aemeasurable)
    (iIndepFun_infinitePi (X := fun _ (x : EuclideanSpace ℝ (Fin 1)) ↦ x)
      (fun _ ↦ measurable_id))
    (fun k ↦ Measure.infinitePi_map_eval (moranFactor p D) k)
    hconv
  have hall := ae_all_norm_le_infinitePi hp hD hC hbound
  rw [moranMeasure_def, ← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    Metric.isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall)
  intro hle
  apply hω
  have hsum : Summable (fun k ↦ ‖ω k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (summable_geometric_two.mul_left C)
  have ht : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ω k) atTop (𝓝 (∑' k, ω k)) :=
    hsum.of_norm.hasSum.tendsto_sum_nat
  change atTop.limUnder (fun n ↦ ∑ k ∈ Finset.range n, ω k) ∈ Metric.closedBall 0 (2 * C)
  rw [ht.limUnder_eq, Metric.mem_closedBall, dist_zero_right]
  calc ‖∑' k, ω k‖ ≤ ∑' k, ‖ω k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k, C * (1 / 2 : ℝ) ^ k := hsum.tsum_le_tsum hle (summable_geometric_two.mul_left C)
    _ = 2 * C := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-! ### 3. Conditions (T1), (T2), (T3) -/

/-- Condition **(T1)**: $\mathcal{D}_n = \{0, 1, \dots, N_n - 1\}$ with $N_n > 3$, $N_n \mid p_n$,
and $p_n > N_n$. -/
def SatisfiesT1 (p : ℤ) (D : Finset ℤ) : Prop :=
  ∃ N : ℕ, 3 < N ∧ D = (Finset.range N).image Int.ofNat ∧ (N : ℤ) ∣ p ∧ (N : ℤ) < p

/-- Stepwise condition **(T2)**: $\mathcal{D}_n = \{0, a_n, b_n\}$ with $0 < a_n < b_n$,
$\gcd(a_n, b_n) = 1$, $\{a_n, b_n\} \equiv \{\pm 1\} \pmod 3$, and $3 \mid p_n$. -/
def SatisfiesT2Step (p : ℤ) (D : Finset ℤ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ a < b ∧ Int.gcd a b = 1 ∧
    ((a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1)) ∧ (3 : ℤ) ∣ p ∧ D = {0, a, b}

/-- Condition **(T3)**: $\mathcal{D}_n = \{0, d_n\}$ with $0 < d_n < p_n$, $d_n = 2^{l_n} d'_n$
($d'_n$ odd), and $2 \mid (p_n / \gcd(d_n, p_n))$. -/
def SatisfiesT3 (p : ℤ) (D : Finset ℤ) : Prop :=
  ∃ d l d' : ℕ, 0 < d ∧ (d : ℤ) < p ∧ d = 2 ^ l * d' ∧ Odd d' ∧
    (2 : ℤ) ∣ (p / (Int.gcd (d : ℤ) p : ℤ)) ∧ D = {0, (d : ℤ)}

/-- Joint conditions **(T1)–(T3)** for a sequence $\{(p_n, \mathcal{D}_n)\}_{n=0}^\infty$,
including the uniform bound $\sup_{n : \#\mathcal{D}_n = 3} b_n / p_n < 2/3$. -/
def SatisfiesT123 (p : ℕ → ℤ) (D : ℕ → Finset ℤ) : Prop :=
  (∀ n, 1 < p n) ∧
  (∀ n, SatisfiesT1 (p n) (D n) ∨ SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n)) ∧
  ∃ r : ℝ, r < 2 / 3 ∧ ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} →
    (b : ℝ) / (p n : ℝ) ≤ r

/-- Literal conditions **(T2)** and **(T3)** (used in Theorem 4.4). -/
def SatisfiesT23 (p : ℕ → ℤ) (D : ℕ → Finset ℤ) : Prop :=
  (∀ n, 1 < p n) ∧
  (∀ n, SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n)) ∧
  ∃ r : ℝ, r < 2 / 3 ∧ ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} →
    (b : ℝ) / (p n : ℝ) ≤ r

/-- Relaxed conditions **(T2')** and **(T3)** allowing $b_n / p_n \le 2/3$ (covering
$(\{0, 1, 2\}, 3)$ in Theorem 4.4 and Example 4.5). -/
def SatisfiesT23Relaxed (p : ℕ → ℤ) (D : ℕ → Finset ℤ) : Prop :=
  (∀ n, 1 < p n) ∧
  (∀ n, SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n)) ∧
  ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} → (b : ℝ) / (p n : ℝ) ≤ 2 / 3

lemma satisfiesT1_iff {p : ℤ} {D : Finset ℤ} :
    SatisfiesT1 p D ↔
      ∃ N : ℕ, 3 < N ∧ D = (Finset.range N).image Int.ofNat ∧ (N : ℤ) ∣ p ∧ (N : ℤ) < p := by
  rfl

lemma satisfiesT2Step_iff {p : ℤ} {D : Finset ℤ} :
    SatisfiesT2Step p D ↔
      ∃ a b : ℤ, 0 < a ∧ a < b ∧ Int.gcd a b = 1 ∧
        ((a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1)) ∧ (3 : ℤ) ∣ p ∧ D = {0, a, b} := by
  rfl

lemma satisfiesT3_iff {p : ℤ} {D : Finset ℤ} :
    SatisfiesT3 p D ↔
      ∃ d l d' : ℕ, 0 < d ∧ (d : ℤ) < p ∧ d = 2 ^ l * d' ∧ Odd d' ∧
        (2 : ℤ) ∣ (p / (Int.gcd (d : ℤ) p : ℤ)) ∧ D = {0, (d : ℤ)} := by
  rfl

lemma satisfiesT123_iff {p : ℕ → ℤ} {D : ℕ → Finset ℤ} :
    SatisfiesT123 p D ↔
      (∀ n, 1 < p n) ∧
      (∀ n, SatisfiesT1 (p n) (D n) ∨ SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n)) ∧
      ∃ r : ℝ, r < 2 / 3 ∧ ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} →
        (b : ℝ) / (p n : ℝ) ≤ r := by
  rfl

lemma satisfiesT23_iff {p : ℕ → ℤ} {D : ℕ → Finset ℤ} :
    SatisfiesT23 p D ↔
      (∀ n, 1 < p n) ∧
      (∀ n, SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n)) ∧
      ∃ r : ℝ, r < 2 / 3 ∧ ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} →
        (b : ℝ) / (p n : ℝ) ≤ r := by
  rfl

lemma satisfiesT23Relaxed_iff {p : ℕ → ℤ} {D : ℕ → Finset ℤ} :
    SatisfiesT23Relaxed p D ↔
      (∀ n, 1 < p n) ∧
      (∀ n, SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n)) ∧
      ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} → (b : ℝ) / (p n : ℝ) ≤ 2 / 3 := by
  rfl

lemma SatisfiesT123.one_lt_p {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) (n : ℕ) :
    1 < p n := h.1 n

lemma SatisfiesT123.step {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) (n : ℕ) :
    SatisfiesT1 (p n) (D n) ∨ SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n) := h.2.1 n

lemma SatisfiesT123.t2_bound {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) :
    ∃ r : ℝ, r < 2 / 3 ∧ ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} →
      (b : ℝ) / (p n : ℝ) ≤ r := h.2.2

lemma SatisfiesT23.one_lt_p {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT23 p D) (n : ℕ) :
    1 < p n := h.1 n

lemma SatisfiesT23.step {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT23 p D) (n : ℕ) :
    SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n) := h.2.1 n

lemma SatisfiesT23.t2_bound {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT23 p D) :
    ∃ r : ℝ, r < 2 / 3 ∧ ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} →
      (b : ℝ) / (p n : ℝ) ≤ r := h.2.2

lemma SatisfiesT23Relaxed.one_lt_p {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT23Relaxed p D)
    (n : ℕ) : 1 < p n := h.1 n

lemma SatisfiesT23Relaxed.step {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT23Relaxed p D)
    (n : ℕ) : SatisfiesT2Step (p n) (D n) ∨ SatisfiesT3 (p n) (D n) := h.2.1 n

lemma SatisfiesT23Relaxed.t2_bound {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT23Relaxed p D) :
    ∀ n, ∀ a b : ℤ, 0 < a → a < b → D n = {0, a, b} → (b : ℝ) / (p n : ℝ) ≤ 2 / 3 := h.2.2

lemma SatisfiesT23.toRelaxed {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT23 p D) :
    SatisfiesT23Relaxed p D :=
  ⟨h.1, h.2.1, let ⟨_, hr, hbd⟩ := h.2.2; fun n a b ha hab hD ↦ (hbd n a b ha hab hD).trans hr.le⟩

lemma SatisfiesT23.toT123 {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT23 p D) :
    SatisfiesT123 p D :=
  ⟨h.1, fun n ↦ Or.inr (h.2.1 n), h.2.2⟩

/-- In condition **(T3)**, $2 \mid (p / \gcd(d, p))$ is equivalent to $2^{l+1} \mid p$. -/
theorem two_dvd_div_gcd_iff_pow_succ_dvd {p : ℤ} (hp : 0 < p) {d l d' : ℕ}
    (hd : d = 2 ^ l * d') (hodd : Odd d') :
    (2 : ℤ) ∣ (p / (Int.gcd (d : ℤ) p : ℤ)) ↔ (2 ^ (l + 1) : ℤ) ∣ p := by
  lift p to ℕ using hp.le
  have hgcd_eq : Int.gcd (d : ℤ) (p : ℤ) = Nat.gcd d p := by simp [Int.gcd]
  rw [hgcd_eq, ← Int.natCast_ediv]
  norm_cast
  have hdiv_dvd : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
  constructor
  · intro h2
    have h2g : 2 * Nat.gcd d p ∣ p := by
      rcases h2 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc p = Nat.gcd d p * (p / Nat.gcd d p) := (Nat.mul_div_cancel' hdiv_dvd).symm
        _ = Nat.gcd d p * (2 * k) := by rw [hk]
        _ = 2 * Nat.gcd d p * k := by ring
    have h2l_dvd_d : 2 ^ l ∣ d := ⟨d', hd⟩
    by_cases h2l_p : 2 ^ l ∣ p
    · have h2l_g : 2 ^ l ∣ Nat.gcd d p := Nat.dvd_gcd h2l_dvd_d h2l_p
      have hmul : 2 * 2 ^ l ∣ 2 * Nat.gcd d p := Nat.mul_dvd_mul_left 2 h2l_g
      rw [pow_succ']
      exact dvd_trans hmul h2g
    · exfalso
      have hfac : ∀ m : ℕ, m ≤ l → 2 ^ m ∣ p := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hm' : 2 ^ m ∣ p := ih (Nat.le_of_succ_le hm)
          have h2m_d : 2 ^ m ∣ d := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_succ_le hm)) h2l_dvd_d
          have h2m_g : 2 ^ m ∣ Nat.gcd d p := Nat.dvd_gcd h2m_d hm'
          rw [pow_succ']
          exact dvd_trans (Nat.mul_dvd_mul_left 2 h2m_g) h2g
      exact h2l_p (hfac l le_rfl)
  · intro h2lp
    have hgcd_dvd : Nat.gcd d p ∣ d := Nat.gcd_dvd_left d p
    have hpow_dvd_mul : 2 ^ (l + 1) ∣ Nat.gcd d p * (p / Nat.gcd d p) := by
      rwa [Nat.mul_div_cancel' hdiv_dvd]
    have hnot : ¬ 2 ^ (l + 1) ∣ Nat.gcd d p := by
      intro hdiv
      have hdiv_d : 2 ^ (l + 1) ∣ 2 ^ l * d' := hd ▸ dvd_trans hdiv hgcd_dvd
      rw [pow_succ] at hdiv_d
      have h2_d' : 2 ∣ d' := (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) l)).mp hdiv_d
      rcases hodd with ⟨k, rfl⟩; omega
    have h2_not_cop : ¬ Nat.Coprime 2 (p / Nat.gcd d p) := by
      intro hcop2
      have hcop_pow : Nat.Coprime (2 ^ (l + 1)) (p / Nat.gcd d p) := hcop2.pow_left (l + 1)
      exact hnot (hcop_pow.dvd_of_dvd_mul_right hpow_dvd_mul)
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).not_left.mp h2_not_cop

lemma SatisfiesT1.card_eq {p : ℤ} {D : Finset ℤ} (h : SatisfiesT1 p D) :
    3 < D.card ∧ (D.card : ℤ) ∣ p ∧ (D.card : ℤ) < p := by
  rcases h with ⟨N, hN, rfl, hdvd, hlt⟩
  have hc : ((Finset.range N).image Int.ofNat).card = N := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Finset.card_range]
  rw [hc]; exact ⟨hN, hdvd, hlt⟩

lemma SatisfiesT2Step.card_eq {p : ℤ} {D : Finset ℤ} (h : SatisfiesT2Step p D) :
    D.card = 3 ∧ (3 : ℤ) ∣ p := by
  rcases h with ⟨a, b, ha, hab, _, _, hdvd, rfl⟩
  refine ⟨?_, hdvd⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hab.ne]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega

lemma SatisfiesT3.card_eq {p : ℤ} {D : Finset ℤ} (h : SatisfiesT3 p D) :
    D.card = 2 ∧ (2 : ℤ) ∣ p := by
  rcases h with ⟨d, l, d', hd, hdp, hd_eq, hodd, hdvd, rfl⟩
  refine ⟨by rw [Finset.card_pair (by omega)], ?_⟩
  have hpow := (two_dvd_div_gcd_iff_pow_succ_dvd (by omega) hd_eq hodd).mp hdvd
  exact dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero l)) hpow

lemma SatisfiesT123.card_ge_two {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) (n : ℕ) :
    2 ≤ (D n).card := by
  rcases h.2.1 n with h1 | h2 | h3
  · have := h1.card_eq.1; omega
  · rw [h2.card_eq.1]; norm_num
  · rw [h3.card_eq.1]

lemma SatisfiesT123.nonempty {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) (n : ℕ) :
    (D n).Nonempty := Finset.card_pos.mp (by have := h.card_ge_two n; omega)

lemma SatisfiesT123.card_dvd_p {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) (n : ℕ) :
    ((D n).card : ℤ) ∣ p n := by
  rcases h.2.1 n with h1 | h2 | h3
  · exact h1.card_eq.2.1
  · rw [h2.card_eq.1]; exact h2.card_eq.2
  · rw [h3.card_eq.1]; exact h3.card_eq.2

lemma SatisfiesT123.card_le_p {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) (n : ℕ) :
    ((D n).card : ℤ) ≤ p n :=
  Int.le_of_dvd (by linarith [h.1 n]) (h.card_dvd_p n)

lemma SatisfiesT123.digit_mem_bounds {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D)
    (n : ℕ) {d : ℤ} (hd : d ∈ D n) : 0 ≤ d ∧ (d : ℝ) / (p n : ℝ) ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast (show (0 : ℤ) < p n by linarith [h.1 n])
  rcases h.2.1 n with ⟨N, _, hD, _, hNp⟩ | ⟨a, b, ha, hab, _, _, _, hD⟩ |
      ⟨d₀, _, _, hd₀, hd₀p, _, _, _, hD⟩
  · rw [hD] at hd; rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    refine ⟨Int.natCast_nonneg k, (div_le_one hp_pos).mpr ?_⟩
    exact_mod_cast (show (k : ℤ) ≤ p n by omega)
  · obtain ⟨r, hr, hbd⟩ := h.2.2
    have hbp : (b : ℝ) / (p n : ℝ) ≤ 1 := (hbd n a b ha hab hD).trans (by linarith)
    rw [hD] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨le_rfl, by simp⟩
    · exact ⟨ha.le, le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hab.le) hp_pos.le) hbp⟩
    · exact ⟨(lt_trans ha hab).le, hbp⟩
  · rw [hD] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact ⟨le_rfl, by simp⟩
    · exact ⟨Int.natCast_nonneg d₀, (div_le_one hp_pos).mpr (by exact_mod_cast hd₀p.le)⟩

lemma SatisfiesT123.infiniteConvExists {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (h : SatisfiesT123 p D) :
    InfiniteConvExists (moranFactor p D) := by
  refine infiniteConvExists_moranFactor
    (fun k ↦ by rw [abs_of_pos (by linarith [h.1 k])]; linarith [h.1 k])
    h.nonempty zero_le_one fun k d hd ↦ ?_
  have ⟨hd0, hdp⟩ := h.digit_mem_bounds k hd
  have hp0 : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast (show (0 : ℤ) < p k by linarith [h.1 k])
  rwa [abs_of_nonneg (by exact_mod_cast hd0), abs_of_pos hp0]

lemma SatisfiesT23Relaxed.digit_mem_bounds {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (h : SatisfiesT23Relaxed p D) (n : ℕ) {d : ℤ} (hd : d ∈ D n) :
    0 ≤ d ∧ (d : ℝ) / (p n : ℝ) ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast (show (0 : ℤ) < p n by linarith [h.1 n])
  rcases h.2.1 n with ⟨a, b, ha, hab, _, _, _, hD⟩ | ⟨d₀, _, _, _, hd₀p, _, _, _, hD⟩
  · have hbp : (b : ℝ) / (p n : ℝ) ≤ 1 := (h.2.2 n a b ha hab hD).trans (by norm_num)
    rw [hD] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨le_rfl, by simp⟩
    · exact ⟨ha.le, le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hab.le) hp_pos.le) hbp⟩
    · exact ⟨(lt_trans ha hab).le, hbp⟩
  · rw [hD] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact ⟨le_rfl, by simp⟩
    · exact ⟨Int.natCast_nonneg d₀, (div_le_one hp_pos).mpr (by exact_mod_cast hd₀p.le)⟩

lemma SatisfiesT23Relaxed.nonempty {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (h : SatisfiesT23Relaxed p D) (n : ℕ) : (D n).Nonempty := by
  rcases h.2.1 n with h2 | h3
  · exact Finset.card_pos.mp (by rw [h2.card_eq.1]; norm_num)
  · exact Finset.card_pos.mp (by rw [h3.card_eq.1]; norm_num)

lemma SatisfiesT23Relaxed.infiniteConvExists {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (h : SatisfiesT23Relaxed p D) : InfiniteConvExists (moranFactor p D) := by
  refine infiniteConvExists_moranFactor
    (fun k ↦ by rw [abs_of_pos (by linarith [h.1 k])]; linarith [h.1 k])
    h.nonempty zero_le_one fun k d hd ↦ ?_
  have ⟨hd0, hdp⟩ := h.digit_mem_bounds k hd
  have hp0 : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast (show (0 : ℤ) < p k by linarith [h.1 k])
  rwa [abs_of_nonneg (by exact_mod_cast hd0), abs_of_pos hp0]

/-! ### 4. Centered Digit Sets and Dual-Tower Spectrum Construction -/

/-- Centered digit set
$\mathcal{D}^*_N = \{-\lfloor N/2 \rfloor, \dots, N - 1 - \lfloor N/2 \rfloor\}$. -/
def centeredDigits (N : ℕ) : Finset ℤ :=
  Finset.Ico (-((N / 2 : ℕ) : ℤ)) ((N : ℤ) - ((N / 2 : ℕ) : ℤ))

lemma centeredDigits_def (N : ℕ) :
    centeredDigits N = Finset.Ico (-((N / 2 : ℕ) : ℤ)) ((N : ℤ) - ((N / 2 : ℕ) : ℤ)) := by rfl

@[simp] lemma card_centeredDigits (N : ℕ) : (centeredDigits N).card = N := by
  rw [centeredDigits_def, Int.card_Ico]; omega

lemma zero_mem_centeredDigits {N : ℕ} (hN : 0 < N) : (0 : ℤ) ∈ centeredDigits N := by
  rw [centeredDigits_def, Finset.mem_Ico]; omega

lemma abs_le_half_of_mem_centeredDigits {N : ℕ} {a : ℤ} (ha : a ∈ centeredDigits N) :
    |(a : ℝ)| ≤ (N : ℝ) / 2 := by
  rw [centeredDigits_def, Finset.mem_Ico] at ha
  have h1 : -(N : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (show -(N : ℤ) ≤ 2 * a by omega)
  have h2 : 2 * (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 * a ≤ (N : ℤ) by omega)
  rw [abs_le]; constructor <;> linarith

/-- The 2-adic valuation $l_n$ of the unique nonzero element $d_n$ of a two-element set
$\mathcal{D}_n = \{0, d_n\}$ (returns `0` if `#D ≠ 2`). -/
def twoPowVal (D : Finset ℤ) : ℕ :=
  Nat.factorization ((D.erase 0).sum id).natAbs 2

lemma twoPowVal_pair {d l d' : ℕ} (hd : 0 < d) (heq : d = 2 ^ l * d') (hodd : Odd d') :
    twoPowVal {0, (d : ℤ)} = l := by
  have hne : (d : ℤ) ≠ 0 := by omega
  have her : ({0, (d : ℤ)} : Finset ℤ).erase 0 = {(d : ℤ)} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx0, rfl | rfl⟩
      · exact absurd rfl hx0
      · rfl
    · rintro rfl; exact ⟨hne, Or.inr rfl⟩
  rw [twoPowVal, her, Finset.sum_singleton, id_eq, Int.natAbs_natCast, heq]
  have hd'_ne : d' ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
  rw [Nat.factorization_mul (pow_ne_zero l two_ne_zero) hd'_ne, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have h0 : d'.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by rcases hodd with ⟨k, rfl⟩; omega)
  omega

/-- Stepwise integer dual set $L_k \subseteq \mathbb{Z}$ for **(T1)–(T3)** with $0 \in L_k$,
satisfying $P_k L_k = P_{k+1} \mathcal{C}_k$ as in \eqref{1.8}. -/
def paperDual (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (σ : ℕ → ℤ) (k : ℕ) : Finset ℤ :=
  if (D k).card = 2 then
    {0, σ k * (p k / (2 ^ (1 + twoPowVal (D k)) : ℤ))}
  else if (D k).card = 3 then
    {0, p k / 3, -(p k / 3)}
  else
    (centeredDigits (D k).card).image (fun a ↦ a * (p k / ((D k).card : ℤ)))

lemma paperDual_of_card_two {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ} {k : ℕ}
    (hk : (D k).card = 2) :
    paperDual p D σ k = {0, σ k * (p k / (2 ^ (1 + twoPowVal (D k)) : ℤ))} := by
  simp [paperDual, hk]

lemma paperDual_of_card_three {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ} {k : ℕ}
    (hk : (D k).card = 3) :
    paperDual p D σ k = {0, p k / 3, -(p k / 3)} := by
  simp [paperDual, hk]

lemma paperDual_of_card_gt_three {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ} {k : ℕ}
    (hk : 3 < (D k).card) :
    paperDual p D σ k =
      (centeredDigits (D k).card).image (fun a ↦ a * (p k / ((D k).card : ℤ))) := by
  have h2 : (D k).card ≠ 2 := by omega
  have h3 : (D k).card ≠ 3 := by omega
  simp [paperDual, h2, h3]

lemma zero_mem_paperDual {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (hD : ∀ k, (D k).Nonempty)
    (σ : ℕ → ℤ) (k : ℕ) : (0 : ℤ) ∈ paperDual p D σ k := by
  unfold paperDual
  split_ifs with h2 h3
  · simp
  · simp
  · exact Finset.mem_image.mpr ⟨0, zero_mem_centeredDigits (hD k).card_pos, by simp⟩

/-- Finite dual-tower spectrum $\Lambda_n = \sum_{k=0}^{n-1} P_k L_k \subseteq \mathbb{Z}$. -/
def towerSpectrumFinset (p : ℕ → ℤ) (L : ℕ → Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | n + 1 => (towerSpectrumFinset p L n).biUnion fun lam ↦
      (L n).image fun l ↦ lam + scaleProd p n * l

@[simp] lemma towerSpectrumFinset_zero (p : ℕ → ℤ) (L : ℕ → Finset ℤ) :
    towerSpectrumFinset p L 0 = {0} := by rfl

lemma towerSpectrumFinset_succ (p : ℕ → ℤ) (L : ℕ → Finset ℤ) (n : ℕ) :
    towerSpectrumFinset p L (n + 1) =
      (towerSpectrumFinset p L n).biUnion fun lam ↦
        (L n).image fun l ↦ lam + scaleProd p n * l := by rfl

lemma towerSpectrumFinset_subset_succ {p : ℕ → ℤ} {L : ℕ → Finset ℤ}
    (h0 : ∀ k, (0 : ℤ) ∈ L k) (n : ℕ) :
    towerSpectrumFinset p L n ⊆ towerSpectrumFinset p L (n + 1) := fun lam hlam ↦ by
  rw [towerSpectrumFinset_succ, Finset.mem_biUnion]
  exact ⟨lam, hlam, Finset.mem_image.mpr ⟨0, h0 n, by ring⟩⟩

lemma towerSpectrumFinset_mono {p : ℕ → ℤ} {L : ℕ → Finset ℤ}
    (h0 : ∀ k, (0 : ℤ) ∈ L k) {m n : ℕ} (hmn : m ≤ n) :
    towerSpectrumFinset p L m ⊆ towerSpectrumFinset p L n := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (towerSpectrumFinset_subset_succ h0 _)

lemma zero_mem_towerSpectrumFinset {p : ℕ → ℤ} {L : ℕ → Finset ℤ}
    (h0 : ∀ k, (0 : ℤ) ∈ L k) (n : ℕ) : (0 : ℤ) ∈ towerSpectrumFinset p L n :=
  towerSpectrumFinset_mono h0 (Nat.zero_le n) (by simp)

/-- Infinite dual-tower spectrum $\Lambda = \bigcup_{n=0}^\infty \Lambda_n$ embedded in
`EuclideanSpace ℝ (Fin 1)`. -/
def towerSpectrum (p : ℕ → ℤ) (L : ℕ → Finset ℤ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ n : ℕ, (fun k : ℤ ↦ vec1 (k : ℝ)) '' (towerSpectrumFinset p L n : Set ℤ)

lemma towerSpectrum_def (p : ℕ → ℤ) (L : ℕ → Finset ℤ) :
    towerSpectrum p L =
      ⋃ n : ℕ, (fun k : ℤ ↦ vec1 (k : ℝ)) '' (towerSpectrumFinset p L n : Set ℤ) := by rfl

/-- The paper's finite spectrum $\Lambda_n^{\sigma,\alpha}$ from \eqref{1.8}. -/
def paperLambdaFinset (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (σ : ℕ → ℤ) (n : ℕ) : Finset ℤ :=
  towerSpectrumFinset p (paperDual p D σ) n

/-- The paper's countable spectrum $\Lambda^{\sigma,\alpha} = \bigcup_{n} \Lambda_n^{\sigma,\alpha}$
from \eqref{1.8}–(1.9). -/
def paperLambda (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (σ : ℕ → ℤ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  towerSpectrum p (paperDual p D σ)

lemma paperLambdaFinset_def (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (σ : ℕ → ℤ) (n : ℕ) :
    paperLambdaFinset p D σ n = towerSpectrumFinset p (paperDual p D σ) n := by rfl

lemma paperLambda_def (p : ℕ → ℤ) (D : ℕ → Finset ℤ) (σ : ℕ → ℤ) :
    paperLambda p D σ = towerSpectrum p (paperDual p D σ) := by rfl

/-- Characterization of elements of `towerSpectrumFinset p L n` as finite sums
$\sum_{k=0}^{n-1} P_k l_k$ with $l_k \in L_k$. -/
theorem mem_towerSpectrumFinset_iff {p : ℕ → ℤ} {L : ℕ → Finset ℤ} {n : ℕ} {lam : ℤ} :
    lam ∈ towerSpectrumFinset p L n ↔
      ∃ c : ℕ → ℤ, (∀ k < n, c k ∈ L k) ∧ lam = ∑ k ∈ Finset.range n, scaleProd p k * c k := by
  induction n generalizing lam with
  | zero =>
    simp only [towerSpectrumFinset_zero, Finset.mem_singleton, Finset.range_zero, Finset.sum_empty]
    exact ⟨fun h ↦ ⟨fun _ ↦ 0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  | succ n ih =>
    rw [towerSpectrumFinset_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨lam', hlam', hl⟩
      rcases Finset.mem_image.mp hl with ⟨l, hlL, rfl⟩
      rcases ih.mp hlam' with ⟨c, hc, rfl⟩
      refine ⟨fun k ↦ if k = n then l else c k, fun k hk ↦ ?_, ?_⟩
      · by_cases hkn : k = n
        · subst hkn; simpa using hlL
        · simp only [hkn, ↓reduceIte]; exact hc k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn)
      · rw [Finset.sum_range_succ]
        simp only [↓reduceIte]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ n := (Finset.mem_range.mp hk).ne
        simp [hne]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨∑ k ∈ Finset.range n, scaleProd p k * c k,
        ih.mpr ⟨c, fun k hk ↦ hc k (Nat.lt_succ_of_lt hk), rfl⟩,
        Finset.mem_image.mpr ⟨c n, hc n (Nat.lt_succ_self n), ?_⟩⟩
      rw [Finset.sum_range_succ]

end Papers.arxiv_2404_18690
