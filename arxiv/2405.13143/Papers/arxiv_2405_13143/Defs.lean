module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance
public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.RealKrawtchouk
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Fourier/Krawtchouk Foundations

This module defines the shared objects for the formalization of
"Pseudorandomness, symmetry, smoothing: I" (`arXiv:2405.13143`), built directly on
`Cslib.BitString`, `Cslib.Probability.PMF`, `TauCeti.krawtchouk`, and `Real.krawtchoukEval`:

- The signed coordinate sum `signSum x = ∑ i, signVal (x i) = n - 2 * weight x` corresponding to
  $1^T x$ on $\{-1, 1\}^n$ (with `false ↦ +1`, `true ↦ -1`, and Boolean addition `+` corresponding
  to coordinatewise multiplication).
- Real-valued symmetric functions (`IsSymmetricFun`) and symmetric distributions
  (`IsSymmetricDist`), together with `fact:coeff-sym-fcn` and
  `claim:sym-close-to-bin-implies-non-sym-close`.
- Coordinatewise XOR convolution `convolve` and the $\rho$-correlated noise distribution
  `noiseDist` ($N_\rho$), bridged to `Cslib.BitString.noiseOp`.
- Uniform weight-layer distributions `uniformWeightLayer` ($W_w$) and their bias formula
  `claim:bias-unif-weight` via normalized binary Krawtchouk evaluations `normKrawtchouk`.
- Fundamental identities for binary Krawtchouk polynomials: subset-sum representation,
  complement symmetry, orthogonality, duality, and conditioning distance
  (`dist_conditioning`, `fact:tvd-conditioning`).
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators Cslib.Probability.PMF

/-! ### Signed coordinate sum `1^T x` -/

/-- The signed coordinate sum `1^T x = ∑ i, signVal (x i)` of a bit string `x : ι → Bool`,
reading `false` as `+1` and `true` as `-1`. -/
@[expose] def signSum {ι : Type*} [Fintype ι] (x : ι → Bool) : ℝ :=
  ∑ i, signVal (x i)

/-- Expansion of `signSum` as a sum of `±1` coordinate signs. -/
theorem signSum_eq_sum {ι : Type*} [Fintype ι] (x : ι → Bool) :
    signSum x = ∑ i, signVal (x i) := rfl

/-- `signSum x` equals `|ι| - 2 * weight x`. -/
theorem signSum_eq_card_sub_two_mul_weight {ι : Type*} [Fintype ι] (x : ι → Bool) :
    signSum x = (Fintype.card ι : ℝ) - 2 * (weight x : ℝ) := by
  have h (i : ι) : signVal (x i) = 1 - 2 * ((x i).toNat : ℝ) := by
    cases x i <;> norm_num
  simp only [signSum, h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← mul_sum, weight_eq_sum_toNat, Nat.cast_sum]

/-- On `BitString n`, `signSum x = n - 2 * weight x`. -/
theorem signSum_fin {n : ℕ} (x : BitString n) :
    signSum x = (n : ℝ) - 2 * (weight x : ℝ) := by
  simpa using signSum_eq_card_sub_two_mul_weight x

/-- `|signSum x| ≤ |ι|`. -/
theorem abs_signSum_le {ι : Type*} [Fintype ι] (x : ι → Bool) :
    |signSum x| ≤ Fintype.card ι := by
  calc |signSum x|
      ≤ ∑ i : ι, |signVal (x i)| := abs_sum_le_sum_abs _ _
    _ = Fintype.card ι := by simp

/-- Complementing every bit negates `signSum`. -/
theorem signSum_not {ι : Type*} [Fintype ι] (x : ι → Bool) :
    signSum (fun i => !x i) = -signSum x := by
  simp only [signSum, signVal_not, sum_neg_distrib]

/-- Relabelling coordinates preserves `signSum`. -/
theorem signSum_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (x : ι → Bool) :
    signSum (x ∘ e) = signSum x :=
  Equiv.sum_comp e fun i => signVal (x i)

/-- `signSum` is the sum of the degree-1 characters. -/
theorem signSum_eq_sum_chi {ι : Type*} [Fintype ι] (x : ι → Bool) :
    signSum x = ∑ i : ι, chi ℝ {i} x := by
  simp [signSum, chi_singleton]

/-- `signSum` has Fourier degree at most `1`. -/
theorem signSum_mem_lowDegree {ι : Type*} [Fintype ι] :
    (signSum : (ι → Bool) → ℝ) ∈ lowDegree ℝ ι 1 := by
  have h : (signSum : (ι → Bool) → ℝ) = ∑ i : ι, chi ℝ {i} := funext fun x => by
    simp [signSum_eq_sum_chi]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => by simpa using chi_mem_lowDegree (F := ℝ) {i}

/-- Weight of a bit string `x : BitString n` as an element of `Fin (n + 1)`. -/
@[expose] def weightFin {n : ℕ} (x : BitString n) : Fin (n + 1) :=
  ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩

@[simp] theorem weightFin_val {n : ℕ} (x : BitString n) : (weightFin x : ℕ) = weight x := rfl

/-! ### Symmetric real functions and symmetric distributions -/

/-- A real-valued function on `BitString n` is symmetric if it depends only on the Hamming weight
(equivalently, on `signSum x`). -/
@[expose] def IsSymmetricFun {n : ℕ} (f : BitString n → ℝ) : Prop :=
  ∀ x y : BitString n, weight x = weight y → f x = f y

/-- A symmetric Boolean function read as `0`/`1` is a symmetric real function. -/
theorem isSymmetricFun_bitVal {n : ℕ} {f : BooleanFunction n} (hf : f.IsSymmetric) :
    IsSymmetricFun (fun x => bitVal ℝ (f x)) :=
  fun x y h => congrArg (bitVal ℝ) (hf x y h)

/-- A symmetric Boolean function read as `±1` is a symmetric real function. -/
theorem isSymmetricFun_signVal {n : ℕ} {f : BooleanFunction n} (hf : f.IsSymmetric) :
    IsSymmetricFun (fun x => signVal (f x)) :=
  fun x y h => congrArg signVal (hf x y h)

/-- A symmetric real function factors through the Hamming weight. -/
theorem IsSymmetricFun.exists_eq_comp_weight {n : ℕ} {f : BitString n → ℝ}
    (hf : IsSymmetricFun f) : ∃ g : ℕ → ℝ, ∀ x : BitString n, f x = g (weight x) := by
  classical
  refine ⟨fun w => if h : ∃ x : BitString n, weight x = w then f h.choose else 0, fun x => ?_⟩
  have hx : ∃ y : BitString n, weight y = weight x := ⟨x, rfl⟩
  simp only [hx, ↓reduceDIte]
  exact hf x hx.choose hx.choose_spec.symm

/-- A symmetric real function is invariant under coordinate permutations. -/
theorem IsSymmetricFun.comp_equiv {n : ℕ} {f : BitString n → ℝ} (hf : IsSymmetricFun f)
    (e : Equiv.Perm (Fin n)) (x : BitString n) : f (fun j => x (e.symm j)) = f x :=
  hf _ _ (weight_comp_equiv x e.symm)

/-- A symmetric real function has identical Fourier coefficients on all sets of the same size. -/
theorem IsSymmetricFun.fourierCoeff_eq_of_card_eq {n : ℕ} {f : BitString n → ℝ}
    (hf : IsSymmetricFun f) {S T : Finset (Fin n)} (hST : #S = #T) :
    fourierCoeff f S = fourierCoeff f T := by
  classical
  have hSTc : #(Sᶜ : Finset (Fin n)) = #(Tᶜ : Finset (Fin n)) := by
    rw [card_compl, card_compl, hST]
  let e1 : {i // i ∈ S} ≃ {i // i ∈ T} := Fintype.equivOfCardEq (by simpa using hST)
  let e2 : {i // i ∉ S} ≃ {i // i ∉ T} := Fintype.equivOfCardEq (by
    simpa [Fintype.card_subtype_compl] using congrArg (Fintype.card (Fin n) - ·) hST)
  let e : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  have hmap : S.map e.toEmbedding = T := by
    ext j
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp [e, hi]
    · intro hj
      refine ⟨(e1.symm ⟨j, hj⟩ : Fin n), (e1.symm ⟨j, hj⟩).2, ?_⟩
      simp [e]
  have hfc := fourierCoeff_comp_arrowCongr e f S
  rw [hmap] at hfc
  rw [← hfc]
  exact congrArg (fun g => fourierCoeff g S) (funext fun y => (hf.comp_equiv e y).symm)

/-- **Fact (`fact:coeff-sym-fcn`)**: for any symmetric function `f : BitString n → ℝ` bounded by `1`
in absolute value, every level-`ℓ` Fourier coefficient satisfies `|f̂(S)| ≤ C(n, |S|)^(-1/2)`. -/
theorem IsSymmetricFun.fourierCoeff_sq_le {n : ℕ} {f : BitString n → ℝ}
    (hf : IsSymmetricFun f) (hbd : ∀ x, |f x| ≤ 1) (S : Finset (Fin n)) :
    fourierCoeff f S ^ 2 ≤ (n.choose #S : ℝ)⁻¹ := by
  have hchoose_pos : (0 : ℝ) < (n.choose #S : ℝ) := by
    exact_mod_cast Nat.choose_pos (by simpa using card_le_univ S)
  rw [← one_div, le_div_iff₀ hchoose_pos]
  have hsum := sum_fourierCoeff_sq_le_one_of_abs_le_one hbd
    ((univ : Finset (Fin n)).powersetCard #S)
  have hconst : ∑ T ∈ (univ : Finset (Fin n)).powersetCard #S, fourierCoeff f T ^ 2 =
      (n.choose #S : ℝ) * fourierCoeff f S ^ 2 := by
    rw [sum_congr rfl fun T hT => by
      rw [hf.fourierCoeff_eq_of_card_eq (mem_powersetCard.1 hT).2],
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst, mul_comm] at hsum
  exact hsum

/-- **Fact (`fact:coeff-sym-fcn`, absolute value form)**: for any symmetric function `f` with
`|f x| ≤ 1`, `|f̂(S)| ≤ (√C(n, |S|))⁻¹`. -/
theorem IsSymmetricFun.abs_fourierCoeff_le {n : ℕ} {f : BitString n → ℝ}
    (hf : IsSymmetricFun f) (hbd : ∀ x, |f x| ≤ 1) (S : Finset (Fin n)) :
    |fourierCoeff f S| ≤ (Real.sqrt (n.choose #S : ℝ))⁻¹ := by
  have h := hf.fourierCoeff_sq_le hbd S
  have hsqrt := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_inv] at hsqrt

/-- A distribution on `BitString n` is symmetric if its mass depends only on Hamming weight. -/
@[expose] def IsSymmetricDist {n : ℕ} (D : PMF (BitString n)) : Prop :=
  ∀ x y : BitString n, weight x = weight y → D x = D y

/-- The uniform distribution on `BitString n` is symmetric. -/
theorem isSymmetricDist_uniformOfFintype (n : ℕ) :
    IsSymmetricDist (uniformOfFintype (BitString n)) :=
  fun _ _ _ => by simp [uniformOfFintype_apply]

/-- The real mass function of a symmetric distribution is a symmetric real function. -/
theorem IsSymmetricDist.toReal_isSymmetricFun {n : ℕ} {D : PMF (BitString n)}
    (hD : IsSymmetricDist D) : IsSymmetricFun (fun x => (D x).toReal) :=
  fun x y h => congrArg ENNReal.toReal (hD x y h)

/-- A symmetric distribution has identical parity bias on all subsets of the same cardinality. -/
theorem IsSymmetricDist.bias_eq_of_card_eq {n : ℕ} {D : PMF (BitString n)}
    (hD : IsSymmetricDist D) {S T : Finset (Fin n)} (hST : #S = #T) :
    bias D S = bias D T := by
  have h (U : Finset (Fin n)) : bias D U = 2 ^ n * fourierCoeff (fun x => (D x).toReal) U := by
    rw [fourierCoeff_eq_sum, Fintype.card_fin, mul_div_cancel₀ _ (by positivity)]
    rfl
  rw [h S, h T, hD.toReal_isSymmetricFun.fourierCoeff_eq_of_card_eq hST]

/-- **Claim (`claim:sym-close-to-bin-implies-non-sym-close`, general form)**: the statistical
distance between two symmetric distributions equals the statistical distance between their
Hamming-weight distributions. -/
theorem IsSymmetricDist.dist_eq_dist_map_weightFin {n : ℕ} {D₁ D₂ : PMF (BitString n)}
    (h₁ : IsSymmetricDist D₁) (h₂ : IsSymmetricDist D₂) :
    dist D₁ D₂ = dist (D₁.map weightFin) (D₂.map weightFin) := by
  classical
  rw [dist_eq, dist_eq]
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := weightFin) (t := (univ : Finset (Fin (n + 1))))
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun w _ => ?_
  have hne : (weightLayer n w.1).Nonempty := weightLayer_nonempty (Nat.lt_succ_iff.mp w.2)
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀w : weight x₀ = w.1 := mem_weightLayer.1 hx₀
  have hfilt : (univ.filter fun x : BitString n => weightFin x = w) = weightLayer n w.1 := by
    ext x
    simp [weightLayer, Fin.ext_iff]
  have hsum_abs : ∑ x ∈ weightLayer n w.1, |(D₁ x).toReal - (D₂ x).toReal| =
      (n.choose w.1 : ℝ) * |(D₁ x₀).toReal - (D₂ x₀).toReal| := by
    rw [sum_congr rfl fun x hx => by
      have hw : weight x = weight x₀ := (mem_weightLayer.1 hx).trans hx₀w.symm
      rw [h₁ x x₀ hw, h₂ x x₀ hw], sum_const, card_weightLayer, nsmul_eq_mul]
  have hfilt' : (univ.filter fun a : BitString n => w = weightFin a) = weightLayer n w.1 := by
    ext x
    simp [weightLayer, Fin.ext_iff, eq_comm]
  have hmap (D : PMF (BitString n)) (hD : IsSymmetricDist D) :
      ((D.map weightFin) w).toReal = (n.choose w.1 : ℝ) * (D x₀).toReal := by
    rw [map_apply_toReal, ← sum_filter, hfilt', sum_congr rfl fun x hx => by
      rw [hD x x₀ ((mem_weightLayer.1 hx).trans hx₀w.symm)],
      sum_const, card_weightLayer, nsmul_eq_mul]
  rw [hfilt, hsum_abs, hmap D₁ h₁, hmap D₂ h₂, ← mul_sub, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (n.choose w.1 : ℝ) from Nat.cast_nonneg _)]

/-- **Claim (`claim:sym-close-to-bin-implies-non-sym-close`)**: if a symmetric distribution `D`
has weight distribution `ε`-close to the binomial (uniform weight) distribution, then `D` is
`ε`-close to uniform. -/
theorem IsSymmetricDist.dist_uniform_le_of_dist_weightFin_le {n : ℕ} {D : PMF (BitString n)}
    (hD : IsSymmetricDist D) {ε : ℝ}
    (h : dist (D.map weightFin) ((uniformOfFintype (BitString n)).map weightFin) ≤ ε) :
    dist D (uniformOfFintype (BitString n)) ≤ ε := by
  rwa [hD.dist_eq_dist_map_weightFin (isSymmetricDist_uniformOfFintype n)]

/-! ### Convolution (`D₁ · D₂`) and noise distribution `N_ρ` -/

/-- Coordinatewise XOR convolution `D₁ · D₂` of two independent distributions on `ι → Bool`
(which corresponds to coordinatewise product on `{-1, 1}^n`). -/
@[expose] noncomputable def convolve {ι : Type*}
    (D₁ D₂ : PMF (ι → Bool)) : PMF (ι → Bool) :=
  D₁.bind fun x => D₂.map fun y => x + y

/-- Expectation of a score under `convolve D₁ D₂`. -/
theorem sum_convolve_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (D₁ D₂ : PMF (ι → Bool))
    (f : (ι → Bool) → ℝ) :
    ∑ z, (convolve D₁ D₂ z).toReal * f z =
      ∑ x, ∑ y, (D₁ x).toReal * (D₂ y).toReal * f (x + y) := by
  rw [convolve, sum_bind_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_map_mul, mul_sum]
  exact sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

/-- Pointwise mass of `convolve D₁ D₂`. -/
theorem convolve_apply_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] (D₁ D₂ : PMF (ι → Bool))
    (z : ι → Bool) :
    (convolve D₁ D₂ z).toReal = ∑ x, (D₁ x).toReal * (D₂ (x + z)).toReal := by
  rw [convolve, bind_apply_toReal]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [map_apply_toReal, sum_eq_single (x + z)]
  · have hxz : x + (x + z) = z := by
      ext i
      simp only [Pi.add_apply]
      cases x i <;> cases z i <;> decide
    simp [hxz]
  · intro y _ hy
    have hne : z ≠ x + y := by
      intro hxy
      apply hy
      ext i
      have hi := congrFun hxy i
      simp only [Pi.add_apply] at hi ⊢
      revert hi
      cases x i <;> cases y i <;> cases z i <;> decide
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

/-- Convolution is commutative. -/
theorem convolve_comm {ι : Type*} [Finite ι] (D₁ D₂ : PMF (ι → Bool)) :
    convolve D₁ D₂ = convolve D₂ D₁ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  rw [convolve_apply_toReal, convolve_apply_toReal]
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun x => ?_
  have h1 : z + x + z = x := by
    ext i
    simp only [Pi.add_apply]
    cases x i <;> cases z i <;> decide
  simp only [Equiv.coe_addLeft, h1, add_comm x z, mul_comm]

/-- Convolution is associative. -/
theorem convolve_assoc {ι : Type*} (D₁ D₂ D₃ : PMF (ι → Bool)) :
    convolve (convolve D₁ D₂) D₃ = convolve D₁ (convolve D₂ D₃) := by
  simp only [convolve, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def,
    PMF.map_comp, add_assoc]

/-- Parity bias of a convolution is the product of parity biases. -/
theorem bias_convolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D₁ D₂ : PMF (ι → Bool)) (S : Finset ι) :
    bias (convolve D₁ D₂) S = bias D₁ S * bias D₂ S := by
  rw [bias, sum_convolve_mul, bias, bias, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [chi_add]
  ring

/-- Convolving any distribution with the uniform distribution gives the uniform distribution. -/
theorem convolve_uniformOfFintype_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) :
    convolve D (uniformOfFintype (ι → Bool)) = uniformOfFintype (ι → Bool) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  rw [convolve_apply_toReal]
  simp only [uniformOfFintype_apply, ← sum_mul, sum_toReal, one_mul]

/-- Convolving on the left with uniform gives uniform. -/
theorem convolve_uniformOfFintype_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) :
    convolve (uniformOfFintype (ι → Bool)) D = uniformOfFintype (ι → Bool) := by
  rw [convolve_comm, convolve_uniformOfFintype_right]

/-- Convolution does not increase statistical distance in the first argument. -/
theorem dist_convolve_le_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D₁ D₂ D : PMF (ι → Bool)) :
    dist (convolve D₁ D) (convolve D₂ D) ≤ dist D₁ D₂ :=
  dist_bind_le D₁ D₂ (fun x => D.map (fun y => x + y))

/-- Convolution does not increase statistical distance in the second argument. -/
theorem dist_convolve_le_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D₁ D₂ : PMF (ι → Bool)) :
    dist (convolve D D₁) (convolve D D₂) ≤ dist D₁ D₂ := by
  rw [convolve_comm D D₁, convolve_comm D D₂]
  exact dist_convolve_le_left D₁ D₂ D

/-- Convolution of symmetric distributions is symmetric. -/
theorem IsSymmetricDist.convolve {n : ℕ} {D₁ D₂ : PMF (BitString n)}
    (h₁ : IsSymmetricDist D₁) (h₂ : IsSymmetricDist D₂) :
    IsSymmetricDist (convolve D₁ D₂) := by
  intro x y hxy
  let e1 : {i // x i = true} ≃ {i // y i = true} :=
    Fintype.equivOfCardEq (by rw [← weight_eq_card_subtype, ← weight_eq_card_subtype, hxy])
  let e2 : {i // x i ≠ true} ≃ {i // y i ≠ true} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype_compl, ← weight_eq_card_subtype, hxy])
  let e : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun i => x i = true)).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun i => y i = true)))
  have hxe : (fun j => x (e.symm j)) = y := by
    funext j
    by_cases hj : y j = true
    · have h1 : e.symm j = (e1.symm ⟨j, hj⟩ : Fin n) := by simp [e, hj]
      rw [h1, (e1.symm ⟨j, hj⟩).2, hj]
    · have h1 : e.symm j = (e2.symm ⟨j, hj⟩ : Fin n) := by simp [e, hj]
      have hx' : x (e2.symm ⟨j, hj⟩ : Fin n) = false :=
        Bool.eq_false_iff.2 (e2.symm ⟨j, hj⟩).2
      have hy' : y j = false := Bool.eq_false_iff.2 hj
      rw [h1, hx', hy']
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  rw [convolve_apply_toReal, convolve_apply_toReal]
  let E : BitString n ≃ BitString n := e.arrowCongr (Equiv.refl Bool)
  refine Fintype.sum_equiv E _ _ fun u => ?_
  have hEu : E u = fun j => u (e.symm j) := rfl
  have hEu_add : E u + y = fun j => (u + x) (e.symm j) := by
    funext j
    rw [Pi.add_apply, hEu, ← hxe]
    rfl
  rw [hEu_add, h₁ (E u) u (weight_comp_equiv u e.symm),
    h₂ (fun j => (u + x) (e.symm j)) (u + x) (weight_comp_equiv (u + x) e.symm)]

/-- Convolving a `k`-wise independent distribution with any distribution remains `k`-wise
independent. -/
theorem IsKWiseIndependent.convolve_left {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {D₁ : PMF (ι → Bool)} (h₁ : IsKWiseIndependent k D₁) (D₂ : PMF (ι → Bool)) :
    IsKWiseIndependent k (convolve D₁ D₂) := by
  intro S hS hSk
  have h0 : bias D₁ S = 0 := abs_nonpos_iff.1 (h₁ S hS hSk)
  rw [bias_convolve, h0, zero_mul, abs_zero]

/-- Convolving an `ε`-biased distribution with any distribution remains `ε`-biased. -/
theorem IsSmallBias.convolve_left {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ}
    {D₁ : PMF (ι → Bool)} (h₁ : IsSmallBias ε D₁) (D₂ : PMF (ι → Bool)) :
    IsSmallBias ε (convolve D₁ D₂) := by
  intro S hS
  rw [bias_convolve, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias_le_one D₂ S)).trans (h₁ S hS)

/-- The `ρ`-correlated noise distribution `N_ρ` on `ι → Bool` (valid for `-1 ≤ ρ ≤ 1`): each
coordinate is independently `true` (`-1`) with probability `(1 - ρ) / 2` and `false` (`+1`) with
probability `(1 + ρ) / 2`. -/
noncomputable def noiseDist (ι : Type*) [Fintype ι] (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    PMF (ι → Bool) := by
  classical
  exact PMF.ofFintype (fun x => ENNReal.ofReal (bernoulliWeight ((1 - ρ) / 2) x)) (by
    have hnn (x : ι → Bool) : 0 ≤ bernoulliWeight ((1 - ρ) / 2) x :=
      prod_nonneg fun i _ => by split_ifs <;> linarith
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x)]
    have hsum : ∑ x : ι → Bool, bernoulliWeight ((1 - ρ) / 2) x = 1 := by
      simpa [bernoulliAverage] using bernoulliAverage_const (ι := ι) ((1 - ρ) / 2) 1
    rw [hsum, ENNReal.ofReal_one])

/-- Real mass of `noiseDist` is `bernoulliWeight ((1 - ρ) / 2)`. -/
theorem noiseDist_apply_toReal {ι : Type*} [Fintype ι] (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → Bool) :
    (noiseDist ι ρ hρ0 hρ1 x).toReal = bernoulliWeight ((1 - ρ) / 2) x := by
  have hnn : 0 ≤ bernoulliWeight ((1 - ρ) / 2) x :=
    prod_nonneg fun i _ => by split_ifs <;> linarith
  simp [noiseDist, ENNReal.toReal_ofReal hnn]

/-- The parity bias of `N_ρ` on `S` is `ρ ^ #S`. -/
theorem bias_noiseDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (S : Finset ι) :
    bias (noiseDist ι ρ hρ0 hρ1) S = ρ ^ #S := by
  simp only [bias, noiseDist_apply_toReal]
  change bernoulliAverage ((1 - ρ) / 2) (chi ℝ S) = ρ ^ #S
  rw [bernoulliAverage_chi]
  ring_nf

/-- Parity bias of `D · N_ρ` on `S` is `ρ ^ #S * bias D S`. -/
theorem bias_convolve_noiseDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (S : Finset ι) :
    bias (convolve D (noiseDist ι ρ hρ0 hρ1)) S = ρ ^ #S * bias D S := by
  rw [bias_convolve, bias_noiseDist, mul_comm]

/-- `N_ρ` is a symmetric distribution on `BitString n`. -/
theorem isSymmetricDist_noiseDist (n : ℕ) (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsSymmetricDist (noiseDist (Fin n) ρ hρ0 hρ1) := by
  intro x y hxy
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  rw [noiseDist_apply_toReal, noiseDist_apply_toReal, bernoulliWeight_eq_pow_mul_pow,
    bernoulliWeight_eq_pow_mul_pow, hxy]

/-- Expectation of `f` under `D · N_ρ` equals the expectation of `noiseOp ρ f` under `D`. -/
theorem sum_convolve_noiseDist_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → ℝ) :
    ∑ z, (convolve D (noiseDist ι ρ hρ0 hρ1) z).toReal * f z =
      ∑ x, (D x).toReal * noiseOp ρ f x := by
  rw [sum_convolve_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [noiseOp, bernoulliAverage, mul_sum]
  exact sum_congr rfl fun y _ => by rw [noiseDist_apply_toReal, mul_assoc]

/-- Pointwise mass of `D · N_ρ` equals `noiseOp ρ` applied to the mass function of `D`. -/
theorem convolve_noiseDist_apply_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) (z : ι → Bool) :
    (convolve D (noiseDist ι ρ hρ0 hρ1) z).toReal = noiseOp ρ (fun x => (D x).toReal) z := by
  rw [convolve_comm, convolve_apply_toReal, noiseOp, bernoulliAverage]
  refine sum_congr rfl fun P _ => ?_
  rw [noiseDist_apply_toReal, add_comm P z]

/-- Semigroup property of noise distributions: `N_{ρ₁} · N_{ρ₂} = N_{ρ₁ ρ₂}`. -/
theorem convolve_noiseDist_noiseDist {ι : Type*} [Fintype ι]
    {ρ₁ ρ₂ : ℝ} (h10 : -1 ≤ ρ₁) (h11 : ρ₁ ≤ 1) (h20 : -1 ≤ ρ₂) (h21 : ρ₂ ≤ 1) :
    convolve (noiseDist ι ρ₁ h10 h11) (noiseDist ι ρ₂ h20 h21) =
      noiseDist ι (ρ₁ * ρ₂) (by nlinarith) (by nlinarith) := by
  classical
  have hne : ∀ z, (convolve (noiseDist ι ρ₁ h10 h11) (noiseDist ι ρ₂ h20 h21) z).toReal =
      (noiseDist ι (ρ₁ * ρ₂) (by nlinarith) (by nlinarith) z).toReal := by
    intro z
    have h1 := sum_bias_mul_chi (convolve (noiseDist ι ρ₁ h10 h11) (noiseDist ι ρ₂ h20 h21)) z
    have h2 := sum_bias_mul_chi (noiseDist ι (ρ₁ * ρ₂) (by nlinarith) (by nlinarith)) z
    have heq : (2 : ℝ) ^ Fintype.card ι *
        (convolve (noiseDist ι ρ₁ h10 h11) (noiseDist ι ρ₂ h20 h21) z).toReal =
        (2 : ℝ) ^ Fintype.card ι *
          (noiseDist ι (ρ₁ * ρ₂) (by nlinarith) (by nlinarith) z).toReal := by
      rw [← h1, ← h2]
      refine sum_congr rfl fun S _ => ?_
      rw [bias_convolve, bias_noiseDist, bias_noiseDist, bias_noiseDist, mul_pow]
    exact mul_left_cancel₀ (by positivity) heq
  ext z
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (hne z)

/-- `N_0` is the uniform distribution. -/
theorem noiseDist_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    noiseDist ι 0 (by norm_num) (by norm_num) = uniformOfFintype (ι → Bool) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  rw [noiseDist_apply_toReal, sub_zero, bernoulliWeight_one_half]
  simp [one_div, inv_pow]

/-! ### Binary Krawtchouk polynomials and uniform weight layers -/

/-- Normalized binary Krawtchouk value `N\sK_n(ℓ, n - 2w) = K_n(ℓ, w) / C(n, ℓ)`. -/
@[expose] noncomputable def normKrawtchouk (n ℓ w : ℕ) : ℝ :=
  Real.krawtchoukEval 2 n ℓ w / (n.choose ℓ : ℝ)

/-- Subset-sum representation of binary Krawtchouk polynomials:
`∑_{#S = ℓ} χ_S(x) = Real.krawtchoukEval 2 n ℓ (weight x)`. -/
theorem sum_powersetCard_chi_eq_krawtchoukEval {n : ℕ} (ℓ : ℕ) (x : BitString n) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, chi ℝ S x =
      Real.krawtchoukEval 2 n ℓ (weight x) := by
  rw [Real.krawtchoukEval_eq_sum_powersetCard 2 ℓ (weight x) x rfl]
  refine sum_congr rfl fun S _ => ?_
  rw [chi_eq_prod_signVal]
  refine prod_congr rfl fun a _ => ?_
  cases x a <;> norm_num

/-- Complement symmetry of binary Krawtchouk polynomials:
`K_n(ℓ, n - w) = (-1)^ℓ * K_n(ℓ, w)` for `w ≤ n`. -/
theorem krawtchoukEval_two_sub {n ℓ w : ℕ} (hw : w ≤ n) :
    Real.krawtchoukEval 2 n ℓ (n - w) = (-1 : ℝ) ^ ℓ * Real.krawtchoukEval 2 n ℓ w := by
  obtain ⟨x, hx⟩ : ∃ x : BitString n, weight x = w := by
    obtain ⟨x, hx⟩ := weightLayer_nonempty hw
    exact ⟨x, mem_weightLayer.1 hx⟩
  have hnot : weight (fun i => !x i) = n - w := by
    simpa [hx] using weight_not x
  rw [← hnot, ← hx, ← sum_powersetCard_chi_eq_krawtchoukEval,
    ← sum_powersetCard_chi_eq_krawtchoukEval, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hS_card : #S = ℓ := (mem_powersetCard.1 hS).2
  have hnot_eq : (fun i => !x i) = x + fun _ => true := funext fun i => by
    simp only [Pi.add_apply]
    cases x i <;> decide
  rw [hnot_eq, chi_add, chi_const_true, hS_card, mul_comm]

/-- Even-degree binary Krawtchouk polynomials are symmetric around `n / 2`. -/
theorem krawtchoukEval_two_sub_of_even {n ℓ w : ℕ} (hw : w ≤ n) (hℓ : Even ℓ) :
    Real.krawtchoukEval 2 n ℓ (n - w) = Real.krawtchoukEval 2 n ℓ w := by
  rw [krawtchoukEval_two_sub hw, hℓ.neg_one_pow, one_mul]

/-- Odd-degree binary Krawtchouk polynomials are antisymmetric around `n / 2`. -/
theorem krawtchoukEval_two_sub_of_odd {n ℓ w : ℕ} (hw : w ≤ n) (hℓ : Odd ℓ) :
    Real.krawtchoukEval 2 n ℓ (n - w) = -Real.krawtchoukEval 2 n ℓ w := by
  rw [krawtchoukEval_two_sub hw, hℓ.neg_one_pow, neg_one_mul]

/-- At `|S| = ℓ`, `|K_n(ℓ, w)| ≤ C(n, ℓ)` for all `w ≤ n`. -/
theorem abs_krawtchoukEval_two_le_choose {n ℓ w : ℕ} (hw : w ≤ n) :
    |Real.krawtchoukEval 2 n ℓ w| ≤ (n.choose ℓ : ℝ) := by
  obtain ⟨x, hx⟩ := weightLayer_nonempty hw
  rw [← mem_weightLayer.1 hx, ← sum_powersetCard_chi_eq_krawtchoukEval]
  calc |∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, chi ℝ S x|
      ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, |chi ℝ S x| := abs_sum_le_sum_abs _ _
    _ = (n.choose ℓ : ℝ) := by simp

/-- Normalized binary Krawtchouk evaluation equals `K_n(ℓ, w) / C(n, ℓ)`. -/
theorem normKrawtchouk_eq_div (n ℓ w : ℕ) :
    normKrawtchouk n ℓ w = Real.krawtchoukEval 2 n ℓ w / (n.choose ℓ : ℝ) := rfl

/-- Normalized binary Krawtchouk evaluations lie in `[-1, 1]`. -/
theorem abs_normKrawtchouk_le_one {n ℓ w : ℕ} (hw : w ≤ n) :
    |normKrawtchouk n ℓ w| ≤ 1 := by
  rw [normKrawtchouk, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (n.choose ℓ : ℝ) from Nat.cast_nonneg _)]
  by_cases h0 : (n.choose ℓ : ℝ) = 0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0))).2
      (abs_krawtchoukEval_two_le_choose hw)

/-- Orthogonality of binary Krawtchouk polynomials under the uniform distribution on `BitString n`:
`𝔼_x [K_n(ℓ₁, wt x) * K_n(ℓ₂, wt x)] = if ℓ₁ = ℓ₂ then C(n, ℓ₁) else 0`. -/
theorem expect_krawtchoukEval_two_mul (n ℓ₁ ℓ₂ : ℕ) :
    𝔼 x : BitString n, Real.krawtchoukEval 2 n ℓ₁ (weight x) *
        Real.krawtchoukEval 2 n ℓ₂ (weight x) =
      if ℓ₁ = ℓ₂ then (n.choose ℓ₁ : ℝ) else 0 := by
  simp_rw [← sum_powersetCard_chi_eq_krawtchoukEval, sum_mul_sum]
  rw [expect_sum_comm]
  have hinner (S : Finset (Fin n)) :
      𝔼 x : BitString n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard ℓ₂,
        chi ℝ S x * chi ℝ T x =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard ℓ₂, if S = T then (1 : ℝ) else 0 := by
    rw [expect_sum_comm]
    exact sum_congr rfl fun T _ => expect_chi_mul_chi S T
  simp_rw [hinner]
  by_cases h : ℓ₁ = ℓ₂
  · subst h
    simp only [↓reduceIte]
    have h1 (S : Finset (Fin n)) (hS : S ∈ (univ : Finset (Fin n)).powersetCard ℓ₁) :
        (∑ T ∈ (univ : Finset (Fin n)).powersetCard ℓ₁, if S = T then (1 : ℝ) else 0) = 1 := by
      simp [hS]
    rw [sum_congr rfl h1, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun S hS => sum_eq_zero fun T hT => ?_
    have hne : S ≠ T := fun hST =>
      h ((mem_powersetCard.1 hS).2.symm.trans (hST ▸ (mem_powersetCard.1 hT).2))
    simp [hne]

/-- Second moment of binary Krawtchouk polynomials: `𝔼_x [K_n(ℓ, wt x)^2] = C(n, ℓ)`. -/
theorem expect_krawtchoukEval_two_sq (n ℓ : ℕ) :
    𝔼 x : BitString n, Real.krawtchoukEval 2 n ℓ (weight x) ^ 2 = (n.choose ℓ : ℝ) := by
  simpa only [sq, ite_true] using expect_krawtchoukEval_two_mul n ℓ ℓ

/-- **Duality of binary Krawtchouk polynomials** (Section 6):
`C(n, w) * K_n(ℓ, w) = C(n, ℓ) * K_n(w, ℓ)` for all `w, ℓ : ℕ`. -/
theorem krawtchoukEval_two_duality {n ℓ w : ℕ} :
    (n.choose w : ℝ) * Real.krawtchoukEval 2 n ℓ w =
      (n.choose ℓ : ℝ) * Real.krawtchoukEval 2 n w ℓ := by
  classical
  -- Express both sides as `∑_{S : #S = ℓ} ∑_{T : #T = w} (-1)^{|S ∩ T|}`
  have hlhs : (n.choose w : ℝ) * Real.krawtchoukEval 2 n ℓ w =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard w,
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, (-1 : ℝ) ^ #(S ∩ T) := by
    have hT (T : Finset (Fin n)) (hT : T ∈ (univ : Finset (Fin n)).powersetCard w) :
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ, (-1 : ℝ) ^ #(S ∩ T) =
          Real.krawtchoukEval 2 n ℓ w := by
      let x : BitString n := fun i => decide (i ∈ T)
      have hx : weight x = w := by
        rw [weight, ← (mem_powersetCard.1 hT).2]
        congr 1
        ext i
        simp [x]
      rw [← hx, ← sum_powersetCard_chi_eq_krawtchoukEval]
      refine sum_congr rfl fun S _ => ?_
      rw [chi, ← prod_filter_mul_prod_filter_not S (fun i => i ∈ T)]
      have h1 : (∏ i ∈ S.filter (fun i => i ∈ T), (-1 : ℝ) ^ (x i).toNat) =
          (-1 : ℝ) ^ #(S ∩ T) := by
        have hf : S.filter (fun i => i ∈ T) = S ∩ T := by ext i; simp
        rw [hf, prod_congr rfl (g := fun _ => (-1 : ℝ)) fun i hi => by
          simp [x, (mem_inter.1 hi).2], prod_const]
      have h2 : (∏ i ∈ S.filter (fun i => ¬i ∈ T), (-1 : ℝ) ^ (x i).toNat) = 1 :=
        prod_eq_one fun i hi => by simp [x, (mem_filter.1 hi).2]
      rw [h1, h2, mul_one]
    rw [sum_congr rfl hT, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrhs : (n.choose ℓ : ℝ) * Real.krawtchoukEval 2 n w ℓ =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard ℓ,
        ∑ T ∈ (univ : Finset (Fin n)).powersetCard w, (-1 : ℝ) ^ #(T ∩ S) := by
    have hS (S : Finset (Fin n)) (hS : S ∈ (univ : Finset (Fin n)).powersetCard ℓ) :
        ∑ T ∈ (univ : Finset (Fin n)).powersetCard w, (-1 : ℝ) ^ #(T ∩ S) =
          Real.krawtchoukEval 2 n w ℓ := by
      let x : BitString n := fun i => decide (i ∈ S)
      have hx : weight x = ℓ := by
        rw [weight, ← (mem_powersetCard.1 hS).2]
        congr 1
        ext i
        simp [x]
      rw [← hx, ← sum_powersetCard_chi_eq_krawtchoukEval]
      refine sum_congr rfl fun T _ => ?_
      rw [chi, ← prod_filter_mul_prod_filter_not T (fun i => i ∈ S)]
      have h1 : (∏ i ∈ T.filter (fun i => i ∈ S), (-1 : ℝ) ^ (x i).toNat) =
          (-1 : ℝ) ^ #(T ∩ S) := by
        have hf : T.filter (fun i => i ∈ S) = T ∩ S := by ext i; simp
        rw [hf, prod_congr rfl (g := fun _ => (-1 : ℝ)) fun i hi => by
          simp [x, (mem_inter.1 hi).2], prod_const]
      have h2 : (∏ i ∈ T.filter (fun i => ¬i ∈ S), (-1 : ℝ) ^ (x i).toNat) = 1 :=
        prod_eq_one fun i hi => by simp [x, (mem_filter.1 hi).2]
      rw [h1, h2, mul_one]
    rw [sum_congr rfl hS, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlhs, hrhs, sum_comm]
  exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by rw [inter_comm]

/-- The uniform distribution `W_w` on strings in `BitString n` of Hamming weight `w` (`w ≤ n`). -/
@[expose] noncomputable def uniformWeightLayer (n w : ℕ) (hw : w ≤ n) : PMF (BitString n) :=
  uniformOfFinset (weightLayer n w) (weightLayer_nonempty hw)

/-- `uniformWeightLayer` is a symmetric distribution. -/
theorem isSymmetricDist_uniformWeightLayer (n w : ℕ) (hw : w ≤ n) :
    IsSymmetricDist (uniformWeightLayer n w hw) := by
  intro x y hxy
  simp only [uniformWeightLayer, uniformOfFinset_apply, mem_weightLayer, hxy]

/-- **Claim (`claim:bias-unif-weight`)**: for `w ≤ n` and any `S : Finset (Fin n)`, the parity bias
of the uniform weight-`w` distribution `W_w` on `S` equals the normalized Krawtchouk evaluation
`normKrawtchouk n #S w = K_n(#S, w) / C(n, #S)`. -/
theorem bias_uniformWeightLayer (n w : ℕ) (hw : w ≤ n) (S : Finset (Fin n)) :
    bias (uniformWeightLayer n w hw) S = normKrawtchouk n #S w := by
  have hS : #S ≤ n := by simpa using card_le_univ S
  have hchoose_pos : (0 : ℝ) < (n.choose #S : ℝ) := by exact_mod_cast Nat.choose_pos hS
  have hsym := isSymmetricDist_uniformWeightLayer n w hw
  have havg : (n.choose #S : ℝ) * bias (uniformWeightLayer n w hw) S =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard #S, bias (uniformWeightLayer n w hw) T := by
    rw [sum_congr rfl (g := fun _ => bias (uniformWeightLayer n w hw) S) fun T hT =>
      hsym.bias_eq_of_card_eq (mem_powersetCard.1 hT).2,
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ T ∈ (univ : Finset (Fin n)).powersetCard #S, bias (uniformWeightLayer n w hw) T =
      Real.krawtchoukEval 2 n #S w := by
    simp_rw [bias]
    rw [sum_comm]
    calc ∑ x : BitString n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard #S,
            (uniformWeightLayer n w hw x).toReal * chi ℝ T x
        = ∑ x : BitString n, (uniformWeightLayer n w hw x).toReal *
            Real.krawtchoukEval 2 n #S (weight x) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← mul_sum, sum_powersetCard_chi_eq_krawtchoukEval]
      _ = ∑ x : BitString n, (uniformWeightLayer n w hw x).toReal *
            Real.krawtchoukEval 2 n #S w := by
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : weight x = w
          · rw [hx]
          · have h0 : uniformWeightLayer n w hw x = 0 := by
              simp [uniformWeightLayer, uniformOfFinset_apply, mem_weightLayer, hx]
            simp [h0]
      _ = Real.krawtchoukEval 2 n #S w := by
          rw [← sum_mul, sum_toReal, one_mul]
  rw [normKrawtchouk, eq_div_iff hchoose_pos.ne', mul_comm, havg, hsum]

/-- Parity bias of any symmetric distribution `D` on `S` equals the expectation under `D` of
`normKrawtchouk n #S (weight x)`. -/
theorem IsSymmetricDist.bias_eq_sum_normKrawtchouk {n : ℕ} {D : PMF (BitString n)}
    (hD : IsSymmetricDist D) (S : Finset (Fin n)) :
    bias D S = ∑ x : BitString n, (D x).toReal * normKrawtchouk n #S (weight x) := by
  have hS : #S ≤ n := by simpa using card_le_univ S
  have hchoose_pos : (0 : ℝ) < (n.choose #S : ℝ) := by exact_mod_cast Nat.choose_pos hS
  have havg : (n.choose #S : ℝ) * bias D S =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard #S, bias D T := by
    rw [sum_congr rfl (g := fun _ => bias D S) fun T hT =>
      hD.bias_eq_of_card_eq (mem_powersetCard.1 hT).2,
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ T ∈ (univ : Finset (Fin n)).powersetCard #S, bias D T =
      ∑ x : BitString n, (D x).toReal * Real.krawtchoukEval 2 n #S (weight x) := by
    simp_rw [bias]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, sum_powersetCard_chi_eq_krawtchoukEval]
  have hmul : (n.choose #S : ℝ) *
      ∑ x : BitString n, (D x).toReal * normKrawtchouk n #S (weight x) =
      ∑ x : BitString n, (D x).toReal * Real.krawtchoukEval 2 n #S (weight x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [normKrawtchouk]
    field_simp
  exact mul_left_cancel₀ hchoose_pos.ne' (by rw [havg, hsum, ← hmul])

/-! ### Conditioning statistical distance (`fact:tvd-conditioning`) -/

/-- **Fact (`fact:tvd-conditioning`)**: conditioning a distribution `D` on an event `E` of positive
probability changes it in statistical distance by exactly `Pr[D ∉ E]`. -/
theorem dist_conditioning {α : Type*} [Fintype α] (D : PMF α) (E : Set α)
    (hE : ∃ a ∈ E, a ∈ D.support) :
    dist D (D.filter E hE) = (D.toOuterMeasure Eᶜ).toReal :=
  Cslib.Probability.PMF.dist_filter D E hE

end Papers.arxiv_2405_13143
