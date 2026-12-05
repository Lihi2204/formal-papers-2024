module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v1), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00300.NoiselessAndEncoder

/-!
# Appendix G: Multi-Output Decoder and Noiseless Convergence Rates

Formalizes Appendix G extending Learning-
Theoretic Coded Computing (`LeTCC`) to vector-valued functions `f : ℝ → Vec m` (`m : ℕ`) via
coordinatewise smoothing-spline decoding on `IntervalH2 (-1) 1 (Vec m)`, together with exact
multi-output noiseless convergence rates for Theorems 1, 3, and 4.

## Main declarations
* `Papers.arxiv_2406_00300.projIntervalH2`,
  `Papers.arxiv_2406_00300.liftCoordsIntervalH2`: coordinate projection and assembly between
  `IntervalH2 a b (Vec m)` and `Fin m → IntervalH2 a b ℝ`.
* `Papers.arxiv_2406_00300.vectorDecoderObjective`,
  `Papers.arxiv_2406_00300.optimalVectorDecoder`: multi-output regularized decoder objective
  and unique global minimizer.
* `Papers.arxiv_2406_00300.multiOutput_letccRisk_eq_sum_coords`,
  `Papers.arxiv_2406_00300.multiOutput_decLoss_eq_sum_coords`,
  `Papers.arxiv_2406_00300.multiOutput_encLoss_le_of_coord_lipschitz`: coordinatewise risk,
  decoder-loss, and encoder-loss decompositions.
* `Papers.arxiv_2406_00300.multiOutput_thm1_conv_rate_noiseless`,
  `Papers.arxiv_2406_00300.multiOutput_thm3_optimal_encoder_noiseless`,
  `Papers.arxiv_2406_00300.multiOutput_thm4_conv_rate_noiseless`: noiseless multi-output
  extensions of Theorems 1, 3, and 4.

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v1`):
* `\label{app:hdim_f}`, `\label{eq:decoder_opt_highdim}`: multi-output `LeTCC` decoder and
  noiseless convergence rates.
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline intervalIntegral
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Appendix G: Multi-Output Decoder Objective and Coordinatewise Decomposition -/

/-- Coordinate projection `u ↦ u_j` from `IntervalH2 a b (Vec m)`. -/
def projIntervalH2 {a b : ℝ} {m : ℕ} (j : Fin m) (u : IntervalH2 a b (Vec m)) :
    IntervalH2 a b ℝ :=
  ⟨u.valA j, u.derivA j, (EuclideanSpace.proj (𝕜 := ℝ) j).compLp u.deriv2⟩

/-- Definitional unfolding of `projIntervalH2`. -/
theorem projIntervalH2_def {a b : ℝ} {m : ℕ} (j : Fin m) (u : IntervalH2 a b (Vec m)) :
    projIntervalH2 j u =
      ⟨u.valA j, u.derivA j, (EuclideanSpace.proj (𝕜 := ℝ) j).compLp u.deriv2⟩ := by rfl

/-- Coordinate assembly `(u_0, …, u_{m-1}) ↦ u` into `IntervalH2 a b (Vec m)`. -/
def liftCoordsIntervalH2 {a b : ℝ} {m : ℕ} (u_coord : Fin m → IntervalH2 a b ℝ) :
    IntervalH2 a b (Vec m) :=
  ⟨WithLp.toLp 2 (fun j ↦ (u_coord j).valA), WithLp.toLp 2 (fun j ↦ (u_coord j).derivA),
   ∑ j : Fin m, (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).compLp
     (u_coord j).deriv2⟩

/-- Definitional unfolding of `liftCoordsIntervalH2`. -/
theorem liftCoordsIntervalH2_def {a b : ℝ} {m : ℕ} (u_coord : Fin m → IntervalH2 a b ℝ) :
    liftCoordsIntervalH2 u_coord =
      ⟨WithLp.toLp 2 (fun j ↦ (u_coord j).valA), WithLp.toLp 2 (fun j ↦ (u_coord j).derivA),
       ∑ j : Fin m, (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))).compLp
         (u_coord j).deriv2⟩ := by rfl

private lemma lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (g : ι → Lp E 2 μ) :
    ∀ᵐ t ∂μ, ((∑ i ∈ s, g i : Lp E 2 μ) : α → E) t = ∑ i ∈ s, (g i : α → E) t := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E 2 μ] with t ht; rw [Finset.sum_empty, ht]; rfl
  | insert k s hks ih =>
    filter_upwards [Lp.coeFn_add (g k) (∑ i ∈ s, g i), ih] with t hadd hsum
    rw [Finset.sum_insert hks, Finset.sum_insert hks, hadd, Pi.add_apply, hsum]

/-- Projecting `liftCoordsIntervalH2 u_coord` onto coordinate `j` recovers `u_coord j`. -/
@[simp] theorem projIntervalH2_liftCoordsIntervalH2 {a b : ℝ} {m : ℕ}
    (u_coord : Fin m → IntervalH2 a b ℝ) (j : Fin m) :
    projIntervalH2 j (liftCoordsIntervalH2 u_coord) = u_coord j := by
  let μ := volume.restrict (Ioc a b); let P : Vec m →L[ℝ] ℝ := EuclideanSpace.proj j
  rw [projIntervalH2_def, liftCoordsIntervalH2_def]; refine IntervalH2.ext rfl rfl (Lp.ext ?_)
  have hall : ∀ᵐ t ∂μ, ∀ k : Fin m, (((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single k (1 : ℝ))).compLp (u_coord k).deriv2 : Lp (Vec m) 2 μ) :
      ℝ → Vec m) t = (u_coord k).deriv2 t • EuclideanSpace.single k (1 : ℝ) :=
    Filter.eventually_all.mpr fun k ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).coeFn_compLp _
  filter_upwards [P.coeFn_compLp _,
    lp_coeFn_finset_sum (E := Vec m) (Finset.univ : Finset (Fin m)) _, hall] with t hP hsum hk
  rw [hP, hsum, map_sum]; simp [hk, P]

/-- Assembling all coordinate projections of `u : IntervalH2 a b (Vec m)` recovers `u`. -/
@[simp] theorem liftCoordsIntervalH2_projIntervalH2 {a b : ℝ} {m : ℕ}
    (u : IntervalH2 a b (Vec m)) :
    liftCoordsIntervalH2 (fun j ↦ projIntervalH2 j u) = u := by
  let μ := volume.restrict (Ioc a b); rw [liftCoordsIntervalH2_def]
  refine IntervalH2.ext (by ext j; dsimp only; rw [projIntervalH2_def])
    (by ext j; dsimp only; rw [projIntervalH2_def]) (Lp.ext ?_)
  have hall : ∀ᵐ t ∂μ, ∀ k : Fin m, (((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single k (1 : ℝ))).compLp (projIntervalH2 k u).deriv2 : Lp (Vec m) 2 μ) :
      ℝ → Vec m) t = u.deriv2 t k • EuclideanSpace.single k (1 : ℝ) :=
    Filter.eventually_all.mpr fun k ↦ by
      rw [projIntervalH2_def]
      let L_k := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))
      let P_k : Vec m →L[ℝ] ℝ := EuclideanSpace.proj k
      filter_upwards [L_k.coeFn_compLp (P_k.compLp u.deriv2), P_k.coeFn_compLp u.deriv2]
        with t h1 h2; rw [h1, h2]; rfl
  filter_upwards [lp_coeFn_finset_sum (E := Vec m) (Finset.univ : Finset (Fin m)) _, hall]
    with t hsum hk; rw [hsum]; ext j; simp [hk, Finset.sum_apply, Pi.single_apply]

/-- First-derivative compatibility `(projIntervalH2 j u).deriv1 t = u.deriv1 t j` on `[a, b]`. -/
theorem projIntervalH2_deriv1 {a b : ℝ} {m : ℕ} (hab : a ≤ b) (j : Fin m)
    (u : IntervalH2 a b (Vec m)) {t : ℝ} (ht : t ∈ Icc a b) :
    (projIntervalH2 j u).deriv1 t = u.deriv1 t j := by
  let P : Vec m →L[ℝ] ℝ := EuclideanSpace.proj j
  rw [IntervalH2.deriv1_def, IntervalH2.deriv1_def, projIntervalH2_def]
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc a t →
      ((P.compLp u.deriv2 : Lp ℝ 2 _) : ℝ → ℝ) s = P (u.deriv2 s) := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) (P.coeFn_compLp u.deriv2)
  change u.derivA j + ∫ s in a..t, ((P.compLp u.deriv2 : Lp ℝ 2 _) : ℝ → ℝ) s =
    P (u.derivA + ∫ s in a..t, u.deriv2 s)
  rw [intervalIntegral.integral_congr_ae hae,
    P.intervalIntegral_comp_comm (u.intervalIntegrable_deriv2_of_mem_Icc hab ht), map_add]; rfl

/-- Pointwise evaluation compatibility `(projIntervalH2 j u).eval t = u.eval t j` on `[a, b]`. -/
theorem projIntervalH2_eval {a b : ℝ} {m : ℕ} (hab : a ≤ b) (j : Fin m)
    (u : IntervalH2 a b (Vec m)) {t : ℝ} (ht : t ∈ Icc a b) :
    (projIntervalH2 j u).eval t = u.eval t j := by
  let P : Vec m →L[ℝ] ℝ := EuclideanSpace.proj j
  rw [IntervalH2.eval_def, IntervalH2.eval_def]
  have hcongr : (∫ r in a..t, (projIntervalH2 j u).deriv1 r) = ∫ r in a..t, P (u.deriv1 r) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr; exact projIntervalH2_deriv1 hab j u ⟨hr.1, hr.2.trans ht.2⟩
  have hint : IntervalIntegrable u.deriv1 volume a t :=
    (u.intervalIntegrable_deriv1 hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have hv : (projIntervalH2 j u).valA = u.valA j := by rw [projIntervalH2_def]
  rw [hv, hcongr, P.intervalIntegral_comp_comm hint, PiLp.add_apply]; rfl

/-- Squared second-derivative `L^2` norm decomposes across coordinates. -/
theorem norm_deriv2_sq_eq_sum_proj {a b : ℝ} {m : ℕ} (u : IntervalH2 a b (Vec m)) :
    ‖u.deriv2‖ ^ 2 = ∑ j : Fin m, ‖(projIntervalH2 j u).deriv2‖ ^ 2 := by
  let μ := volume.restrict (Ioc a b)
  have hcoord : ∀ j : Fin m, ‖(projIntervalH2 j u).deriv2‖ ^ 2 = ∫ t, (u.deriv2 t j) ^ 2 ∂μ ∧
      Integrable (fun t ↦ (u.deriv2 t j) ^ 2) μ := fun j ↦ by
    let P : Vec m →L[ℝ] ℝ := EuclideanSpace.proj j
    have hae : (fun t ↦ ‖((projIntervalH2 j u).deriv2 : ℝ → ℝ) t‖ ^ 2) =ᵐ[μ]
        fun t ↦ (u.deriv2 t j) ^ 2 := by
      rw [projIntervalH2_def]; exact (P.coeFn_compLp u.deriv2).mono fun t ht ↦ by
        dsimp only at ht ⊢; rw [ht, Real.norm_eq_abs, sq_abs]; rfl
    exact ⟨(projIntervalH2 j u).norm_deriv2_sq_eq_integral.trans
        (MeasureTheory.integral_congr_ae hae),
      ((Lp.memLp (projIntervalH2 j u).deriv2).integrable_norm_pow two_ne_zero).congr hae⟩
  rw [u.norm_deriv2_sq_eq_integral]; change (∫ t, ‖u.deriv2 t‖ ^ 2 ∂μ) = _
  rw [show (fun t ↦ ‖u.deriv2 t‖ ^ 2) = fun t ↦ ∑ j : Fin m, (u.deriv2 t j) ^ 2 from
    funext fun t ↦ EuclideanSpace.real_norm_sq_eq (u.deriv2 t),
    integral_finsetSum Finset.univ fun j _ ↦ (hcoord j).2]
  exact Finset.sum_congr rfl fun j _ ↦ (hcoord j).1.symm

/-- Multi-output regularized decoder objective. -/
def vectorDecoderObjective {N m : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N))
    (y_full : Fin N → Vec m) (lam_d : ℝ) (u : IntervalH2 (-1) 1 (Vec m)) : ℝ :=
  (1 / (A.card : ℝ)) * (∑ v ∈ A, ‖u.eval (β v) - y_full v‖ ^ 2) + lam_d * ‖u.deriv2‖ ^ 2

/-- Definitional unfolding of `vectorDecoderObjective`. -/
theorem vectorDecoderObjective_def {N m : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N))
    (y_full : Fin N → Vec m) (lam_d : ℝ) (u : IntervalH2 (-1) 1 (Vec m)) :
    vectorDecoderObjective β A y_full lam_d u =
      (1 / (A.card : ℝ)) * (∑ v ∈ A, ‖u.eval (β v) - y_full v‖ ^ 2) +
        lam_d * ‖u.deriv2‖ ^ 2 := by rfl

/-- Coordinatewise sum decomposition of `vectorDecoderObjective`. -/
theorem vectorDecoderObjective_eq_sum_coords {N m : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N))
    (hβ_mem : ∀ v ∈ A, β v ∈ Icc (-1 : ℝ) 1) (y_full : Fin N → Vec m) (lam_d : ℝ)
    (u : IntervalH2 (-1) 1 (Vec m)) :
    vectorDecoderObjective β A y_full lam_d u =
      ∑ j : Fin m, decoderObjective β A (fun v ↦ y_full v j) lam_d (projIntervalH2 j u) := by
  have hdata : (∑ v ∈ A, ‖u.eval (β v) - y_full v‖ ^ 2) =
      ∑ j : Fin m, ∑ v ∈ A, ((projIntervalH2 j u).eval (β v) - y_full v j) ^ 2 :=
    (Finset.sum_congr rfl fun v hv ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [PiLp.sub_apply, projIntervalH2_eval (by norm_num) j u (hβ_mem v hv)]).trans
      Finset.sum_comm
  rw [vectorDecoderObjective_def, hdata, norm_deriv2_sq_eq_sum_proj u, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (decoderObjective_def β A _ lam_d _).symm

/-- Optimal multi-output smoothing-spline decoder. -/
def optimalVectorDecoder {N m : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (y_sub : Fin A.card → Vec m) : IntervalH2 (-1) 1 (Vec m) :=
  liftCoordsIntervalH2 fun j ↦ optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ y_sub r j)

/-- Definitional unfolding of `optimalVectorDecoder`. -/
theorem optimalVectorDecoder_def {N m : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (y_sub : Fin A.card → Vec m) :
    optimalVectorDecoder β hβ hβ_mem A hA hlam y_sub =
      liftCoordsIntervalH2 fun j ↦ optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ y_sub r j) := by
  rfl

/-- Coordinate projection of `optimalVectorDecoder` equals the scalar `optimalDecoder`. -/
@[simp] theorem projIntervalH2_optimalVectorDecoder {N m : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (y_sub : Fin A.card → Vec m) (j : Fin m) :
    projIntervalH2 j (optimalVectorDecoder β hβ hβ_mem A hA hlam y_sub) =
      optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ y_sub r j) := by
  rw [optimalVectorDecoder_def, projIntervalH2_liftCoordsIntervalH2]

/-- Pointwise coordinate evaluation of `optimalVectorDecoder` on `[-1, 1]`. -/
theorem optimalVectorDecoder_eval_coord {N m : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (y_sub : Fin A.card → Vec m) (j : Fin m)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (optimalVectorDecoder β hβ hβ_mem A hA hlam y_sub).eval t j =
      (optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ y_sub r j)).eval t := by
  rw [← projIntervalH2_eval (by norm_num) j _ ht, projIntervalH2_optimalVectorDecoder]

/-- `optimalVectorDecoder` globally minimizes `vectorDecoderObjective`. -/
theorem isMinOn_optimalVectorDecoder {N m : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (y_full : Fin N → Vec m) :
    IsMinOn (vectorDecoderObjective β A y_full lam_d) Set.univ
      (optimalVectorDecoder β hβ hβ_mem A hA hlam
        (fun r ↦ y_full (A.orderEmbOfFin rfl r))) := fun v _ ↦ by
  have hmem : ∀ w ∈ A, β w ∈ Icc (-1 : ℝ) 1 := fun w _ ↦ Ioo_subset_Icc_self (hβ_mem w)
  change vectorDecoderObjective β A y_full lam_d _ ≤ vectorDecoderObjective β A y_full lam_d v
  rw [vectorDecoderObjective_eq_sum_coords β A hmem y_full lam_d,
    vectorDecoderObjective_eq_sum_coords β A hmem y_full lam_d]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [projIntervalH2_optimalVectorDecoder]
  exact isMinOn_optimalDecoder β hβ hβ_mem A hA hlam (fun w ↦ y_full w j) (Set.mem_univ _)

/-- Uniqueness of the global minimizer of `vectorDecoderObjective`. -/
theorem optimalVectorDecoder_unique {N m : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (y_full : Fin N → Vec m) {u : IntervalH2 (-1) 1 (Vec m)}
    (hu : IsMinOn (vectorDecoderObjective β A y_full lam_d) Set.univ u) :
    u = optimalVectorDecoder β hβ hβ_mem A hA hlam
      (fun r ↦ y_full (A.orderEmbOfFin rfl r)) := by
  classical
  have hmem : ∀ w ∈ A, β w ∈ Icc (-1 : ℝ) 1 := fun w _ ↦ Ioo_subset_Icc_self (hβ_mem w)
  have hcoord : ∀ j₀ : Fin m, projIntervalH2 j₀ u =
      optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ y_full (A.orderEmbOfFin rfl r) j₀) :=
    fun j₀ ↦ optimalDecoder_unique β hβ hβ_mem A hA hlam (fun v ↦ y_full v j₀) fun w _ ↦ by
      let u' := liftCoordsIntervalH2 fun j ↦ if j = j₀ then w else projIntervalH2 j u
      have hle : vectorDecoderObjective β A y_full lam_d u ≤
          vectorDecoderObjective β A y_full lam_d u' := hu (Set.mem_univ u')
      rw [vectorDecoderObjective_eq_sum_coords β A hmem y_full lam_d u,
        vectorDecoderObjective_eq_sum_coords β A hmem y_full lam_d u',
        show (∑ j : Fin m, decoderObjective β A (fun v ↦ y_full v j) lam_d (projIntervalH2 j u')) =
          ∑ j : Fin m, decoderObjective β A (fun v ↦ y_full v j) lam_d
            (if j = j₀ then w else projIntervalH2 j u) from Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [u']; rw [projIntervalH2_liftCoordsIntervalH2],
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hle
      conv_rhs at hle => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hrest : (∑ j ∈ Finset.univ.erase j₀, decoderObjective β A (fun v ↦ y_full v j) lam_d
          (if j = j₀ then w else projIntervalH2 j u)) = ∑ j ∈ Finset.univ.erase j₀,
            decoderObjective β A (fun v ↦ y_full v j) lam_d (projIntervalH2 j u) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      simp only [↓reduceIte, hrest] at hle
      change decoderObjective β A (fun v ↦ y_full v j₀) lam_d (projIntervalH2 j₀ u) ≤
        decoderObjective β A (fun v ↦ y_full v j₀) lam_d w; linarith
  rw [← liftCoordsIntervalH2_projIntervalH2 u, optimalVectorDecoder_def]
  exact congrArg liftCoordsIntervalH2 (funext hcoord)

/-! ### 2. Appendix G: Multi-Output Risk Decomposition and Noiseless Convergence Rates -/

/-- Coordinatewise `q_j`-Lipschitz continuity implies squared Euclidean Lipschitz continuity with
constant `∑ j, (q j)^2`. -/
theorem multiOutput_lipschitz_sq_of_coord_lipschitz {m : ℕ} (f : ℝ → Vec m) {q : Fin m → ℝ}
    (hlip : ∀ (j : Fin m) (s t : ℝ), |f s j - f t j| ≤ q j * |s - t|) (s t : ℝ) :
    ‖f s - f t‖ ^ 2 ≤ (∑ j : Fin m, (q j) ^ 2) * (s - t) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [PiLp.sub_apply, ← sq_abs (f s j - f t j), ← sq_abs (s - t)]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hlip j s t) 2).trans_eq (mul_pow _ _ 2)

/-- Multi-output encoder loss upper bound under coordinatewise `q_j`-Lipschitz continuity. -/
theorem multiOutput_encLoss_le_of_coord_lipschitz {K m : ℕ} (x α : Fin K → ℝ) (f : ℝ → Vec m)
    (u_enc : ℝ → ℝ) {q : Fin m → ℝ}
    (hlip : ∀ (j : Fin m) (s t : ℝ), |f s j - f t j| ≤ q j * |s - t|) :
    encLoss (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0)) (fun t ↦ toVec1 (u_enc t)) ≤
      (2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ)) * ∑ k : Fin K, (u_enc (α k) - x k) ^ 2 := by
  rw [encLoss_def, show (2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ)) *
      (∑ k : Fin K, (u_enc (α k) - x k) ^ 2) =
    (2 / (K : ℝ)) * ∑ k : Fin K, (∑ j : Fin m, (q j) ^ 2) * (u_enc (α k) - x k) ^ 2 by
      rw [← Finset.mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  simpa only [toVec1_apply] using
    multiOutput_lipschitz_sq_of_coord_lipschitz f hlip (u_enc (α k)) (x k)

/-- General multi-output `letccRisk` decomposes into coordinate `letccRiskScalar` risks. -/
theorem multiOutput_letccRisk_eq_sum_coords {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsFiniteMeasure ℙ] {K m : ℕ} (x α : Fin K → ℝ) (f : ℝ → Vec m)
    (u_dec : Ω_prob → ℝ → Vec m)
    (hdec : ∀ (j : Fin m) (k : Fin K), MemLp (fun ω ↦ u_dec ω (α k) j) 2 ℙ) :
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0)) u_dec =
      ∑ j : Fin m, letccRiskScalar ℙ x α (fun s ↦ f s j) (fun ω t ↦ u_dec ω t j) := by
  rw [letccRisk_def]
  have hint : ∀ j : Fin m,
      Integrable (fun ω ↦ (1 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) j - f (x k) j) ^ 2) ℙ :=
    fun j ↦ (integrable_finsetSum Finset.univ fun k _ ↦
      (((hdec j k).sub (memLp_const (f (x k) j))).integrable_norm_pow two_ne_zero).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [Pi.sub_apply, Real.norm_eq_abs, sq_abs])).const_mul _
  rw [show (fun ω ↦ (1 / (K : ℝ)) * ∑ k : Fin K, ‖u_dec ω (α k) - f (toVec1 (x k) 0)‖ ^ 2) =
      fun ω ↦ ∑ j : Fin m, (1 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) j - f (x k) j) ^ 2 from
    funext fun _ ↦ by
      simp_rw [toVec1_apply, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
      rw [Finset.sum_comm, Finset.mul_sum],
    integral_finsetSum Finset.univ fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦
    (letccRiskScalar_def ℙ x α (fun s ↦ f s j) (fun ω t ↦ u_dec ω t j)).symm

/-- General multi-output `decLoss` decomposes into coordinate `decLossScalar` losses. -/
theorem multiOutput_decLoss_eq_sum_coords {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsFiniteMeasure ℙ] {K m : ℕ} (α : Fin K → ℝ) (f : ℝ → Vec m)
    (u_enc : ℝ → ℝ) (u_dec : Ω_prob → ℝ → Vec m)
    (hdec : ∀ (j : Fin m) (k : Fin K), MemLp (fun ω ↦ u_dec ω (α k) j) 2 ℙ) :
    decLoss ℙ α (fun v : Vec 1 ↦ f (v 0)) (fun t ↦ toVec1 (u_enc t)) u_dec =
      ∑ j : Fin m, decLossScalar ℙ α (fun s ↦ f s j) u_enc (fun ω t ↦ u_dec ω t j) := by
  rw [decLoss_def]
  have hint : ∀ j : Fin m, Integrable
      (fun ω ↦ (2 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) j - f (u_enc (α k)) j) ^ 2) ℙ :=
    fun j ↦ (integrable_finsetSum Finset.univ fun k _ ↦
      (((hdec j k).sub (memLp_const (f (u_enc (α k)) j))).integrable_norm_pow two_ne_zero).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [Pi.sub_apply, Real.norm_eq_abs, sq_abs])).const_mul _
  rw [show (fun ω ↦ (2 / (K : ℝ)) * ∑ k : Fin K, ‖u_dec ω (α k) - f (toVec1 (u_enc (α k)) 0)‖ ^ 2)
      = fun ω ↦ ∑ j : Fin m, (2 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) j - f (u_enc (α k)) j) ^ 2
      from funext fun _ ↦ by
        simp_rw [toVec1_apply, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
        rw [Finset.sum_comm, Finset.mul_sum],
    integral_finsetSum Finset.univ fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦
    (decLossScalar_def ℙ α (fun s ↦ f s j) u_enc (fun ω t ↦ u_dec ω t j)).symm

private lemma memLp_optimalVectorDecoder_eval_coord {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {lam_d : ℝ} (hlam : 0 < lam_d) (f : ℝ → Vec m) (u_enc : IntervalH2 (-1) 1 ℝ)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    MemLp (fun ω ↦ (optimalVectorDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ.card_ge ω)) hlam
      (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r)))).eval t j) 2 ℙ := by
  classical
  let valAt : Finset (Fin N) → ℝ := fun A ↦ if hA : 2 ≤ A.card then
    (optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ f (u_enc.eval (subKnots β A r)) j)).eval t else 0
  rw [show (fun ω ↦ (optimalVectorDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ.card_ge ω)) hlam
        (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r)))).eval t j) = fun ω ↦ valAt (ℱ ω) from
      funext fun ω ↦ by
        rw [optimalVectorDecoder_eval_coord β hβ hβ_mem (ℱ ω) _ hlam _ j ht]
        simp only [valAt, hNS.trans (hℱ.card_ge ω), ↓reduceDIte]]
  refine MemLp.of_bound (hℱ.measurable_comp valAt).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun A : Finset (Fin N) ↦ |valAt A|)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun A : Finset (Fin N) ↦ |valAt A|)
    (Finset.mem_univ (ℱ ω))

/-- Exact decomposition of noiseless multi-output `letccRisk` into `m` scalar `letccRiskScalar`
risks under `noiselessDecoder`. -/
theorem multiOutput_letccRisk_eq_sum_scalar {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {lam_d : ℝ} (hlam : 0 < lam_d) (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → Vec m) (u_enc : IntervalH2 (-1) 1 ℝ) :
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
        (fun ω t ↦ (optimalVectorDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ.card_ge ω)) hlam
          (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r)))).eval t) =
      ∑ j : Fin m, letccRiskScalar ℙ x α (fun s ↦ f s j)
        (fun ω t ↦ (noiselessDecoder ℱ β hβ hβ_mem hℱ.card_ge hNS hlam
          (fun s ↦ f s j) u_enc ω).eval t) := by
  rw [multiOutput_letccRisk_eq_sum_coords ℙ x α f _ fun j k ↦
    memLp_optimalVectorDecoder_eval_coord ℙ hℱ hNS β hβ hβ_mem hlam f u_enc j (hα k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [letccRiskScalar_def, letccRiskScalar_def]
  refine congrArg (fun φ : Ω_prob → ℝ ↦ ∫ ω, φ ω ∂ℙ) (funext fun ω ↦ ?_)
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [optimalVectorDecoder_eval_coord β hβ hβ_mem (ℱ ω) _ hlam _ j (hα k), noiselessDecoder_def]

/-- **Multi-output Main Theorem 1:**
upper bound for noiseless multi-output coded computation `f : ℝ → Vec m` (`σ₀ = 0`). -/
theorem multiOutput_thm1_conv_rate_noiseless {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d : ℝ} (hlam : 0 < lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → Vec m) (hf_c2 : ∀ j : Fin m, ContDiff ℝ 2 (fun s ↦ f s j))
    {q : Fin m → ℝ} (hlip : ∀ (j : Fin m) (s t : ℝ), |f s j - f t j| ≤ q j * |s - t|)
    (u_enc : IntervalH2 (-1) 1 ℝ) :
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
        (fun ω t ↦ (optimalVectorDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ.card_ge ω)) hlam
          (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r)))).eval t) ≤
      thm1Const B * (((S + 1 : ℝ) / (N : ℝ)) ^ 3) *
          (∑ j : Fin m, ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
            (fun s ↦ f s j) (hf_c2 j) u_enc).deriv2‖ ^ 2) +
        (2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ)) *
          ∑ k : Fin K, (u_enc.eval (α k) - x k) ^ 2 := by
  rw [multiOutput_letccRisk_eq_sum_scalar ℙ hℱ hNS β hβ hβ_mem hlam x α hα f u_enc]
  refine (Finset.sum_le_sum fun j _ ↦ thm1_conv_rate_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam
    hlam_le x α hα (fun s ↦ f s j) (hf_c2 j) (hlip j) u_enc).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    show (∑ j : Fin m, 2 * (q j) ^ 2 / (K : ℝ)) = 2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ) by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]]

/-- **Multi-output Main Theorem 3:**
regularized encoder bound with effective parameters `√(∑ j, (q j)^2)` and `√(∑ j, (ν j)^2)`. -/
theorem multiOutput_thm3_optimal_encoder_noiseless {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d : ℝ} (hlam : 0 < lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹)
    (x α : Fin K → ℝ) (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1)
    (f : ℝ → Vec m) (hf_c2 : ∀ j : Fin m, ContDiff ℝ 2 (fun s ↦ f s j))
    {q ν : Fin m → ℝ} (hlip : ∀ (j : Fin m) (s t : ℝ), |f s j - f t j| ≤ q j * |s - t|)
    (hν : ∀ (j : Fin m) (s : ℝ), |deriv (deriv (fun r ↦ f r j)) s| ≤ ν j)
    (u_enc : IntervalH2 (-1) 1 ℝ) :
    let q_tot := Real.sqrt (∑ j : Fin m, (q j) ^ 2)
    let ν_tot := Real.sqrt (∑ j : Fin m, (ν j) ^ 2)
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
        (fun ω t ↦ (optimalVectorDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ.card_ge ω)) hlam
          (fun r ↦ f (u_enc.eval (subKnots β (ℱ ω) r)))).eval t) ≤
      encoderRegObjective α x q_tot (encoderLamNoiseless N S B q_tot ν_tot) encoderPsi u_enc := by
  intro q_tot ν_tot
  rw [multiOutput_letccRisk_eq_sum_scalar ℙ hℱ hNS β hβ hβ_mem hlam x α hα f u_enc]
  refine (Finset.sum_le_sum fun j _ ↦ thm3_optimal_encoder_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam
    hlam_le x α hα (fun s ↦ f s j) (hf_c2 j) (hlip j) (hν j) u_enc).trans_eq ?_
  have hq_sq : q_tot ^ 2 = ∑ j : Fin m, (q j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hν_sq : ν_tot ^ 2 = ∑ j : Fin m, (ν j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp_rw [encoderRegObjective_def, encoderLamNoiseless_def]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, hq_sq, hν_sq,
    show (∑ j : Fin m, 2 * (q j) ^ 2 / (K : ℝ)) = 2 * (∑ j : Fin m, (q j) ^ 2) / (K : ℝ) by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]]

/-- **Multi-output Main Theorem 4:**
`O(((S + 1) / N)^3)` noiseless convergence rate for multi-output `f : ℝ → Vec m`. -/
theorem multiOutput_thm4_conv_rate_noiseless {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {N S K m : ℕ}
    {ℱ : Ω_prob → Finset (Fin N)} (hℱ : IsStragglerProcess N S ℱ) (hNS : 2 ≤ N - S)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B)
    {lam_d : ℝ} (hlam : 0 < lam_d) (hlam_le : lam_d ≤ ((N : ℝ) ^ 4)⁻¹)
    (x : Fin K → ℝ) {α : Fin K → ℝ} (hα_inj : Function.Injective α)
    (hα_mem : ∀ k, α k ∈ Ioo (-1 : ℝ) 1)
    (f : ℝ → Vec m) (hf_c2 : ∀ j : Fin m, ContDiff ℝ 2 (fun s ↦ f s j))
    {q ν : Fin m → ℝ} (hlip : ∀ (j : Fin m) (s t : ℝ), |f s j - f t j| ≤ q j * |s - t|)
    (hν : ∀ (j : Fin m) (s : ℝ), |deriv (deriv (fun r ↦ f r j)) s| ≤ ν j) :
    let u_lagr := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.interpolate Finset.univ α x)
    let q_tot := Real.sqrt (∑ j : Fin m, (q j) ^ 2)
    let ν_tot := Real.sqrt (∑ j : Fin m, (ν j) ^ 2)
    letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
        (fun ω t ↦ (optimalVectorDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ.card_ge ω)) hlam
          (fun r ↦ f (u_lagr.eval (subKnots β (ℱ ω) r)))).eval t) ≤
      thm1Const B * (∑ j : Fin m, ((q j) ^ 2 + (ν j) ^ 2)) * encoderPsi (‖u_lagr‖ ^ 2) *
        (((S + 1 : ℝ) / (N : ℝ)) ^ 3) ∧
    ∀ u_star : IntervalH2 (-1) 1 ℝ,
      IsMinOn (encoderRegObjective α x q_tot (encoderLamNoiseless N S B q_tot ν_tot) encoderPsi)
        Set.univ u_star →
        letccRisk ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ f (v 0))
            (fun ω t ↦ (optimalVectorDecoder β hβ hβ_mem (ℱ ω) (hNS.trans (hℱ.card_ge ω)) hlam
              (fun r ↦ f (u_star.eval (subKnots β (ℱ ω) r)))).eval t) ≤
          thm1Const B * (∑ j : Fin m, ((q j) ^ 2 + (ν j) ^ 2)) * encoderPsi (‖u_lagr‖ ^ 2) *
            (((S + 1 : ℝ) / (N : ℝ)) ^ 3) := by
  intro u_lagr q_tot ν_tot
  have hα_icc : ∀ k, α k ∈ Icc (-1 : ℝ) 1 := fun k ↦ Ioo_subset_Icc_self (hα_mem k)
  have hq_sq : q_tot ^ 2 = ∑ j : Fin m, (q j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hν_sq : ν_tot ^ 2 = ∑ j : Fin m, (ν j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlagr_zero : (∑ k : Fin K, (u_lagr.eval (α k) - x k) ^ 2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [polyToIntervalH2_eval (by norm_num) _ (hα_icc k),
        Lagrange.eval_interpolate_at_node x hα_inj.injOn (Finset.mem_univ k), sub_self, sq,
        mul_zero]
  have hlagr_obj :
      encoderRegObjective α x q_tot (encoderLamNoiseless N S B q_tot ν_tot) encoderPsi u_lagr =
        thm1Const B * (∑ j : Fin m, ((q j) ^ 2 + (ν j) ^ 2)) * encoderPsi (‖u_lagr‖ ^ 2) *
          (((S + 1 : ℝ) / (N : ℝ)) ^ 3) := by
    rw [encoderRegObjective_def, encoderLamNoiseless_def, hlagr_zero, mul_zero, zero_add, hq_sq,
      hν_sq, Finset.sum_add_distrib]; ring
  exact ⟨(multiOutput_thm3_optimal_encoder_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam hlam_le x α
      hα_icc f hf_c2 hlip hν u_lagr).trans_eq hlagr_obj, fun u_star hu_star ↦
    ((multiOutput_thm3_optimal_encoder_noiseless ℙ hℱ hNS β hβ hβ_mem hB hlam hlam_le x α hα_icc
      f hf_c2 hlip hν u_star).trans (hu_star (Set.mem_univ u_lagr))).trans_eq hlagr_obj⟩

end Papers.arxiv_2406_00300
