module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Arman Adibi, H. Vincent
   Poor, Sanjeev R. Kulkarni, Aritra Mitra, George J. Pappas, "DASA: Delay-Adaptive Multi-Agent
   Stochastic Approximation", arXiv:2403.17247 (v1), https://arxiv.org/abs/2403.17247. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17247.Defs
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.ConditionalExpectation

/-!
# Pathwise Boundedness, Joint-Filtration Measurability, and Markov Conditioning

Provides:
1. Uniform pathwise norm bounds on `dasaIterate` and `dasaDirection` by induction on the
   iteration index $k \in \mathbb{N}$ under `IsLipschitzNoisyOperator`.
2. Adaptedness of `dasaIterate` and `dasaDirection` to `jointFiltration ℱ`, together with automatic
   $L^2$ (`memLp_two_of_norm_le`) and $L^1$ integrability of iterate errors, drift errors, update
   directions, and bias inner products.
3. The Markov-chain + cross-agent independence conditional expectation reduction
   (`\label{eq:firstCond}`, `\label{eq:secondCond}`, `\label{eq:thirdCond}` in Lemma 5) via
   `TauCeti.Probability.IsMarkovChain` and
   `ProbabilityTheory.integral_inner_eq_integral_inner_condExp`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2403_17247

/-! ### Pathwise Uniform Boundedness -/

/-- Pathwise norm bound on the `DASA` update direction $\mathbf{v}_k$ when all iterates up to
time $k$ lie within distance $B \ge 0$ of $\boldsymbol{\theta}^*$. -/
lemma dasaDirection_norm_le {E 𝒪 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ)
    (θStar : E) (hroot_norm : ‖θStar‖ ≤ σ) {B : ℝ} (hB : 0 ≤ B)
    (hθ : ∀ j : ℤ, j ≤ 0 → ‖θ j - θStar‖ ≤ B)
    (k : ℕ) (hθk : ∀ j : ℤ, j ≤ (k : ℤ) → ‖θ j - θStar‖ ≤ B) :
    ‖dasaDirection hN g α θ o τ k‖ ≤ L * (B + 2 * σ) := by
  have _ := hθ
  have hL : 0 < L := hg.L_pos
  have hσ : 1 ≤ σ := hg.sigma_ge_one
  by_cases hact :
      dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 1
  · rw [dasaDirection_of_indicator_eq_one hN g α θ o τ k hact]
    have hM_pos : (0 : ℝ) < dasaQuota N :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := dasaQuota_pos hN; omega))
    have hM_nonneg : 0 ≤ ((dasaQuota N : ℝ)⁻¹) := inv_nonneg.mpr (le_of_lt hM_pos)
    rw [norm_smul, Real.norm_of_nonneg hM_nonneg]
    have hsum :
        ‖∑ i ∈ dasaActiveSet N (stalenessVec θ τ k),
          g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)))‖ ≤
        (dasaQuota N : ℝ) * (L * (B + 2 * σ)) := by
      calc
        ‖∑ i ∈ dasaActiveSet N (stalenessVec θ τ k),
            g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)))‖
            ≤ ∑ i ∈ dasaActiveSet N (stalenessVec θ τ k),
                ‖g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _i ∈ dasaActiveSet N (stalenessVec θ τ k), (L * (B + 2 * σ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hle : (k : ℤ) - (τ i k : ℤ) ≤ (k : ℤ) := by omega
              have h1 : ‖g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)))‖ ≤
                  L * (‖θ ((k : ℤ) - (τ i k : ℤ))‖ + σ) := hg.norm_le _ _
              have h2 : ‖θ ((k : ℤ) - (τ i k : ℤ))‖ ≤ B + σ := by
                calc
                  ‖θ ((k : ℤ) - (τ i k : ℤ))‖
                      = ‖(θ ((k : ℤ) - (τ i k : ℤ)) - θStar) + θStar‖ := by
                          rw [sub_add_cancel]
                  _ ≤ ‖θ ((k : ℤ) - (τ i k : ℤ)) - θStar‖ + ‖θStar‖ := norm_add_le _ _
                  _ ≤ B + σ := add_le_add (hθk _ hle) hroot_norm
              have h3 : L * (‖θ ((k : ℤ) - (τ i k : ℤ))‖ + σ) ≤ L * (B + 2 * σ) := by
                nlinarith
              exact le_trans h1 h3
        _ = (dasaQuota N : ℝ) * (L * (B + 2 * σ)) := by
              rw [Finset.sum_const, card_dasaActiveSet hN, nsmul_eq_mul]
    calc
      ((dasaQuota N : ℝ)⁻¹) *
          ‖∑ i ∈ dasaActiveSet N (stalenessVec θ τ k),
            g (θ ((k : ℤ) - (τ i k : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)))‖
          ≤ ((dasaQuota N : ℝ)⁻¹) * ((dasaQuota N : ℝ) * (L * (B + 2 * σ))) :=
            mul_le_mul_of_nonneg_left hsum hM_nonneg
      _ = L * (B + 2 * σ) := by field_simp
  · have hzero : dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 0 :=
      (dasaIndicator_eq_zero_iff hN _ _).mpr
        (lt_of_not_ge fun hle ↦ hact ((dasaIndicator_eq_one_iff hN _ _).mpr hle))
    rw [dasaDirection_of_indicator_eq_zero hN g α θ o τ k hzero, norm_zero]
    positivity

/-- By induction on $k \in \mathbb{N}$, all `DASA` iterates up to time $k$ are uniformly bounded
in norm across $\omega \in \Omega$. -/
lemma dasaIterate_norm_sub_bound {Ω E 𝒪 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ) (hα : 0 ≤ α)
    (o : Fin N → ℤ → Ω → 𝒪) (τ : Fin N → ℕ → ℕ)
    (θ₀ : Ω → E) (θStar : E) (hroot_norm : ‖θStar‖ ≤ σ)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℤ) (ω : Ω), j ≤ (k : ℤ) →
      ‖dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j - θStar‖ ≤ B := by
  have hL : 0 < L := hg.L_pos
  have hσ : 1 ≤ σ := hg.sigma_ge_one
  induction k with
  | zero =>
    refine ⟨2 * σ, by positivity, fun j ω hj ↦ ?_⟩
    rw [dasaIterate_of_nonpos hN g α _ τ (θ₀ ω) hj]
    calc
      ‖θ₀ ω - θStar‖ = ‖θ₀ ω + (-θStar)‖ := by rw [sub_eq_add_neg]
      _ ≤ ‖θ₀ ω‖ + ‖-θStar‖ := norm_add_le _ _
      _ = ‖θ₀ ω‖ + ‖θStar‖ := by rw [norm_neg]
      _ ≤ σ + σ := add_le_add (hinit_norm ω) hroot_norm
      _ = 2 * σ := by ring
  | succ k ih =>
    rcases ih with ⟨B, hB0, hB⟩
    refine ⟨B + α * (L * (B + 2 * σ)), by positivity, fun j ω hj ↦ ?_⟩
    by_cases hjk : j ≤ (k : ℤ)
    · have h1 := hB j ω hjk
      have h2 : 0 ≤ α * (L * (B + 2 * σ)) := by positivity
      linarith
    · have hjeq : j = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hjeq, dasaIterate_succ]
      have hv := dasaDirection_norm_le hN hg α
        (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω))
        (fun i t ↦ o i t ω) τ θStar hroot_norm hB0 (fun l hl ↦ hB l ω (by omega))
        k (fun l hl ↦ hB l ω hl)
      calc
        ‖dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (k : ℤ) +
            α • dasaDirection hN g α
              (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω))
              (fun i t ↦ o i t ω) τ k - θStar‖
            = ‖(dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (k : ℤ) - θStar) +
                α • dasaDirection hN g α
                  (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω))
                  (fun i t ↦ o i t ω) τ k‖ := by abel_nf
        _ ≤ ‖dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (k : ℤ) - θStar‖ +
              ‖α • dasaDirection hN g α
                (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω))
                (fun i t ↦ o i t ω) τ k‖ := norm_add_le _ _
        _ ≤ B + α * (L * (B + 2 * σ)) := by
              rw [norm_smul, Real.norm_of_nonneg hα]
              exact add_le_add (hB (k : ℤ) ω le_rfl) (mul_le_mul_of_nonneg_left hv hα)

/-! ### Joint-Filtration Measurability and Automatic Integrability -/

/-- Adaptedness of `dasaIterate` and `dasaDirection` to `jointFiltration ℱ`. -/
lemma dasaIterate_stronglyMeasurable {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} (hg_meas : Measurable (Function.uncurry g))
    (α : ℝ) (o : Fin N → ℤ → Ω → 𝒪)
    (ℱ : Fin N → Filtration ℕ mΩ)
    (ho_meas : ∀ i (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀) (k : ℕ) :
    StronglyMeasurable[jointFiltration ℱ k]
      (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (k : ℤ)) := by
  suffices h_all : ∀ k m, m ≤ k →
      StronglyMeasurable[jointFiltration ℱ k]
        (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (m : ℤ)) from
    h_all k k le_rfl
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simpa [dasaIterate_zero] using hθ0_meas
  | succ k ih =>
    have hpast : ∀ j : ℤ, j ≤ (k : ℤ) →
        StronglyMeasurable[jointFiltration ℱ k]
          (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j) := by
      intro j hj
      by_cases hj0 : j ≤ 0
      · have hfn : (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j) = θ₀ := by
          ext ω
          exact dasaIterate_of_nonpos hN g α _ τ (θ₀ ω) hj0
        rw [hfn]
        exact hθ0_meas.mono ((jointFiltration ℱ).mono (Nat.zero_le k))
      · have hjeq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
        have hle_k : j.toNat ≤ k := by omega
        have hfn : (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j) =
            (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (j.toNat : ℤ)) := by
          rw [hjeq]
        rw [hfn]
        exact ih j.toNat hle_k
    have hd_meas : ∀ i : Fin N,
        Measurable[jointFiltration ℱ k]
          (fun ω ↦ stalenessVec
            (dasaIterate hN g α (fun j t ↦ o j t ω) τ (θ₀ ω)) τ k i) := by
      intro i
      have hsub := (hpast ((k : ℤ) - (τ i k : ℤ)) (by omega)).sub (ih k le_rfl)
      simpa [stalenessVec_apply] using hsub.norm.measurable
    have hact_set : MeasurableSet[jointFiltration ℱ k]
        {ω | dasaIndicator hN (dasaThreshold α N)
          (stalenessVec (dasaIterate hN g α (fun j t ↦ o j t ω) τ (θ₀ ω)) τ k) = 1} := by
      have heq : {ω | dasaIndicator hN (dasaThreshold α N)
          (stalenessVec (dasaIterate hN g α (fun j t ↦ o j t ω) τ (θ₀ ω)) τ k) = 1} =
          {ω | dasaQuota N ≤ (Finset.univ.filter (fun j : Fin N ↦
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j ≤
              dasaThreshold α N)).card} := by
        ext ω
        exact dasaIndicator_eq_one_iff_card_le hN _ _
      rw [heq]
      have hcard_eq : ∀ ω, (Finset.univ.filter (fun j : Fin N ↦
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j ≤
              dasaThreshold α N)).card =
          ∑ j : Fin N,
            if stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j ≤
              dasaThreshold α N then (1 : ℕ) else 0 := fun ω ↦ Finset.card_filter _ _
      simp_rw [hcard_eq]
      refine measurableSet_le measurable_const ?_
      refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
      exact Measurable.ite (measurableSet_le (hd_meas j) measurable_const)
        measurable_const measurable_const
    have hmem_set : ∀ i : Fin N, MeasurableSet[jointFiltration ℱ k]
        {ω | i ∈ dasaActiveSet N
          (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k)} := by
      intro i
      have heq : {ω | i ∈ dasaActiveSet N
          (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k)} =
          {ω | (Finset.univ.filter (fun j : Fin N ↦
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j <
              stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∨
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j =
              stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∧
              j < i))).card < dasaQuota N} := by
        ext ω
        exact mem_dasaActiveSet_iff_card_lt _ i
      rw [heq]
      have hcard_eq : ∀ ω, (Finset.univ.filter (fun j : Fin N ↦
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j <
              stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∨
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j =
              stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∧
              j < i))).card =
          ∑ j : Fin N,
            if stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j <
              stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∨
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j =
              stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∧
              j < i) then (1 : ℕ) else 0 := fun ω ↦ Finset.card_filter _ _
      simp_rw [hcard_eq]
      refine measurableSet_lt ?_ measurable_const
      refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hlt_s : MeasurableSet[jointFiltration ℱ k]
          {ω | stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j <
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i} :=
        measurableSet_lt (hd_meas j) (hd_meas i)
      have heq_s : MeasurableSet[jointFiltration ℱ k]
          {ω | stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j =
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∧ j < i} :=
        (measurableSet_eq_fun (hd_meas j) (hd_meas i)).inter
          (MeasurableSet.const (j < i))
      exact Measurable.ite (hlt_s.union heq_s) measurable_const measurable_const
    have hdir_meas : StronglyMeasurable[jointFiltration ℱ k]
        (fun ω ↦ dasaDirection hN g α
          (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω))
          (fun l t ↦ o l t ω) τ k) := by
      have hrew : (fun ω ↦ dasaDirection hN g α
            (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω))
            (fun l t ↦ o l t ω) τ k) =
          (fun ω ↦ if dasaIndicator hN (dasaThreshold α N)
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 then
            ((dasaQuota N : ℝ)⁻¹) • ∑ i : Fin N,
              if i ∈ dasaActiveSet N
                (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
                g (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω) ((k : ℤ) - (τ i k : ℤ)))
                  (o i ((k : ℤ) - (τ i k : ℤ)) ω)
              else 0
          else 0) := by
        ext ω
        by_cases h1 : dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1
        · rw [dasaDirection_of_indicator_eq_one hN g α _ _ τ k h1, ite_eq_left (by simp [h1])]
          congr 1
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        · have hzero : dasaIndicator hN (dasaThreshold α N)
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 0 :=
            (dasaIndicator_eq_zero_iff hN _ _).mpr
              (lt_of_not_ge fun hle ↦ h1 ((dasaIndicator_eq_one_iff hN _ _).mpr hle))
          rw [dasaDirection_of_indicator_eq_zero hN g α _ _ τ k hzero, ite_eq_right h1]
      rw [hrew]
      refine StronglyMeasurable.ite hact_set ?_ stronglyMeasurable_const
      refine (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_).const_smul _
      refine StronglyMeasurable.ite (hmem_set i) ?_ stronglyMeasurable_const
      have harg1 := (hpast ((k : ℤ) - (τ i k : ℤ)) (by omega)).measurable
      have hle_k : ((k : ℤ) - (τ i k : ℤ)).toNat ≤ k := by omega
      have harg2 := (ho_meas i ((k : ℤ) - (τ i k : ℤ))).mono
        ((jointFiltration ℱ).mono hle_k) le_rfl
      exact (hg_meas.comp (harg1.prodMk harg2)).stronglyMeasurable
    have hsucc_eq : (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω)
          ((k + 1 : ℕ) : ℤ)) =
        (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (k : ℤ) +
          α • dasaDirection hN g α
            (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω))
            (fun l t ↦ o l t ω) τ k) := by
      ext ω
      exact dasaIterate_succ hN g α _ τ (θ₀ ω) k
    have hsucc : StronglyMeasurable[jointFiltration ℱ (k + 1)]
        (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) ((k + 1 : ℕ) : ℤ)) := by
      rw [hsucc_eq]
      exact ((ih k le_rfl).mono ((jointFiltration ℱ).mono (Nat.le_succ k))).add
        ((hdir_meas.const_smul α).mono ((jointFiltration ℱ).mono (Nat.le_succ k)))
    intro m hm
    by_cases hmk : m ≤ k
    · exact (ih m hmk).mono ((jointFiltration ℱ).mono (Nat.le_succ k))
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      exact hsucc

/-- Any bounded `AEStronglyMeasurable` function on a finite measure space belongs to `MemLp · 2`
and is `Integrable`. -/
lemma memLp_two_of_norm_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hf_meas : AEStronglyMeasurable f P) {C : ℝ} (hf_bdd : ∀ ω, ‖f ω‖ ≤ C) :
    MemLp f 2 P :=
  MemLp.of_bound hf_meas C (ae_of_all P hf_bdd)

/-! ### Markov-Chain + Cross-Agent Independence Conditioning (`\label{eq:secondCond}`) -/

/-- If `m₁ ⊔ m₂` is independent of `m₃` and `f` is `(m₁ ⊔ m₂)`-strongly measurable and integrable,
then conditioning `f` on `m₁ ⊔ m₃` equals conditioning `f` on `m₁` almost everywhere. -/
theorem condExp_sup_indep {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (hindep : Indep (m₁ ⊔ m₂) m₃ P)
    {f : Ω → E} (hf_meas : StronglyMeasurable[m₁ ⊔ m₂] f) (hf_int : Integrable f P) :
    P[f | m₁ ⊔ m₃] =ᵐ[P] P[f | m₁] := by
  classical
  have hm₁₃ : m₁ ⊔ m₃ ≤ mΩ := sup_le hm₁ hm₃
  have hm₁₂ : m₁ ⊔ m₂ ≤ mΩ := sup_le hm₁ hm₂
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁₃ hf_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun s hms _ ↦ ?_)
    (stronglyMeasurable_condExp.mono le_sup_left).aestronglyMeasurable).symm
  let C : Set (Set Ω) := {s | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₃] B ∧ s = A ∩ B}
  have hpi : IsPiSystem C := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    ext x; simp [and_left_comm, and_assoc]
  have hgen : m₁ ⊔ m₃ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by simp⟩
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact (le_sup_left (a := m₁) (b := m₃) A hA).inter (le_sup_right (a := m₁) (b := m₃) B hB)
  have hbase : ∀ u ∈ C, ∫ ω in u, P[f | m₁] ω ∂P = ∫ ω in u, f ω ∂P := by
    rintro _ ⟨A, B, hA, hB, rfl⟩
    have hind_eq : ∀ g : Ω → E,
        ∫ ω in A ∩ B, g ω ∂P = ∫ ω, (B.indicator (1 : Ω → ℝ) ω) • (A.indicator g ω) ∂P := by
      intro g
      rw [← integral_indicator ((hm₁ A hA).inter (hm₃ B hB))]
      congr 1 with ω
      by_cases hxB : ω ∈ B <;> by_cases hxA : ω ∈ A <;> simp [hxA, hxB]
    rw [hind_eq P[f | m₁], hind_eq f]
    have hB_meas : Measurable[m₃] (B.indicator (1 : Ω → ℝ)) := measurable_const.indicator hB
    have hA_cond : StronglyMeasurable[m₁ ⊔ m₂] (A.indicator P[f | m₁]) :=
      ((stronglyMeasurable_condExp (m := m₁) (μ := P) (f := f)).indicator hA).mono le_sup_left
    have hA_f : StronglyMeasurable[m₁ ⊔ m₂] (A.indicator f) :=
      hf_meas.indicator ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) A hA)
    have hind_fun1 : (B.indicator (1 : Ω → ℝ)) ⟂ᵢ[P] (A.indicator P[f | m₁]) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      simpa using hindep.symm (B.indicator 1 ⁻¹' s) (A.indicator P[f | m₁] ⁻¹' t)
        (hB_meas hs) (hA_cond.measurable ht)
    have hind_fun2 : (B.indicator (1 : Ω → ℝ)) ⟂ᵢ[P] (A.indicator f) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      simpa using hindep.symm (B.indicator 1 ⁻¹' s) (A.indicator f ⁻¹' t)
        (hB_meas hs) (hA_f.measurable ht)
    have hsmul1 := hind_fun1.integral_fun_smul_eq_smul_integral
      (hB_meas.mono hm₃ le_rfl).aestronglyMeasurable
      (hA_cond.aestronglyMeasurable.mono hm₁₂)
    have hsmul2 := hind_fun2.integral_fun_smul_eq_smul_integral
      (hB_meas.mono hm₃ le_rfl).aestronglyMeasurable
      (hA_f.aestronglyMeasurable.mono hm₁₂)
    rw [hsmul1, hsmul2, integral_indicator (hm₁ A hA), integral_indicator (hm₁ A hA),
      setIntegral_condExp hm₁ hf_int hA]
  induction s, hms using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic u hu => exact hbase u hu
  | compl u hmu ih =>
    have h_all : ∫ ω, P[f | m₁] ω ∂P = ∫ ω, f ω ∂P := integral_condExp hm₁
    have h1 := integral_add_compl (hm₁₃ u hmu) (integrable_condExp (μ := P) (m := m₁) (f := f))
    have h2 := integral_add_compl (hm₁₃ u hmu) hf_int
    have hiu := ih (measure_lt_top P u)
    rw [← hiu, ← h_all] at h2
    exact add_left_cancel (h1.trans h2.symm)
  | iUnion f_seq hdisj hmf ih =>
    rw [integral_iUnion (fun n ↦ hm₁₃ _ (hmf n)) hdisj integrable_condExp.integrableOn,
      integral_iUnion (fun n ↦ hm₁₃ _ (hmf n)) hdisj hf_int.integrableOn]
    congr 1 with n
    exact ih n (measure_lt_top P (f_seq n))

/-- From `iIndep` of a family of sub-$\sigma$-algebras, coordinate `i` is independent
of the supremum over all `j ≠ i`. -/
lemma iIndep_indep_iSup_ne {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ) (hind : iIndep m P) (i : ι) :
    Indep (m i) (⨆ (j : ι) (_ : j ≠ i), m j) P := by
  classical
  let p1 : Set (Set Ω) := {s | MeasurableSet[m i] s}
  let p2 : Set (Set Ω) :=
    {s | ∃ (T : Finset ι) (f : ι → Set Ω),
      (∀ j ∈ T, j ≠ i ∧ MeasurableSet[m j] (f j)) ∧ s = ⋂ j ∈ T, f j}
  have hp1 : IsPiSystem p1 := fun _ hs _ ht _ ↦ hs.inter ht
  have hp2 : IsPiSystem p2 := by
    rintro _ ⟨T₁, f₁, hf₁, rfl⟩ _ ⟨T₂, f₂, hf₂, rfl⟩ _
    refine ⟨T₁ ∪ T₂, fun j ↦ (if j ∈ T₁ then f₁ j else Set.univ) ∩
      (if j ∈ T₂ then f₂ j else Set.univ), fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hj with hj1 | hj2
      · refine ⟨(hf₁ j hj1).1, ?_⟩
        by_cases hj2 : j ∈ T₂
        · simp [hj1, hj2, (hf₁ j hj1).2.inter (hf₂ j hj2).2]
        · simp [hj1, hj2, (hf₁ j hj1).2]
      · refine ⟨(hf₂ j hj2).1, ?_⟩
        by_cases hj1 : j ∈ T₁
        · simp [hj1, hj2, (hf₁ j hj1).2.inter (hf₂ j hj2).2]
        · simp [hj1, hj2, (hf₂ j hj2).2]
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ j (hj1 | hj2) <;> simp_all
      · intro h
        refine ⟨fun j hj1 ↦ ?_, fun j hj2 ↦ ?_⟩
        · have := h j (Or.inl hj1); simp_all
        · have := h j (Or.inr hj2); simp_all
  have hgen1 : m i = MeasurableSpace.generateFrom p1 :=
    le_antisymm
      (MeasurableSpace.le_def.mpr fun _ hs ↦ MeasurableSpace.measurableSet_generateFrom hs)
      (MeasurableSpace.generateFrom_le fun _ hs ↦ hs)
  have hgen2 : (⨆ (j : ι) (_ : j ≠ i), m j) = MeasurableSpace.generateFrom p2 := by
    refine le_antisymm (iSup_le fun j ↦ iSup_le fun hji s hs ↦ ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · refine MeasurableSpace.measurableSet_generateFrom
        ⟨{j}, fun _ ↦ s, fun l hl ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hl
      subst hl
      exact ⟨hji, hs⟩
    · rintro _ ⟨T, f, hf, rfl⟩
      refine MeasurableSet.biInter T.countable_toSet fun j hj ↦ ?_
      exact le_iSup₂ (f := fun l (_ : l ≠ i) ↦ m l) j (hf j hj).1 _ (hf j hj).2
  rw [hgen1, hgen2]
  refine IndepSets.indep' (fun s hs ↦ hm i s hs) ?_ hp1 hp2 ?_
  · rintro _ ⟨T, f, hf, rfl⟩
    exact MeasurableSet.biInter T.countable_toSet fun j hj ↦ hm j _ (hf j hj).2
  · rintro A B hA ⟨T, f, hf, rfl⟩
    have hiT : i ∉ T := fun hi ↦ (hf i hi).1 rfl
    let g : ι → Set Ω := fun j ↦ if j = i then A else f j
    have hg_meas : ∀ j ∈ insert i T, MeasurableSet[m j] (g j) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjT
      · simp only [g, ↓reduceIte]; exact hA
      · have hne : j ≠ i := (hf j hjT).1
        simp only [g, hne, ↓reduceIte]; exact (hf j hjT).2
    have hinter : A ∩ (⋂ j ∈ T, f j) = ⋂ j ∈ insert i T, g j := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert, g]
      constructor
      · rintro ⟨hxA, hxT⟩ j (rfl | hjT)
        · simp [hxA]
        · have hne : j ≠ i := (hf j hjT).1
          simp [hne, hxT j hjT]
      · intro hx
        refine ⟨?_, fun j hjT ↦ ?_⟩
        · simpa using hx i (Or.inl rfl)
        · have hne : j ≠ i := (hf j hjT).1
          simpa [hne] using hx j (Or.inr hjT)
    have hprod := hind.meas_biInter (S := insert i T) hg_meas
    have hprod2 := hind.meas_biInter (S := T) (fun j hjT ↦ (hf j hjT).2)
    simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply] at hprod hprod2 ⊢
    rw [hinter, hprod, hprod2, Finset.prod_insert hiT]
    simp only [g, ↓reduceIte]
    congr 1
    refine Finset.prod_congr (M := ℝ≥0∞) rfl fun j hjT ↦ ?_
    have hne : j ≠ i := (hf j hjT).1
    simp [hne]

/-- Conditional expectation of `g (Θ ω) (o i t ω)` given `jointFiltration ℱ tBar` satisfies the
operator mixing bound when `Θ` is `jointFiltration ℱ tBar`-strongly measurable and
`(τMix : ℤ) ≤ t - tBar`. -/
theorem condExp_deltaG_bound_ae {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {g : E → 𝒪 → E} {gbar : E → E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (i : Fin N) (t : ℤ) (tBar : ℕ)
    (ht : (τMix : ℤ) ≤ t - (tBar : ℤ) ∨ (t < (τMix : ℤ) ∧ tBar = 0))
    {Θ : Ω → E} (hΘ_meas : StronglyMeasurable[jointFiltration ℱ tBar] Θ)
    {BΘ : ℝ} (hΘ_bdd : ∀ ω, ‖Θ ω‖ ≤ BΘ) :
    ∀ᵐ ω ∂P,
      ‖P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω‖ ≤
        α ^ 2 * (‖Θ ω‖ + σ) := by
  classical
  have hL : 0 < L := hg.L_pos
  have hσ : 1 ≤ σ := hg.sigma_ge_one
  have hm : jointFiltration ℱ tBar ≤ mΩ := (jointFiltration ℱ).le tBar
  have hfixed : ∀ θ : E, ∀ᵐ ω ∂P,
      ‖P[fun ω' ↦ g θ (o i t ω') | jointFiltration ℱ tBar] ω - gbar θ‖ ≤ α ^ 2 * (‖θ‖ + σ) := by
    intro θ
    have h1 : P[fun ω' ↦ g θ (o i t ω') | jointFiltration ℱ tBar] =ᵐ[P]
        P[fun ω' ↦ g θ (o i t ω') | ℱ i tBar] := by
      have hm₁ : ℱ i tBar ≤ mΩ := (ℱ i).le tBar
      have hm₂ : (⨆ n : ℕ, ℱ i n) ≤ mΩ := iSup_le fun n ↦ (ℱ i).le n
      have hm₃ : (⨆ (j : Fin N) (_ : j ≠ i), ℱ j tBar) ≤ mΩ :=
        iSup_le fun j ↦ iSup_le fun _ ↦ (ℱ j).le tBar
      have hsup_eq : jointFiltration ℱ tBar =
          ℱ i tBar ⊔ (⨆ (j : Fin N) (_ : j ≠ i), ℱ j tBar) := by
        refine le_antisymm (iSup_le fun j ↦ ?_) (sup_le (le_iSup (fun j ↦ ℱ j tBar) i)
          (iSup_le fun j ↦ iSup_le fun _ ↦ le_iSup (fun l ↦ ℱ l tBar) j))
        by_cases hji : j = i
        · subst hji; exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun l (_ : l ≠ i) ↦ ℱ l tBar) j hji) le_sup_right
      have hind_all := iIndep_indep_iSup_ne (fun j ↦ iSup_le fun n ↦ (ℱ j).le n) hobs.indep i
      have hind_sub : Indep (ℱ i tBar ⊔ (⨆ n : ℕ, ℱ i n))
          (⨆ (j : Fin N) (_ : j ≠ i), ℱ j tBar) P := by
        have h12 : ℱ i tBar ⊔ (⨆ n : ℕ, ℱ i n) = ⨆ n : ℕ, ℱ i n :=
          sup_of_le_right (le_iSup (fun n ↦ ℱ i n) tBar)
        rw [h12]
        intro s t hs ht
        refine hind_all s t hs ?_
        exact (iSup_le fun j ↦ iSup_le fun hji ↦
          le_trans (le_iSup (fun n ↦ ℱ j n) tBar)
            (le_iSup₂ (f := fun l (_ : l ≠ i) ↦ ⨆ n, ℱ l n) j hji)) t ht
      have hf_meas : StronglyMeasurable[ℱ i tBar ⊔ (⨆ n : ℕ, ℱ i n)]
          (fun ω' ↦ g θ (o i t ω')) := by
        have ho_eq : (fun ω' ↦ g θ (o i t ω')) = (fun ω' ↦ g θ (o i (t.toNat : ℤ) ω')) := by
          ext ω'; rw [hobs.nonpos_freeze i t ω']
        rw [ho_eq]
        have had : Measurable[ℱ i tBar ⊔ (⨆ n : ℕ, ℱ i n)] (fun ω ↦ o i (t.toNat : ℤ) ω) :=
          Measurable.mono ((hobs.markov i).adapted t.toNat)
            (le_trans (le_iSup (fun n ↦ ℱ i n) t.toNat) le_sup_right) le_rfl
        exact (hg_meas.comp (measurable_const.prodMk had)).stronglyMeasurable
      rw [hsup_eq]
      exact condExp_sup_indep hm₁ hm₂ hm₃ hind_sub hf_meas (hobs.mixing.integrable θ i t)
    have h2 : ∀ᵐ ω ∂P, ‖P[fun ω' ↦ g θ (o i t ω') | ℱ i tBar] ω - gbar θ‖ ≤
        α ^ 2 * (‖θ‖ + σ) := by
      rcases ht with ht_ge | ⟨ht_lt, rfl⟩
      · have h2' := hobs.mixing.mixing θ i t (tBar : ℤ) (Nat.cast_nonneg tBar) ht_ge
        have htoNat : ((tBar : ℤ)).toNat = tBar := Int.toNat_natCast tBar
        rwa [htoNat] at h2'
      · have h2' := hobs.mixing.mixing_init θ i t ht_lt
        simpa using h2'
    filter_upwards [h1, h2] with ω h1ω h2ω
    rwa [h1ω]
  have hΘ_int : Integrable (fun ω' ↦ g (Θ ω') (o i t ω')) P := by
    have hmeas_g : AEStronglyMeasurable (fun ω' ↦ g (Θ ω') (o i t ω')) P := by
      have ho_eq : (fun ω' ↦ g (Θ ω') (o i t ω')) =
          (fun ω' ↦ g (Θ ω') (o i (t.toNat : ℤ) ω')) := by
        ext ω'; rw [hobs.nonpos_freeze i t ω']
      rw [ho_eq]
      have had := Measurable.mono ((hobs.markov i).adapted t.toNat) ((ℱ i).le t.toNat) le_rfl
      exact (hg_meas.comp ((hΘ_meas.mono hm).measurable.prodMk had)).aestronglyMeasurable
    refine (MemLp.of_bound hmeas_g (L * (max BΘ 0 + σ)) (ae_of_all P fun ω' ↦ ?_)).integrable
      one_le_two
    calc
      ‖g (Θ ω') (o i t ω')‖ ≤ L * (‖Θ ω'‖ + σ) := hg.norm_le _ _
      _ ≤ L * (max BΘ 0 + σ) := by
            have := le_trans (hΘ_bdd ω') (le_max_left BΘ 0)
            nlinarith
  let Θn : ℕ → Ω → E := fun n ω ↦ hΘ_meas.approxBounded (max BΘ 0) n ω
  have hΘn_meas : ∀ n, StronglyMeasurable[jointFiltration ℱ tBar] (Θn n) :=
    fun n ↦ (hΘ_meas.approxBounded (max BΘ 0) n).stronglyMeasurable
  have hΘn_bdd : ∀ n ω, ‖Θn n ω‖ ≤ max BΘ 0 :=
    fun n ω ↦ StronglyMeasurable.norm_approxBounded_le hΘ_meas (le_max_right BΘ 0) n ω
  have hΘn_tendsto : ∀ ω, Tendsto (fun n ↦ Θn n ω) atTop (nhds (Θ ω)) :=
    fun ω ↦ StronglyMeasurable.tendsto_approxBounded_of_norm_le hΘ_meas
      (le_trans (hΘ_bdd ω) (le_max_left BΘ 0))
  have hn_int : ∀ n : ℕ, Integrable (fun ω' ↦ g (Θn n ω') (o i t ω')) P := by
    intro n
    have hmeas_n : AEStronglyMeasurable (fun ω' ↦ g (Θn n ω') (o i t ω')) P := by
      have ho_eq : (fun ω' ↦ g (Θn n ω') (o i t ω')) =
          (fun ω' ↦ g (Θn n ω') (o i (t.toNat : ℤ) ω')) := by
        ext ω'; rw [hobs.nonpos_freeze i t ω']
      rw [ho_eq]
      have had := Measurable.mono ((hobs.markov i).adapted t.toNat) ((ℱ i).le t.toNat) le_rfl
      exact (hg_meas.comp (((hΘn_meas n).mono hm).measurable.prodMk had)).aestronglyMeasurable
    refine (MemLp.of_bound hmeas_n (L * (max BΘ 0 + σ))
      (ae_of_all P fun ω' ↦ ?_)).integrable one_le_two
    have h1 := hg.norm_le (Θn n ω') (o i t ω')
    have h2 := hΘn_bdd n ω'
    nlinarith
  have happrox_bound : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ‖P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω - gbar (Θn n ω)‖ ≤
        α ^ 2 * (‖Θn n ω‖ + σ) := by
    intro n
    have hfin : Set.Finite (Set.range (Θn n)) :=
      @SimpleFunc.finite_range' Ω (jointFiltration ℱ tBar) E (hΘ_meas.approxBounded (max BΘ 0) n)
    let sr : Finset E := hfin.toFinset
    have hall_vals : ∀ᵐ ω ∂P, ∀ v ∈ (sr : Set E),
        ‖P[fun ω' ↦ g v (o i t ω') | jointFiltration ℱ tBar] ω - gbar v‖ ≤
          α ^ 2 * (‖v‖ + σ) :=
      (ae_ball_iff (Finset.countable_toSet sr)).mpr fun v _ ↦ hfixed v
    have hpiece : ∀ v ∈ sr,
        P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] =ᵐ[P]
          fun ω ↦ if Θn n ω = v then P[fun ω' ↦ g v (o i t ω') | jointFiltration ℱ tBar] ω else
            P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω := by
      intro v _
      have hA : MeasurableSet[jointFiltration ℱ tBar] {ω | Θn n ω = v} :=
        (hΘn_meas n).measurable (MeasurableSet.singleton v)
      have hind := condExp_indicator (m := jointFiltration ℱ tBar) (hn_int n) hA
      have hind_v := condExp_indicator (m := jointFiltration ℱ tBar)
        (hobs.mixing.integrable v i t) hA
      have hcongr : {ω | Θn n ω = v}.indicator (fun ω' ↦ g (Θn n ω') (o i t ω')) =
          {ω | Θn n ω = v}.indicator (fun ω' ↦ g v (o i t ω')) := by
        ext ω
        by_cases hω : Θn n ω = v <;> simp [hω]
      filter_upwards [hind, hind_v] with ω h1 h2
      by_cases hω : Θn n ω = v
      · simp only [hω, ↓reduceIte]
        have h1' : P[{ω | Θn n ω = v}.indicator (fun ω' ↦ g (Θn n ω') (o i t ω')) |
            jointFiltration ℱ tBar] ω =
            P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω := by
          rw [h1, Set.indicator_of_mem hω]
        have h2' : P[{ω | Θn n ω = v}.indicator (fun ω' ↦ g v (o i t ω')) |
            jointFiltration ℱ tBar] ω =
            P[fun ω' ↦ g v (o i t ω') | jointFiltration ℱ tBar] ω := by
          rw [h2, Set.indicator_of_mem hω]
        rw [← h1', hcongr, h2']
      · simp [hω]
    have hpieces_all : ∀ᵐ ω ∂P, ∀ v ∈ (sr : Set E),
        Θn n ω = v → P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω =
          P[fun ω' ↦ g v (o i t ω') | jointFiltration ℱ tBar] ω := by
      rw [ae_ball_iff (Finset.countable_toSet sr)]
      intro v hv
      filter_upwards [hpiece v hv] with ω hω hsv
      simpa [hsv] using hω
    filter_upwards [hall_vals, hpieces_all] with ω hvals hp
    have hmem : Θn n ω ∈ (sr : Set E) := hfin.mem_toFinset.mpr ⟨ω, rfl⟩
    rw [hp (Θn n ω) hmem rfl]
    exact hvals (Θn n ω) hmem
  have hL1_tendsto : Tendsto (fun n ↦
      ∫ ω, ‖P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω -
        P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω‖ ∂P) atTop (nhds 0) := by
    have hdom_zero : Tendsto (fun n ↦ L * ∫ ω, ‖Θn n ω - Θ ω‖ ∂P) atTop (nhds 0) := by
      have h0 : Tendsto (fun n ↦ ∫ ω, ‖Θn n ω - Θ ω‖ ∂P) atTop
          (nhds (∫ _ω : Ω, (0 : ℝ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ 2 * max BΘ 0)
          (fun n ↦ (((hΘn_meas n).sub hΘ_meas).norm.aestronglyMeasurable.mono hm))
          (integrable_const _) (fun n ↦ ae_of_all P fun ω ↦ ?_)
          (ae_of_all P fun ω ↦ ?_)
        · rw [Real.norm_of_nonneg (norm_nonneg _)]
          have h1 := norm_sub_le (Θn n ω) (Θ ω)
          have h2 := hΘn_bdd n ω
          have h3 := le_trans (hΘ_bdd ω) (le_max_left BΘ 0)
          linarith
        · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hΘn_tendsto ω))
      simp only [integral_zero] at h0
      simpa using h0.const_mul L
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom_zero
    have hae_le : ∀ᵐ ω ∂P,
        ‖P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω -
          P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω‖ ≤
        P[fun ω' ↦ L * ‖Θn n ω' - Θ ω'‖ | jointFiltration ℱ tBar] ω := by
      have hsub := condExp_sub (hn_int n) hΘ_int (jointFiltration ℱ tBar)
      have hnorm := norm_condExp_le (μ := P) (m := jointFiltration ℱ tBar)
        (fun ω' ↦ g (Θn n ω') (o i t ω') - g (Θ ω') (o i t ω'))
      have hmono := condExp_mono (μ := P) (m := jointFiltration ℱ tBar)
        ((hn_int n).sub hΘ_int).norm
        (((MemLp.of_bound
          (((hΘn_meas n).sub hΘ_meas).norm.aestronglyMeasurable.mono hm)
          (2 * max BΘ 0) (ae_of_all P fun ω' ↦ ?_)).integrable one_le_two).const_mul L)
        (ae_of_all P fun ω' ↦ hg.lip _ _ _)
      · filter_upwards [hsub, hnorm, hmono] with ω h1 h2 h3
        change ‖P[(fun ω' ↦ g (Θn n ω') (o i t ω')) - (fun ω' ↦ g (Θ ω') (o i t ω')) |
          jointFiltration ℱ tBar] ω‖ ≤ _ at h2
        rw [h1, Pi.sub_apply] at h2
        exact le_trans h2 h3
      · dsimp only [Pi.sub_apply]
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have h1 := norm_sub_le (Θn n ω') (Θ ω')
        have h2 := hΘn_bdd n ω'
        have h3 := le_trans (hΘ_bdd ω') (le_max_left BΘ 0)
        linarith
    have hint_diff : Integrable (fun ω ↦
        ‖P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω -
          P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω‖) P :=
      (integrable_condExp.sub integrable_condExp).norm
    calc
      ∫ ω, ‖P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω -
            P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω‖ ∂P
          ≤ ∫ ω, P[fun ω' ↦ L * ‖Θn n ω' - Θ ω'‖ | jointFiltration ℱ tBar] ω ∂P :=
            integral_mono_ae hint_diff integrable_condExp hae_le
      _ = ∫ ω, L * ‖Θn n ω - Θ ω‖ ∂P := integral_condExp hm
      _ = L * ∫ ω, ‖Θn n ω - Θ ω‖ ∂P := integral_const_mul _ _
  have hmeas_in : TendstoInMeasure P
      (fun n ω ↦ P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω) atTop
      (P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar]) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top ?_
    have heLp : (fun n ↦ eLpNorm
        ((fun ω ↦ P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω) -
          P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar]) 1 P) =
        fun n ↦ ENNReal.ofReal (∫ ω,
          ‖P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω -
            P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω‖ ∂P) := by
      ext n
      have hint_sub : Integrable
          ((fun ω ↦ P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω) -
            P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar]) P :=
        integrable_condExp.sub integrable_condExp
      rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hint_sub]
      · rfl
      · exact hint_sub.aestronglyMeasurable
    rw [heLp]
    simpa using ENNReal.tendsto_ofReal hL1_tendsto
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas_in.exists_seq_tendsto_ae
  have hall_n : ∀ᵐ ω ∂P, ∀ n,
      ‖P[fun ω' ↦ g (Θn n ω') (o i t ω') | jointFiltration ℱ tBar] ω - gbar (Θn n ω)‖ ≤
        α ^ 2 * (‖Θn n ω‖ + σ) :=
    ae_all_iff.mpr happrox_bound
  have hcont_g : Continuous gbar :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (hlip_gbar y x) ((lt_div_iff₀' hL).mp hy)⟩
  have hgbar_meas : StronglyMeasurable[jointFiltration ℱ tBar] (fun ω' ↦ gbar (Θ ω')) :=
    hcont_g.comp_stronglyMeasurable hΘ_meas
  have hgbar_int : Integrable (fun ω' ↦ gbar (Θ ω')) P := by
    refine (MemLp.of_bound (hgbar_meas.aestronglyMeasurable.mono hm)
      (‖gbar 0‖ + L * max BΘ 0) (ae_of_all P fun ω' ↦ ?_)).integrable one_le_two
    have hlip0 := hlip_gbar (Θ ω') 0
    rw [sub_zero] at hlip0
    have hΘ1 := le_trans (hΘ_bdd ω') (le_max_left BΘ 0)
    calc
      ‖gbar (Θ ω')‖ = ‖gbar 0 + (gbar (Θ ω') - gbar 0)‖ := by abel_nf
      _ ≤ ‖gbar 0‖ + ‖gbar (Θ ω') - gbar 0‖ := norm_add_le _ _
      _ ≤ ‖gbar 0‖ + L * max BΘ 0 := by nlinarith
  have hcond_sub :
      P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] =ᵐ[P]
        fun ω ↦ gbar (Θ ω) - P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω := by
    have h1 := condExp_sub hgbar_int hΘ_int (jointFiltration ℱ tBar)
    have h2 := condExp_of_stronglyMeasurable hm hgbar_meas hgbar_int
    filter_upwards [h1] with ω h1ω
    change P[(fun ω' ↦ gbar (Θ ω')) - (fun ω' ↦ g (Θ ω') (o i t ω')) |
      jointFiltration ℱ tBar] ω = _
    rw [h1ω, Pi.sub_apply, h2]
  filter_upwards [hall_n, hφ_ae, hcond_sub] with ω hω_n hω_ae hω_sub
  rw [hω_sub, norm_sub_rev]
  have hlim_lhs : Tendsto (fun k ↦
      ‖P[fun ω' ↦ g (Θn (φ k) ω') (o i t ω') | jointFiltration ℱ tBar] ω -
        gbar (Θn (φ k) ω)‖)
      atTop (nhds ‖P[fun ω' ↦ g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω - gbar (Θ ω)‖) := by
    have h2 := (hcont_g.tendsto (Θ ω)).comp ((hΘn_tendsto ω).comp hφ_mono.tendsto_atTop)
    exact (hω_ae.sub h2).norm
  have hlim_rhs : Tendsto (fun k ↦ α ^ 2 * (‖Θn (φ k) ω‖ + σ))
      atTop (nhds (α ^ 2 * (‖Θ ω‖ + σ))) := by
    have h1 := ((hΘn_tendsto ω).comp hφ_mono.tendsto_atTop).norm
    exact (h1.add tendsto_const_nhds).const_mul (α ^ 2)
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦ hω_n (φ k)

/-- Inner-product expectation bound for `ΔG_{i,k}` against any `jointFiltration ℱ tBar`-strongly
measurable vector `Z` (`\label{eq:firstCond}`–`\label{eq:thirdCond}`), via
`ProbabilityTheory.integral_inner_eq_integral_inner_condExp`. -/
theorem integral_inner_deltaG_le {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {g : E → 𝒪 → E} {gbar : E → E} {L σ α : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (i : Fin N) (t : ℤ) (tBar : ℕ)
    (ht : (τMix : ℤ) ≤ t - (tBar : ℤ) ∨ (t < (τMix : ℤ) ∧ tBar = 0))
    {Z Θ : Ω → E}
    (hZ_meas : StronglyMeasurable[jointFiltration ℱ tBar] Z)
    {BZ : ℝ} (hZ_bdd : ∀ ω, ‖Z ω‖ ≤ BZ)
    (hΘ_meas : StronglyMeasurable[jointFiltration ℱ tBar] Θ)
    {BΘ : ℝ} (hΘ_bdd : ∀ ω, ‖Θ ω‖ ≤ BΘ) :
    ∫ ω, ⟪Z ω, gbar (Θ ω) - g (Θ ω) (o i t ω)⟫_ℝ ∂P ≤
      ∫ ω, ‖Z ω‖ * (α ^ 2 * (‖Θ ω‖ + σ)) ∂P := by
  have hL : 0 < L := hg.L_pos
  have hσ : 1 ≤ σ := hg.sigma_ge_one
  have hm : jointFiltration ℱ tBar ≤ mΩ := (jointFiltration ℱ).le tBar
  have hZ_memLp : MemLp Z 2 P :=
    memLp_two_of_norm_le (hZ_meas.aestronglyMeasurable.mono hm) hZ_bdd
  have hcont : Continuous gbar :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (hlip_gbar y x) ((lt_div_iff₀' hL).mp hy)⟩
  have hΔG_meas : AEStronglyMeasurable (fun ω ↦ gbar (Θ ω) - g (Θ ω) (o i t ω)) P := by
    have h1 : AEStronglyMeasurable (fun ω ↦ gbar (Θ ω)) P :=
      (hcont.comp_stronglyMeasurable (hΘ_meas.mono hm)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω ↦ g (Θ ω) (o i t ω)) P := by
      have ho_eq : (fun ω ↦ g (Θ ω) (o i t ω)) = (fun ω ↦ g (Θ ω) (o i (t.toNat : ℤ) ω)) := by
        ext ω; rw [hobs.nonpos_freeze i t ω]
      rw [ho_eq]
      have had := Measurable.mono ((hobs.markov i).adapted t.toNat) ((ℱ i).le t.toNat) le_rfl
      exact (hg_meas.comp ((hΘ_meas.mono hm).measurable.prodMk had)).aestronglyMeasurable
    exact h1.sub h2
  have hΔG_bdd : ∀ ω, ‖gbar (Θ ω) - g (Θ ω) (o i t ω)‖ ≤
      (‖gbar 0‖ + L * max BΘ 0) + L * (max BΘ 0 + σ) := by
    intro ω
    have h1 : ‖gbar (Θ ω)‖ ≤ ‖gbar 0‖ + L * max BΘ 0 := by
      have hlip0 := hlip_gbar (Θ ω) 0
      rw [sub_zero] at hlip0
      have hΘ1 := le_trans (hΘ_bdd ω) (le_max_left BΘ 0)
      calc
        ‖gbar (Θ ω)‖ = ‖gbar 0 + (gbar (Θ ω) - gbar 0)‖ := by abel_nf
        _ ≤ ‖gbar 0‖ + ‖gbar (Θ ω) - gbar 0‖ := norm_add_le _ _
        _ ≤ ‖gbar 0‖ + L * max BΘ 0 := by nlinarith
    have h2 : ‖g (Θ ω) (o i t ω)‖ ≤ L * (max BΘ 0 + σ) := by
      have hΘ1 := le_trans (hΘ_bdd ω) (le_max_left BΘ 0)
      calc
        ‖g (Θ ω) (o i t ω)‖ ≤ L * (‖Θ ω‖ + σ) := hg.norm_le _ _
        _ ≤ L * (max BΘ 0 + σ) := by nlinarith
    calc
      ‖gbar (Θ ω) - g (Θ ω) (o i t ω)‖ ≤ ‖gbar (Θ ω)‖ + ‖g (Θ ω) (o i t ω)‖ := norm_sub_le _ _
      _ ≤ (‖gbar 0‖ + L * max BΘ 0) + L * (max BΘ 0 + σ) := add_le_add h1 h2
  have hΔG_memLp : MemLp (fun ω ↦ gbar (Θ ω) - g (Θ ω) (o i t ω)) 2 P :=
    memLp_two_of_norm_le hΔG_meas hΔG_bdd
  have htower := ProbabilityTheory.integral_inner_eq_integral_inner_condExp hm hΔG_memLp
    hZ_meas.aestronglyMeasurable hZ_memLp
  have hae := condExp_deltaG_bound_ae hg hg_meas hlip_gbar hobs i t tBar ht hΘ_meas hΘ_bdd
  have hsymm1 : (∫ ω, ⟪Z ω, gbar (Θ ω) - g (Θ ω) (o i t ω)⟫_ℝ ∂P) =
      ∫ ω, inner ℝ (gbar (Θ ω) - g (Θ ω) (o i t ω)) (Z ω) ∂P := by
    congr 1 with ω; exact real_inner_comm _ _
  have hsymm2 : (∫ ω, inner ℝ
      (P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω) (Z ω) ∂P) =
      ∫ ω, ⟪Z ω,
        P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω⟫_ℝ ∂P := by
    congr 1 with ω; exact real_inner_comm _ _
  rw [hsymm1, htower, hsymm2]
  have hint_lhs : Integrable
      (fun ω ↦ ⟪Z ω,
        P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω⟫_ℝ) P := by
    have hfun_eq :
        (fun ω ↦ ⟪Z ω,
          P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω⟫_ℝ) =
        (fun ω ↦ inner ℝ
          (P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω)
          (Z ω)) := by
      ext ω; exact real_inner_comm _ _
    rw [hfun_eq]
    exact (L2.integrable_inner (𝕜 := ℝ) ((hΔG_memLp.condExp one_le_two).toLp _)
      (hZ_memLp.toLp Z)).congr (by
        filter_upwards [(hΔG_memLp.condExp one_le_two).coeFn_toLp, hZ_memLp.coeFn_toLp] with
          ω h1 h2
        rw [h1, h2])
  have hint_rhs : Integrable (fun ω ↦ ‖Z ω‖ * (α ^ 2 * (‖Θ ω‖ + σ))) P := by
    have hm_rhs : AEStronglyMeasurable (fun ω ↦ ‖Z ω‖ * (α ^ 2 * (‖Θ ω‖ + σ))) P :=
      (hZ_meas.norm.aestronglyMeasurable.mono hm).mul
        (((hΘ_meas.norm.aestronglyMeasurable.mono hm).add
          aestronglyMeasurable_const).const_mul _)
    refine (MemLp.of_bound hm_rhs (max BZ 0 * (α ^ 2 * (max BΘ 0 + σ)))
      (ae_of_all P fun ω ↦ ?_)).integrable one_le_two
    rw [Real.norm_of_nonneg (by positivity)]
    have hZ1 := le_trans (hZ_bdd ω) (le_max_left BZ 0)
    have hΘ1 := le_trans (hΘ_bdd ω) (le_max_left BΘ 0)
    have hfac : 0 ≤ α ^ 2 * (‖Θ ω‖ + σ) := by positivity
    exact mul_le_mul hZ1 (by nlinarith) hfac (by positivity)
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [hae] with ω hω
  calc
    ⟪Z ω, P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω⟫_ℝ
        ≤ ‖Z ω‖ *
            ‖P[fun ω' ↦ gbar (Θ ω') - g (Θ ω') (o i t ω') | jointFiltration ℱ tBar] ω‖ :=
          real_inner_le_norm _ _
    _ ≤ ‖Z ω‖ * (α ^ 2 * (‖Θ ω‖ + σ)) :=
          mul_le_mul_of_nonneg_left hω (norm_nonneg _)

/-! ### Integer-Time Adaptedness and Square-Integrability Helpers -/

lemma ho_jointFiltration_measurable {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {N : ℕ} {g : E → 𝒪 → E} {gbar : E → E}
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)] {α σ : ℝ} {τMix : ℕ}
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (i : Fin N) (t : ℤ) : Measurable[jointFiltration ℱ t.toNat] (o i t) := by
  have heq : o i t = o i (t.toNat : ℤ) := by
    ext ω; exact hobs.nonpos_freeze i t ω
  rw [heq]
  exact Measurable.mono ((hobs.markov i).adapted t.toNat)
    (le_iSup (fun j ↦ ℱ j t.toNat) i) le_rfl

lemma dasaIterate_int_stronglyMeasurable {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} (hg_meas : Measurable (Function.uncurry g))
    (α : ℝ) (o : Fin N → ℤ → Ω → 𝒪) (ℱ : Fin N → Filtration ℕ mΩ)
    (ho_meas : ∀ i (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀) (j : ℤ) :
    StronglyMeasurable[jointFiltration ℱ j.toNat]
      (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j) := by
  by_cases hj0 : j ≤ 0
  · have hfn : (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j) = θ₀ := by
      ext ω; exact dasaIterate_of_nonpos hN g α _ τ (θ₀ ω) hj0
    rw [hfn]
    exact hθ0_meas.mono ((jointFiltration ℱ).mono (Nat.zero_le _))
  · have hjeq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have hfn : (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j) =
        (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (j.toNat : ℤ)) := by
      rw [hjeq]
    rw [hfn]
    exact dasaIterate_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas j.toNat

lemma dasaIterate_int_norm_le {Ω E 𝒪 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ) (hα : 0 ≤ α)
    (o : Fin N → ℤ → Ω → 𝒪) (τ : Fin N → ℕ → ℕ)
    (θ₀ : Ω → E) (θStar : E) (hroot_norm : ‖θStar‖ ≤ σ)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (j : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ :=
    dasaIterate_norm_sub_bound hN hg hα o τ θ₀ θStar hroot_norm hinit_norm j.toNat
  have hσ0 : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
  refine ⟨B + σ, by positivity, fun ω ↦ ?_⟩
  calc
    ‖dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j‖
        = ‖(dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j - θStar) + θStar‖ := by
            rw [sub_add_cancel]
    _ ≤ ‖dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j - θStar‖ + ‖θStar‖ :=
          norm_add_le _ _
    _ ≤ B + σ := add_le_add (hB j ω (Int.self_le_toNat j)) hroot_norm

lemma integrable_sq_of_norm_le {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hf_meas : AEStronglyMeasurable f P) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  refine (memLp_two_of_norm_le (hf_meas.norm.pow 2) (C := C ^ 2) fun ω ↦ ?_).integrable one_le_two
  dsimp only [Pi.pow_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hC]; exact hf_bdd ω)

lemma integrable_dasaIterate_sub_sq {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g)) (hα : 0 ≤ α)
    (o : Fin N → ℤ → Ω → 𝒪) (ℱ : Fin N → Filtration ℕ mΩ)
    (ho_meas : ∀ i (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E) (θStar : E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hroot_norm : ‖θStar‖ ≤ σ) (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (j : ℤ) :
    Integrable (fun ω ↦
      ‖dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j - θStar‖ ^ 2) P := by
  obtain ⟨B, hB0, hB⟩ :=
    dasaIterate_norm_sub_bound hN hg hα o τ θ₀ θStar hroot_norm hinit_norm j.toNat
  have hm : AEStronglyMeasurable
      (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j - θStar) P :=
    (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas j).sub
      (stronglyMeasurable_const (b := θStar))).mono
        ((jointFiltration ℱ).le j.toNat)).aestronglyMeasurable
  exact integrable_sq_of_norm_le hm hB0 fun ω ↦ hB j ω (Int.self_le_toNat j)

lemma integrable_dasaIterate_diff_sq {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g)) (hα : 0 ≤ α)
    (o : Fin N → ℤ → Ω → 𝒪) (ℱ : Fin N → Filtration ℕ mΩ)
    (ho_meas : ∀ i (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E) (θStar : E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hroot_norm : ‖θStar‖ ≤ σ) (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (j₁ j₂ : ℤ) :
    Integrable (fun ω ↦
      ‖dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j₁ -
        dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j₂‖ ^ 2) P := by
  obtain ⟨C₁, hC₁, hB₁⟩ :=
    dasaIterate_int_norm_le hN hg hα o τ θ₀ θStar hroot_norm hinit_norm j₁
  obtain ⟨C₂, hC₂, hB₂⟩ :=
    dasaIterate_int_norm_le hN hg hα o τ θ₀ θStar hroot_norm hinit_norm j₂
  have hm₁ : AEStronglyMeasurable
      (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j₁) P :=
    ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas j₁).mono
      ((jointFiltration ℱ).le j₁.toNat)).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable
      (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) j₂) P :=
    ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas j₂).mono
      ((jointFiltration ℱ).le j₂.toNat)).aestronglyMeasurable
  exact integrable_sq_of_norm_le (hm₁.sub hm₂) (add_nonneg hC₁ hC₂) fun ω ↦
    le_trans (norm_sub_le _ _) (add_le_add (hB₁ ω) (hB₂ ω))

lemma integrable_dasaDirection_sq {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {L σ α : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g)) (hα : 0 < α)
    (o : Fin N → ℤ → Ω → 𝒪) (ℱ : Fin N → Filtration ℕ mΩ)
    (ho_meas : ∀ i (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E) (θStar : E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hroot_norm : ‖θStar‖ ≤ σ) (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (k : ℕ) :
    Integrable (fun ω ↦
      ‖dasaDirection hN g α (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω))
        (fun i t ↦ o i t ω) τ k‖ ^ 2) P := by
  obtain ⟨B, hB0, hB⟩ :=
    dasaIterate_norm_sub_bound hN hg (le_of_lt hα) o τ θ₀ θStar hroot_norm hinit_norm k
  have hL : 0 < L := hg.L_pos
  have hσ : 1 ≤ σ := hg.sigma_ge_one
  have hv_bdd : ∀ ω,
      ‖dasaDirection hN g α (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω))
        (fun i t ↦ o i t ω) τ k‖ ≤ L * (B + 2 * σ) := fun ω ↦
    dasaDirection_norm_le hN hg α _ _ τ θStar hroot_norm hB0
      (fun l hl ↦ hB l ω (le_trans hl (Nat.cast_nonneg k))) k (fun l hl ↦ hB l ω hl)
  have hm_next : AEStronglyMeasurable
      (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) ((k + 1 : ℕ) : ℤ)) P :=
    ((dasaIterate_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas (k + 1)).mono
      ((jointFiltration ℱ).le (k + 1))).aestronglyMeasurable
  have hm_curr : AEStronglyMeasurable
      (fun ω ↦ dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (k : ℤ)) P :=
    ((dasaIterate_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas k).mono
      ((jointFiltration ℱ).le k)).aestronglyMeasurable
  have hv_eq : (fun ω ↦
      dasaDirection hN g α (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω))
        (fun i t ↦ o i t ω) τ k) =
      fun ω ↦ α⁻¹ •
        (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) ((k + 1 : ℕ) : ℤ) -
          dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (k : ℤ)) := by
    ext ω
    rw [dasaIterate_succ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hα),
      one_smul]
  have hm_v : AEStronglyMeasurable (fun ω ↦
      dasaDirection hN g α (dasaIterate hN g α (fun i t ↦ o i t ω) τ (θ₀ ω))
        (fun i t ↦ o i t ω) τ k) P := by
    rw [hv_eq]
    exact (hm_next.sub hm_curr).const_smul α⁻¹
  exact integrable_sq_of_norm_le hm_v (by positivity) hv_bdd

end Papers.arxiv_2403_17247
