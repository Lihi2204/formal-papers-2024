module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.PolynomialMoments

/-!
# Model Equivalence among PGD, WPGD, Linear Attention, and H3 SSM

Formalizes Lemma 3, Lemma 4, and Proposition 1 of Section 2 and Appendix A: under Assumptions 1
and 2 (`HasZeroOddDataMoments` and `HasIndependentZeroOddNoise`), optimizing single-layer linear
attention has the same optimal population risk as one-step PGD, optimizing the gated-convolution
H3 SSM has the same optimal population risk as one-step WPGD, and under demonstration
exchangeability (`HasExchangeableDemos`), optimal WPGD and H3 SSM reduce to one-step PGD (realized
by the all-ones filter in H3 SSM).

## Main declarations

- `Papers.arxiv_2407_10005.attRisk_eq_pgdRisk_add_sq`,
  `Papers.arxiv_2407_10005.pgdRisk_attEffectiveWeight_le_attRisk`,
  `Papers.arxiv_2407_10005.optAttRisk_eq_optPgdRisk`,
  `Papers.arxiv_2407_10005.attResidual_ae_eq_zero_of_attRisk_eq_opt`:
  Lemma 3, risk identity, reduction, and `a.e.` residual vanishing.
- `Papers.arxiv_2407_10005.ssmRisk_eq_wpgdRisk_add_sq`,
  `Papers.arxiv_2407_10005.wpgdRisk_ssmEffective_le_ssmRisk`,
  `Papers.arxiv_2407_10005.optSsmRisk_eq_optWpgdRisk`,
  `Papers.arxiv_2407_10005.wpgdRisk_eq_pgdRisk_meanWeight_add_sq`,
  `Papers.arxiv_2407_10005.optWpgdRisk_eq_optPgdRisk`,
  `Papers.arxiv_2407_10005.optSsmRisk_eq_optPgdRisk`:
  Lemma 4 (`\eqref{lemma ssm=wpgd eq1}`, `\eqref{lemma ssm=wpgd eq2}`).
- `Papers.arxiv_2407_10005.optRisk_equivalence`,
  `Papers.arxiv_2407_10005.ssmRisk_allOnesFilter_eq_optSsmRisk`,
  `Papers.arxiv_2407_10005.optSsmRisk_allOnesFilter_eq_optSsmRisk`,
  `Papers.arxiv_2407_10005.optRisk_equivalence_of_condIndep`,
  `Papers.arxiv_2407_10005.optRisk_equivalence_of_condIndep_indepQuery`,
  `Papers.arxiv_2407_10005.optRisk_equivalence_of_condIndepFun`,
  `Papers.arxiv_2407_10005.optRisk_equivalence_of_condIndepFun_indepQuery`:
  Proposition 1, including conditional i.i.d. demonstrations given `(x, β)`.

## Source correspondence

- `sec/setup.tex`: `\label{lemma:eqv}` (lines 168–182).
- `app/simplified.tex`:
  `\label{lemma gd=att}`, `\eqref{gd=att eq 2}`, `\eqref{lemma ssm=wpgd eq1}`,
  `\eqref{lemma ssm=wpgd eq2}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace Papers.arxiv_2407_10005

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-! ### 1. Lemma 3: Equivalence between linear attention and 1-step PGD -/

/-- Under `HasZeroOddDataMoments` and `HasIndependentZeroOddNoise`, the linear attention risk
splits orthogonally into the effective 1-step PGD risk plus the squared residual norm. -/
theorem attRisk_eq_pgdRisk_add_sq {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    attRisk P X x β ξ ξ_query Wk Wq Wv v =
      pgdRisk P X x β ξ ξ_query (attEffectiveWeight Wk Wq Wv v) +
        ∫ ω, (attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P := by
  rw [attRisk_def]
  simp_rw [attPred_eq_pgdPred_add_attResidual]
  exact integral_pgdPred_add_attResidual_sq h_data h_noise Wk Wq Wv v

/-- For any attention parameters `(Wk, Wq, Wv, v)` under `HasZeroOddDataMoments` and
`HasIndependentZeroOddNoise`, the effective 1-step PGD weight achieves at most the same population
risk. -/
theorem pgdRisk_attEffectiveWeight_le_attRisk {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    pgdRisk P X x β ξ ξ_query (attEffectiveWeight Wk Wq Wv v) ≤
      attRisk P X x β ξ ξ_query Wk Wq Wv v := by
  rw [attRisk_eq_pgdRisk_add_sq h_data h_noise]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Under `HasZeroOddDataMoments` and `HasIndependentZeroOddNoise`, the optimal population risks
of single-layer linear attention and 1-step PGD coincide:
$\mathcal{L}_{\mathrm{att}}^\star = \mathcal{L}_{\mathrm{gd}}^\star$. -/
theorem optAttRisk_eq_optPgdRisk {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query) :
    optAttRisk P X x β ξ ξ_query = optPgdRisk P X x β ξ ξ_query := by
  apply le_antisymm
  · rw [optPgdRisk_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro r ⟨W, rfl⟩
    rw [← attRisk_ofPgd P X x β ξ ξ_query W]
    exact optAttRisk_le P X x β ξ ξ_query _ _ _ _
  · rw [optAttRisk_def]
    refine le_csInf ⟨_, 0, 0, 0, 0, rfl⟩ ?_
    rintro r ⟨Wk, Wq, Wv, v, rfl⟩
    exact (optPgdRisk_le P X x β ξ ξ_query _).trans
      (pgdRisk_attEffectiveWeight_le_attRisk h_data h_noise Wk Wq Wv v)

/-- If `(Wk, Wq, Wv, v)` achieves the optimal PGD/attention risk under `HasZeroOddDataMoments` and
`HasIndependentZeroOddNoise`, then its attention residual vanishes $P$-almost everywhere and its
effective PGD weight achieves `optPgdRisk`. -/
theorem attResidual_ae_eq_zero_of_attRisk_eq_opt {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    {Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {v : Fin (d + 1) → ℝ}
    (h_opt : attRisk P X x β ξ ξ_query Wk Wq Wv v = optPgdRisk P X x β ξ ξ_query) :
    pgdRisk P X x β ξ ξ_query (attEffectiveWeight Wk Wq Wv v) = optPgdRisk P X x β ξ ξ_query ∧
    (fun ω ↦ attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) =ᵐ[P]
      0 := by
  have hsplit := attRisk_eq_pgdRisk_add_sq h_data h_noise Wk Wq Wv v
  have hle : optPgdRisk P X x β ξ ξ_query ≤
      pgdRisk P X x β ξ ξ_query (attEffectiveWeight Wk Wq Wv v) := optPgdRisk_le ..
  have hnonneg : 0 ≤
      ∫ ω, (attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hpgd_eq : pgdRisk P X x β ξ ξ_query (attEffectiveWeight Wk Wq Wv v) =
      optPgdRisk P X x β ξ ξ_query := by linarith
  have hint_zero :
      ∫ ω, (attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P = 0 :=
    by linarith
  have hae_sq :
      (fun ω ↦ (attResidual Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2) =ᵐ[P]
        0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_attResidual_sq h_data.1 h_noise Wk Wq Wv v)).mp hint_zero
  refine ⟨hpgd_eq, hae_sq.mono fun ω hω ↦ ?_⟩
  exact sq_eq_zero_iff.mp hω

/-! ### 2. Lemma 4: Equivalence among H3 SSM, WPGD, and PGD -/

/-- Under `HasZeroOddDataMoments` and `HasIndependentZeroOddNoise`, the H3 SSM risk splits
orthogonally into the effective 1-step WPGD risk plus the squared residual norm. -/
theorem ssmRisk_eq_wpgdRisk_add_sq {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) :
    ssmRisk P X x β ξ ξ_query Wk Wq Wv v f =
      wpgdRisk P X x β ξ ξ_query (ssmEffectiveWeight Wk Wq Wv v) (ssmEffectiveOmega f) +
        ∫ ω, (ssmResidual Wk Wq Wv v f (X ω)
          (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P := by
  rw [ssmRisk_def]
  simp_rw [ssmPred_eq_wpgdPred_add_ssmResidual]
  exact integral_wpgdPred_add_ssmResidual_sq h_data h_noise Wk Wq Wv v f

/-- For any H3 SSM parameters `(Wk, Wq, Wv, v, f)`, the induced 1-step WPGD predictor achieves
at most the same population risk. -/
theorem wpgdRisk_ssmEffective_le_ssmRisk {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ)
    (f : Fin (n + 1) → ℝ) :
    wpgdRisk P X x β ξ ξ_query (ssmEffectiveWeight Wk Wq Wv v) (ssmEffectiveOmega f) ≤
      ssmRisk P X x β ξ ξ_query Wk Wq Wv v f := by
  rw [ssmRisk_eq_wpgdRisk_add_sq h_data h_noise]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Under `HasZeroOddDataMoments` and `HasIndependentZeroOddNoise`, the optimal population risks
of single-layer H3 SSM and 1-step WPGD coincide:
$\mathcal{L}_{\mathrm{ssm}}^\star = \mathcal{L}_{\mathrm{wpgd}}^\star$. -/
theorem optSsmRisk_eq_optWpgdRisk {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query) :
    optSsmRisk P X x β ξ ξ_query = optWpgdRisk P X x β ξ ξ_query := by
  apply le_antisymm
  · rw [optWpgdRisk_def]
    refine le_csInf ⟨_, 0, 0, rfl⟩ ?_
    rintro r ⟨W, ω_w, rfl⟩
    rw [← ssmRisk_ofWpgd P X x β ξ ξ_query W ω_w]
    exact optSsmRisk_le P X x β ξ ξ_query _ _ _ _ _
  · rw [optSsmRisk_def]
    refine le_csInf ⟨_, 0, 0, 0, 0, 0, rfl⟩ ?_
    rintro r ⟨Wk, Wq, Wv, v, f, rfl⟩
    exact (optWpgdRisk_le P X x β ξ ξ_query _ _).trans
      (wpgdRisk_ssmEffective_le_ssmRisk h_data h_noise Wk Wq Wv v f)

private lemma wpgdPred_eq_demoTerm_sum (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (x : Fin d → ℝ) :
    wpgdPred W ω_w X y x = ∑ i : Fin n, ω_w i * ((x ⬝ᵥ W.mulVec (X i)) * y i) := by
  rw [wpgdPred_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hquad : x ⬝ᵥ W.mulVec (X i) = ∑ k : Fin d, ∑ l : Fin d, x k * W k l * X i l := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hquad]; ring

/-- Under `HasExchangeableDemos`, `HasDataMoments`, and `HasIndependentZeroOddNoise`, for `0 < n`,
the WPGD risk at `(W, ω_w)` equals the PGD risk at the mean-scaled preconditioner `c • W`
(`c = (∑ i, ω_w i) / n`) plus the variance of the sample-weight fluctuation. -/
theorem wpgdRisk_eq_pgdRisk_meanWeight_add_sq {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_exch : HasExchangeableDemos P X x β ξ ξ_query)
    (hn : 0 < n) (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) :
    let c : ℝ := (∑ i : Fin n, ω_w i) / n
    wpgdRisk P X x β ξ ξ_query W ω_w =
      pgdRisk P X x β ξ ξ_query (c • W) +
        ∫ ω, (∑ i : Fin n, (ω_w i - c) *
          ((x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i)) ^ 2 ∂P := by
  dsimp only
  let c : ℝ := (∑ i : Fin n, ω_w i) / n
  let Z_i : Fin n → Ω → ℝ := fun i ω ↦
    (x ω ⬝ᵥ W.mulVec (X ω i)) * linearDemoLabels (X ω) (β ω) (ξ ω) i
  let y_q : Ω → ℝ := fun ω ↦ linearQueryLabel (x ω) (β ω) (ξ_query ω)
  let δ : Fin n → ℝ := fun i ↦ ω_w i - c
  let Δ : Ω → ℝ := fun ω ↦ ∑ i : Fin n, δ i * Z_i i ω
  let g₀ : Ω → ℝ := fun ω ↦ pgdPred (c • W) (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)
  have hsum_δ : ∑ i : Fin n, δ i = 0 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c]
    field_simp [hn_ne]
    ring
  have hpt_pred : ∀ ω, wpgdPred W ω_w (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω) =
      g₀ ω + Δ ω := fun ω ↦ by
    have hg0_sum : g₀ ω = ∑ i : Fin n, c * Z_i i ω := by
      dsimp only [g₀]; rw [← wpgdPred_const, wpgdPred_eq_demoTerm_sum]
    rw [wpgdPred_eq_demoTerm_sum, hg0_sum]
    simp only [Δ, δ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint := integrable_wpgd_exchangeable_terms h_int h_noise W ω_w c
  have hprod := integrable_wpgd_demoTerm_products h_int h_noise W
  have hint_cross1 : ∫ ω, y_q ω * Δ ω ∂P = 0 := by
    have heq : ∀ ω, y_q ω * Δ ω = ∑ i : Fin n, δ i * (y_q ω * Z_i i ω) := fun ω ↦ by
      dsimp only [Δ]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [heq]
    rw [integral_finsetSum _ fun i _ ↦ (hprod.1 i).const_mul (δ i)]
    let i₀ : Fin n := ⟨0, hn⟩
    have hconst : ∀ i : Fin n, ∫ ω, y_q ω * Z_i i ω ∂P = ∫ ω, y_q ω * Z_i i₀ ω ∂P :=
      fun i ↦ (h_exch W).2.2 i i₀
    calc ∑ i : Fin n, ∫ ω, δ i * (y_q ω * Z_i i ω) ∂P
      _ = ∑ i : Fin n, δ i * ∫ ω, y_q ω * Z_i i₀ ω ∂P :=
          Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hconst i]
      _ = (∑ i : Fin n, δ i) * ∫ ω, y_q ω * Z_i i₀ ω ∂P := (Finset.sum_mul ..).symm
      _ = 0 := by rw [hsum_δ, zero_mul]
  have hint_cross2 : ∫ ω, g₀ ω * Δ ω ∂P = 0 := by
    have hg0_sum : ∀ ω, g₀ ω = ∑ j : Fin n, c * Z_i j ω := fun ω ↦ by
      dsimp only [g₀]; rw [← wpgdPred_const, wpgdPred_eq_demoTerm_sum]
    have heq : ∀ ω, g₀ ω * Δ ω =
        ∑ i : Fin n, ∑ j : Fin n, (δ i * c) * (Z_i j ω * Z_i i ω) := fun ω ↦ by
      rw [hg0_sum ω]; dsimp only [Δ]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [heq]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hprod.2 j i).const_mul (δ i * c)]
    let i₀ : Fin n := ⟨0, hn⟩
    have hinner : ∀ i : Fin n,
        (∫ ω, ∑ j : Fin n, (δ i * c) * (Z_i j ω * Z_i i ω) ∂P) =
          δ i * (c * ∑ j : Fin n, ∫ ω, Z_i j ω * Z_i i₀ ω ∂P) := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ (hprod.2 j i).const_mul (δ i * c)]
      simp_rw [integral_const_mul, ← Finset.mul_sum]
      have hswap : (∑ j : Fin n, ∫ ω, Z_i j ω * Z_i i ω ∂P) =
          ∑ j : Fin n, ∫ ω, Z_i j ω * Z_i i₀ ω ∂P := by
        let σ := Equiv.swap i i₀
        refine Fintype.sum_equiv σ (fun j ↦ ∫ ω, Z_i j ω * Z_i i ω ∂P)
          (fun j ↦ ∫ ω, Z_i j ω * Z_i i₀ ω ∂P) fun j ↦ ?_
        by_cases hji : j = i
        · subst hji
          have hσj : σ j = i₀ := Equiv.swap_apply_left j i₀
          rw [hσj]
          simpa only [sq] using (h_exch W).1 j i₀
        · have hσji : σ j ≠ i₀ := fun h ↦
            hji (σ.injective (h.trans (Equiv.swap_apply_left i i₀).symm))
          exact (h_exch W).2.1 j i (σ j) i₀ hji hσji
      rw [hswap]; ring
    calc ∑ i : Fin n, ∫ ω, ∑ j : Fin n, (δ i * c) * (Z_i j ω * Z_i i ω) ∂P
      _ = ∑ i : Fin n, δ i * (c * ∑ j : Fin n, ∫ ω, Z_i j ω * Z_i i₀ ω ∂P) :=
          Finset.sum_congr rfl fun i _ ↦ hinner i
      _ = (∑ i : Fin n, δ i) * (c * ∑ j : Fin n, ∫ ω, Z_i j ω * Z_i i₀ ω ∂P) :=
          (Finset.sum_mul ..).symm
      _ = 0 := by rw [hsum_δ, zero_mul]
  have hint_cross : ∫ ω, 2 * ((y_q ω - g₀ ω) * Δ ω) ∂P = 0 := by
    have heq : ∀ ω, 2 * ((y_q ω - g₀ ω) * Δ ω) = 2 * (y_q ω * Δ ω - g₀ ω * Δ ω) :=
      fun ω ↦ by ring
    have hint1 : Integrable (fun ω ↦ y_q ω * Δ ω) P := by
      have heq1 : (fun ω ↦ y_q ω * Δ ω) = fun ω ↦ ∑ i : Fin n, δ i * (y_q ω * Z_i i ω) :=
        funext fun ω ↦ by
          dsimp only [Δ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq1]; exact integrable_finsetSum _ fun i _ ↦ (hprod.1 i).const_mul (δ i)
    have hint2 : Integrable (fun ω ↦ g₀ ω * Δ ω) P := by
      have hg0_sum : ∀ ω, g₀ ω = ∑ j : Fin n, c * Z_i j ω := fun ω ↦ by
        dsimp only [g₀]; rw [← wpgdPred_const, wpgdPred_eq_demoTerm_sum]
      have heq2 : (fun ω ↦ g₀ ω * Δ ω) =
          fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (δ i * c) * (Z_i j ω * Z_i i ω) := funext fun ω ↦ by
        rw [hg0_sum ω]; dsimp only [Δ]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq2]; exact integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hprod.2 j i).const_mul (δ i * c)
    simp_rw [heq]
    rw [integral_const_mul, integral_sub hint1 hint2, hint_cross1, hint_cross2, sub_zero, mul_zero]
  have hsplit : ∀ ω, (y_q ω - (g₀ ω + Δ ω)) ^ 2 =
      ((y_q ω - g₀ ω) ^ 2 - 2 * ((y_q ω - g₀ ω) * Δ ω)) + (Δ ω) ^ 2 := fun ω ↦ by ring
  rw [wpgdRisk_def]
  simp_rw [hpt_pred]
  change (∫ ω, (y_q ω - (g₀ ω + Δ ω)) ^ 2 ∂P) = pgdRisk P X x β ξ ξ_query (c • W) + _
  have hsub : Integrable (fun ω ↦ (y_q ω - g₀ ω) ^ 2 - 2 * ((y_q ω - g₀ ω) * Δ ω)) P :=
    hint.1.sub hint.2.2.1
  simp_rw [hsplit]
  rw [integral_add hsub hint.2.1, integral_sub hint.1 hint.2.2.1,
    hint_cross, sub_zero, pgdRisk_def]

/-- For every `(W, ω_w)`, under `HasExchangeableDemos`, `HasDataMoments`, and
`HasIndependentZeroOddNoise`, there exists a scalar multiple `c • W` achieving at most the same
PGD risk as WPGD at `(W, ω_w)`. -/
theorem exists_pgdRisk_smul_le_wpgdRisk {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_exch : HasExchangeableDemos P X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ) (ω_w : Fin n → ℝ) :
    ∃ c : ℝ, pgdRisk P X x β ξ ξ_query (c • W) ≤ wpgdRisk P X x β ξ ξ_query W ω_w := by
  by_cases hn : 0 < n
  · refine ⟨(∑ i : Fin n, ω_w i) / n, ?_⟩
    rw [wpgdRisk_eq_pgdRisk_meanWeight_add_sq h_int h_noise h_exch hn W ω_w]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    refine ⟨1, le_of_eq ?_⟩
    rw [pgdRisk_def, wpgdRisk_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [pgdPred_def, wpgdPred_def]

/-- Under `HasDataMoments`, `HasIndependentZeroOddNoise`, and `HasExchangeableDemos`, optimal
1-step WPGD reduces to optimal 1-step PGD:
$\mathcal{L}_{\mathrm{wpgd}}^\star = \mathcal{L}_{\mathrm{gd}}^\star$. -/
theorem optWpgdRisk_eq_optPgdRisk {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_int : HasDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_exch : HasExchangeableDemos P X x β ξ ξ_query) :
    optWpgdRisk P X x β ξ ξ_query = optPgdRisk P X x β ξ ξ_query := by
  apply le_antisymm
  · rw [optPgdRisk_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro r ⟨W, rfl⟩
    rw [← wpgdRisk_ones P X x β ξ ξ_query W]
    exact optWpgdRisk_le P X x β ξ ξ_query W (fun _ ↦ 1)
  · rw [optWpgdRisk_def]
    refine le_csInf ⟨_, 0, 0, rfl⟩ ?_
    rintro r ⟨W, ω_w, rfl⟩
    obtain ⟨c, hc⟩ := exists_pgdRisk_smul_le_wpgdRisk h_int h_noise h_exch W ω_w
    exact (optPgdRisk_le P X x β ξ ξ_query (c • W)).trans hc

/-- Under `HasZeroOddDataMoments`, `HasIndependentZeroOddNoise`, and `HasExchangeableDemos`, the
optimal H3 SSM risk equals the optimal 1-step PGD risk:
$\mathcal{L}_{\mathrm{ssm}}^\star = \mathcal{L}_{\mathrm{gd}}^\star$. -/
theorem optSsmRisk_eq_optPgdRisk {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_exch : HasExchangeableDemos P X x β ξ ξ_query) :
    optSsmRisk P X x β ξ ξ_query = optPgdRisk P X x β ξ ξ_query := by
  rw [optSsmRisk_eq_optWpgdRisk h_data h_noise,
    optWpgdRisk_eq_optPgdRisk h_data.1 h_noise h_exch]

/-! ### 3. Proposition 1: Architectural optimization equivalence -/

/-- Under `HasZeroOddDataMoments` and `HasIndependentZeroOddNoise`,
$\mathcal{L}_{\mathrm{gd}}^\star = \mathcal{L}_{\mathrm{att}}^\star$ and
$\mathcal{L}_{\mathrm{wpgd}}^\star = \mathcal{L}_{\mathrm{ssm}}^\star$. Moreover, under
demonstration exchangeability (`HasExchangeableDemos`), $\mathcal{L}_{\mathrm{gd}}^\star =
\mathcal{L}_{\mathrm{ssm}}^\star$ and H3 SSM with the all-ones filter achieves the optimal risk
whenever 1-step PGD attains `optPgdRisk`. -/
theorem optRisk_equivalence {P : Measure Ω} {X : Ω → Matrix (Fin n) (Fin d) ℝ}
    {x β : Ω → Fin d → ℝ} {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query) :
    optPgdRisk P X x β ξ ξ_query = optAttRisk P X x β ξ ξ_query ∧
    optWpgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    (HasExchangeableDemos P X x β ξ ξ_query →
      optPgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
      ∀ W : Matrix (Fin d) (Fin d) ℝ,
        pgdRisk P X x β ξ ξ_query W = optPgdRisk P X x β ξ ξ_query →
        ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
          (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
          optSsmRisk P X x β ξ ξ_query) := by
  refine ⟨(optAttRisk_eq_optPgdRisk h_data h_noise).symm,
    (optSsmRisk_eq_optWpgdRisk h_data h_noise).symm, fun h_exch ↦ ?_⟩
  have heq := (optSsmRisk_eq_optPgdRisk h_data h_noise h_exch).symm
  refine ⟨heq, fun W hW ↦ ?_⟩
  rw [ssmRisk_ofPgd_allOnesFilter, hW, heq]

/-- Under `HasZeroOddDataMoments`, `HasIndependentZeroOddNoise`, and `HasExchangeableDemos`,
any global minimizer `W` of `pgdRisk` yields an H3 SSM parameterization with all-ones filter
attaining `optSsmRisk` (`sec/setup.tex:179`). -/
theorem ssmRisk_allOnesFilter_eq_optSsmRisk {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_exch : HasExchangeableDemos P X x β ξ ξ_query)
    (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : pgdRisk P X x β ξ ξ_query W = optPgdRisk P X x β ξ ξ_query) :
    ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
      (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
      optSsmRisk P X x β ξ ξ_query :=
  ((optRisk_equivalence h_data h_noise).2.2 h_exch).2 W hW

/-- Under `HasZeroOddDataMoments`, `HasIndependentZeroOddNoise`, and `HasExchangeableDemos`,
restricting the H3 SSM filter `f` to `fun _ ↦ 1` leaves the optimal risk equal to `optSsmRisk`
even without assuming attainment (`sec/setup.tex:179`). -/
theorem optSsmRisk_allOnesFilter_eq_optSsmRisk {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_exch : HasExchangeableDemos P X x β ξ ξ_query) :
    sInf {r : ℝ | ∃ Wk Wq Wv v,
        ssmRisk P X x β ξ ξ_query Wk Wq Wv v (fun _ ↦ 1) = r} =
      optSsmRisk P X x β ξ ξ_query := by
  apply le_antisymm
  · rw [optSsmRisk_eq_optPgdRisk h_data h_noise h_exch, optPgdRisk_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro r ⟨W, rfl⟩
    rw [← ssmRisk_ofPgd_allOnesFilter P X x β ξ ξ_query W]
    exact csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ ssmRisk_nonneg ..⟩
      ⟨ssmWkOfWpgd W, ssmWqOfWpgd (d := d), ssmWvOfWpgd (d := d),
        ssmHeadOfWpgd (d := d), rfl⟩
  · refine le_csInf ⟨_, 0, 0, 0, 0, rfl⟩ ?_
    rintro r ⟨Wk, Wq, Wv, v, rfl⟩
    exact optSsmRisk_le P X x β ξ ξ_query Wk Wq Wv v (fun _ ↦ 1)

/-- Proposition 1 (`\label{lemma:eqv}`, `sec/setup.tex:179`) stated directly under the conditional
i.i.d. demonstration hypothesis given `(x, β)` and conditional factorization of `ξ_query`. -/
theorem optRisk_equivalence_of_condIndep {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : AEMeasurable X P) (hξ : AEMeasurable ξ P) (hξq : AEMeasurable ξ_query P)
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_ci : IsCondIndepFunFamily
      (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i) P)
    (h_id : ∀ i j : Fin n,
      CondIdentDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i)
        (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) j)
        (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance) P)
    (h_query : ∀ (u : Set ℝ) (B : Fin n → Set ((Fin d → ℝ) × ℝ)),
      MeasurableSet u → (∀ i : Fin n, MeasurableSet (B i)) →
      P⟦ξ_query ⁻¹' u ∩
          ⋂ i : Fin n, (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i) ⁻¹' B i |
          MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance⟧ =ᵐ[P]
        fun ω ↦
          (P⟦ξ_query ⁻¹' u |
              MeasurableSpace.comap (fun ω' ↦ (x ω', β ω')) inferInstance⟧) ω *
            (P⟦⋂ i : Fin n, (fun ω' ↦ demoPair (X ω') (β ω') (ξ ω') i) ⁻¹' B i |
                MeasurableSpace.comap (fun ω' ↦ (x ω', β ω')) inferInstance⟧) ω) :
    optPgdRisk P X x β ξ ξ_query = optAttRisk P X x β ξ ξ_query ∧
    optWpgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    optPgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    sInf {r : ℝ | ∃ Wk Wq Wv v,
        ssmRisk P X x β ξ ξ_query Wk Wq Wv v (fun _ ↦ 1) = r} =
      optSsmRisk P X x β ξ ξ_query ∧
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x β ξ ξ_query W = optPgdRisk P X x β ξ ξ_query →
      ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
        (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
        optSsmRisk P X x β ξ ξ_query) := by
  have h_exch := hasExchangeableDemos_of_condIndep hx hβ hX hξ hξq h_ci h_id h_query
  have heq := optRisk_equivalence h_data h_noise
  exact ⟨heq.1, heq.2.1, (heq.2.2 h_exch).1,
    optSsmRisk_allOnesFilter_eq_optSsmRisk h_data h_noise h_exch, (heq.2.2 h_exch).2⟩

/-- Proposition 1 (`\label{lemma:eqv}`, `sec/setup.tex:179`) under conditional i.i.d.
demonstrations given `(x, β)` and query noise `ξ_query` independent of `(X, x, β, ξ)`. -/
theorem optRisk_equivalence_of_condIndep_indepQuery {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : AEMeasurable X P) (hξ : AEMeasurable ξ P) (hξq : AEMeasurable ξ_query P)
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_ci : IsCondIndepFunFamily
      (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i) P)
    (h_id : ∀ i j : Fin n,
      CondIdentDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i)
        (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) j)
        (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance) P)
    (h_indep_q : IndepFun ξ_query (fun ω ↦ (X ω, x ω, β ω, ξ ω)) P) :
    optPgdRisk P X x β ξ ξ_query = optAttRisk P X x β ξ ξ_query ∧
    optWpgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    optPgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    sInf {r : ℝ | ∃ Wk Wq Wv v,
        ssmRisk P X x β ξ ξ_query Wk Wq Wv v (fun _ ↦ 1) = r} =
      optSsmRisk P X x β ξ ξ_query ∧
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x β ξ ξ_query W = optPgdRisk P X x β ξ ξ_query →
      ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
        (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
        optSsmRisk P X x β ξ ξ_query) := by
  have h_exch := hasExchangeableDemos_of_condIndep_indepQuery hx hβ hX hξ hξq h_ci h_id h_indep_q
  have heq := optRisk_equivalence h_data h_noise
  exact ⟨heq.1, heq.2.1, (heq.2.2 h_exch).1,
    optSsmRisk_allOnesFilter_eq_optSsmRisk h_data h_noise h_exch, (heq.2.2 h_exch).2⟩

/-- Standard-Borel Mathlib `iCondIndepFun` / `condDistrib` / `CondIndepFun` formulation of
Proposition 1 (`\label{lemma:eqv}`, `sec/setup.tex:179`). -/
theorem optRisk_equivalence_of_condIndepFun [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : Measurable X) (hξ : Measurable ξ) (hξq : Measurable ξ_query)
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_ci : iCondIndepFun (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (hx.prodMk hβ).comap_le (fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i) P)
    (h_cd : ∀ i j : Fin n,
      condDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i) (fun ω ↦ (x ω, β ω)) P =ᵐ[
        P.map (fun ω ↦ (x ω, β ω))]
        condDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) j) (fun ω ↦ (x ω, β ω)) P)
    (h_query : CondIndepFun (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (hx.prodMk hβ).comap_le ξ_query (fun ω i ↦ demoPair (X ω) (β ω) (ξ ω) i) P) :
    optPgdRisk P X x β ξ ξ_query = optAttRisk P X x β ξ ξ_query ∧
    optWpgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    optPgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    sInf {r : ℝ | ∃ Wk Wq Wv v,
        ssmRisk P X x β ξ ξ_query Wk Wq Wv v (fun _ ↦ 1) = r} =
      optSsmRisk P X x β ξ ξ_query ∧
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x β ξ ξ_query W = optPgdRisk P X x β ξ ξ_query →
      ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
        (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
        optSsmRisk P X x β ξ ξ_query) := by
  have h_exch := hasExchangeableDemos_of_condIndepFun hx hβ hX hξ hξq h_ci h_cd h_query
  have heq := optRisk_equivalence h_data h_noise
  exact ⟨heq.1, heq.2.1, (heq.2.2 h_exch).1,
    optSsmRisk_allOnesFilter_eq_optSsmRisk h_data h_noise h_exch, (heq.2.2 h_exch).2⟩

/-- Standard-Borel Mathlib `iCondIndepFun` / `condDistrib` formulation of Proposition 1
(`sec/setup.tex:179`) with query noise `ξ_query` independent of `(X, x, β, ξ)`. -/
theorem optRisk_equivalence_of_condIndepFun_indepQuery [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (hx : Measurable x) (hβ : Measurable β)
    (hX : Measurable X) (hξ : Measurable ξ) (hξq : Measurable ξ_query)
    (h_data : HasZeroOddDataMoments P X x β)
    (h_noise : HasIndependentZeroOddNoise P X x β ξ ξ_query)
    (h_ci : iCondIndepFun (MeasurableSpace.comap (fun ω ↦ (x ω, β ω)) inferInstance)
      (hx.prodMk hβ).comap_le (fun i ω ↦ demoPair (X ω) (β ω) (ξ ω) i) P)
    (h_cd : ∀ i j : Fin n,
      condDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) i) (fun ω ↦ (x ω, β ω)) P =ᵐ[
        P.map (fun ω ↦ (x ω, β ω))]
        condDistrib (fun ω ↦ demoPair (X ω) (β ω) (ξ ω) j) (fun ω ↦ (x ω, β ω)) P)
    (h_indep_q : IndepFun ξ_query (fun ω ↦ (X ω, x ω, β ω, ξ ω)) P) :
    optPgdRisk P X x β ξ ξ_query = optAttRisk P X x β ξ ξ_query ∧
    optWpgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    optPgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    sInf {r : ℝ | ∃ Wk Wq Wv v,
        ssmRisk P X x β ξ ξ_query Wk Wq Wv v (fun _ ↦ 1) = r} =
      optSsmRisk P X x β ξ ξ_query ∧
    (∀ W : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x β ξ ξ_query W = optPgdRisk P X x β ξ ξ_query →
      ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
        (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
        optSsmRisk P X x β ξ ξ_query) := by
  have h_exch :=
    hasExchangeableDemos_of_condIndepFun_indepQuery hx hβ hX hξ hξq h_ci h_cd h_indep_q
  have heq := optRisk_equivalence h_data h_noise
  exact ⟨heq.1, heq.2.1, (heq.2.2 h_exch).1,
    optSsmRisk_allOnesFilter_eq_optSsmRisk h_data h_noise h_exch, (heq.2.2 h_exch).2⟩

end Papers.arxiv_2407_10005
