module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchang Hao, Yanshuai Cao, Lili Mou,
   "Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural
   Networks", arXiv:2402.03295 (v1), https://arxiv.org/abs/2402.03295. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03295.GingerUpdate

/-!
# Section 2.3 Errata Witnesses and Repaired Theorem Links

Formalizes compiling Lean 4 counterexamples on genuine Ginger carriers (`τ < d`, `0 < γ`,
`0 < α < 1`, `Uᵀ * U = 1`, `0 ≤ σ`) and repaired theorem links for the two formula discrepancies in
Section 2.3 (`sections/2-approach.tex`) of arXiv:2402.03295v1 under standard Lean axioms.

## Main declarations

* **Discrepancy 1 (prose $\beta_t$ formula, line 122 & Eq. (`eq:complement-eig-bounds`) line 140)**:
  `gingerBetaLiteral`, `gingerIdealComplementLiteral`, `gingerIdealInvLiteral`,
  `errata_beta_literal_ne_inv_ema`, `errata_beta_literal_violates_eig_bound`, and
  `errata_beta_repaired`.
* **Discrepancy 2 (Algorithm 1 `upd`, lines 205–221)**: `gingerUpdAlg1Literal`,
  `errata_alg1_literal_ne_ema_at_zero`, `errata_alg1_literal_ne_ema_of_nonzero_sigma`, and
  `errata_alg1_repaired`.

## Source correspondence (`sections/2-approach.tex`)

* Line 122 defines $\beta_t := \alpha^{-1} / (\alpha + (1 - \alpha) h_t^\top d_t)$, omitting `- 1`
  from the numerator relative to the exact Sherman–Morrison factor $(\alpha^{-1} - 1) /
  (\alpha + (1 - \alpha) h_t^\top d_t)$ (which breaks Eq. (`eq:trueinv`) and Eq.
  (`eq:complement-eig-bounds`), $S_t \prec \gamma^{-1} I$), and writes $h_t := G_{t,\gamma/a}^{-1}
  d_t$ with index $t$ instead of $t - 1$.
* Algorithm 1 `upd` (lines 208, 212, 216, 218) calls `drt(U, α σ, d)` rather than `drt` at
  `γ / α` and `σ`, passes unscaled `K_{γ/α}` instead of `α⁻¹ K_{γ/α}` to `r1u`, and converts
  back via $\gamma^2 K (1 - \gamma K)^\dagger$ (whose scalar entry `x / 0 = 0` hits singularity
  when `K = γ⁻¹`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_03295

open Matrix
open scoped MatrixOrder

private lemma fin2_e0_col_orthonormal :
    (Matrix.of ![![(1 : ℝ)], ![0]])ᵀ * Matrix.of ![![(1 : ℝ)], ![0]] = 1 := by
  ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma eigenvalues₀_zero_of_eq_diag_c_zero {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hSeq : S = Matrix.of ![![c, 0], ![0, 0]])
    (hi : 0 < Fintype.card (Fin 2)) : hS.eigenvalues₀ ⟨0, hi⟩ = c := by
  subst hSeq
  refine le_antisymm ?_ ?_
  · have hle : Matrix.of ![![c, 0], ![0, 0]] ≤ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.le_iff]
      have hdiff : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.of ![![c, 0], ![0, 0]] =
          diagonal ![0, c] := by ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hdiff]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [hc]
    exact eigenvalues₀_le_of_le_smul_one hS hle ⟨0, hi⟩
  · let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hv₀ : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v₀, Fin.sum_univ_two]
    have hSv₀ : (Matrix.of ![![c, 0], ![0, 0]]).toEuclideanLin v₀ = c • v₀ := by
      ext i; fin_cases i <;> simp [v₀, toEuclideanLin, toLpLin_apply]
    have hray := hS.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v₀
    rw [hSv₀, inner_smul_right, real_inner_self_eq_norm_sq, hv₀, mul_one, mul_one] at hray
    exact hray

private lemma gingerRank1Update_spec_proj {d τ : ℕ} (hτ : τ < d) {U : Matrix (Fin d) (Fin τ) ℝ}
    (hU : Uᵀ * U = 1) {k : Fin τ → ℝ} (hk : ∀ i, 0 ≤ k i) (v : Fin d → ℝ) :
    let res := gingerRank1Update U k v
    let S := U * diagonal k * Uᵀ + vecMulVec v v
    have hS : S.PosSemidef := gingerUndamped_add_vecMulVec_posSemidef U hk v
    res.1ᵀ * res.1 = 1 ∧ (∀ i, 0 ≤ res.2 i) ∧ Antitone res.2 ∧
      (∀ (i : Fin τ) (hi : i.1 < Fintype.card (Fin d)),
        res.2 i = hS.isHermitian.eigenvalues₀ ⟨i.1, hi⟩) ∧
      S * res.1 = res.1 * diagonal res.2 :=
  gingerRank1Update_spec hτ hU hk v

private lemma fin2_corr_and_ema_of_complement_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {U₀ : Matrix (Fin 2) (Fin 1) ℝ} (hU₀ : U₀ᵀ * U₀ = 1) {σ₀ : Fin 1 → ℝ}
    (hσ₀ : ∀ i, 0 ≤ σ₀ i) (g : Fin 2 → ℝ)
    (hS : gingerIdealComplement 1 α U₀ σ₀ g = Matrix.of ![![(1 / 3 : ℝ), 0], ![0, 0]]) :
    (gingerUpd 1 α U₀ σ₀ g).2 0 = 1 / 2 ∧
      ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U₀ σ₀ +
        (1 - α) • vecMulVec g g)⁻¹ 0 0 = 2 / 3 := by
  have hstep : IsGingerUpdateStep 1 α U₀ σ₀ g (gingerUpd 1 α U₀ σ₀ g).1
      (gingerUpd 1 α U₀ σ₀ g).2 :=
    gingerUpd_satisfies_isGingerUpdateStep (d := 2) (τ := 1) (by omega)
      (by norm_num) hα₀ hα₁ hU₀ hσ₀ g
  rcases hstep with ⟨_, _, hσ'0, _, hK_corr, _⟩
  have hK0 : gingerDiagK 1 (gingerUpd 1 α U₀ σ₀ g).2 0 = 1 / 3 := by
    rw [hK_corr 0 (by rw [Fintype.card_fin]; omega)]
    exact eigenvalues₀_zero_of_eq_diag_c_zero _ (by norm_num) hS _
  refine ⟨?_, ?_⟩
  · rw [← gingerSigmaOfK_gingerDiagK (by norm_num : (0 : ℝ) < 1) hσ'0 0, gingerSigmaOfK_def, hK0]
    norm_num
  · rw [gingerIdealInv_eq_inv_ema (by norm_num : (0 : ℝ) < 1) hα₀ hα₁ hU₀ hσ₀ g,
      gingerIdealInv_def, hS]
    norm_num

/-! ### 1. Discrepancy 1: Prose $\beta_t$ Formula (`sections/2-approach.tex`, lines 122, 140) -/

section BetaDiscrepancy

/-- Literal Sherman–Morrison scalar coefficient `α⁻¹ / (α + (1 - α) * (h ⬝ᵥ g))` without the
`- 1` term in the numerator. -/
def gingerBetaLiteral {d : ℕ} (α : ℝ) (h g : Fin d → ℝ) : ℝ :=
  α⁻¹ / (α + (1 - α) * (h ⬝ᵥ g))

/-- Definitional unfolding of `gingerBetaLiteral`. -/
theorem gingerBetaLiteral_def {d : ℕ} (α : ℝ) (h g : Fin d → ℝ) :
    gingerBetaLiteral α h g = α⁻¹ / (α + (1 - α) * (h ⬝ᵥ g)) := rfl

/-- Literal EMA complement matrix using `gingerBetaLiteral` and the `t - 1` query direction
`h = gingerDrT (γ / α) U σ g`. -/
def gingerIdealComplementLiteral {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let h := gingerDrT (γ / α) U σ g
  U * diagonal (fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ i) * Uᵀ +
    gingerBetaLiteral α h g • vecMulVec h h

/-- Definitional unfolding of `gingerIdealComplementLiteral`. -/
theorem gingerIdealComplementLiteral_def {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) :
    gingerIdealComplementLiteral γ α U σ g =
      let h := gingerDrT (γ / α) U σ g
      U * diagonal (fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ i) * Uᵀ +
        gingerBetaLiteral α h g • vecMulVec h h := rfl

/-- Literal inverse EMA curvature matrix `γ⁻¹ • 1 - gingerIdealComplementLiteral`. -/
def gingerIdealInvLiteral {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - gingerIdealComplementLiteral γ α U σ g

/-- Definitional unfolding of `gingerIdealInvLiteral`. -/
theorem gingerIdealInvLiteral_def {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) :
    gingerIdealInvLiteral γ α U σ g =
      γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - gingerIdealComplementLiteral γ α U σ g := rfl

/-- **Counterexample 1a**: at `d = 2, τ = 1`, `γ = 1`, `α = 1 / 2`, `U = [[1], [0]]`, `σ = 0`,
and `g = ![1, 0]`, all standing assumptions hold (`τ < d`, `0 < γ`, `0 < α < 1`, `Uᵀ * U = 1`,
`0 ≤ σ`), yet `gingerIdealInvLiteral` equals `diagonal ![1 / 3, 1]` whereas the exact EMA inverse
equals `diagonal ![2 / 3, 1]`. -/
theorem errata_beta_literal_ne_inv_ema :
    let γ : ℝ := 1
    let α : ℝ := 1 / 2
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let σ : Fin 1 → ℝ := 0
    let g : Fin 2 → ℝ := ![1, 0]
    (1 : ℕ) < 2 ∧ 0 < γ ∧ 0 < α ∧ α < 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      gingerIdealInvLiteral γ α U σ g = diagonal ![1 / 3, 1] ∧
      (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U σ +
        (1 - α) • vecMulVec g g)⁻¹ = diagonal ![2 / 3, 1] ∧
      gingerIdealInvLiteral γ α U σ g 0 0 = 1 / 3 ∧
      (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U σ +
        (1 - α) • vecMulVec g g)⁻¹ 0 0 = 2 / 3 ∧
      gingerIdealInvLiteral γ α U σ g ≠
        (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U σ +
          (1 - α) • vecMulVec g g)⁻¹ := by
  dsimp only
  let γ : ℝ := 1; let α : ℝ := 1 / 2; let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let σ : Fin 1 → ℝ := 0; let g : Fin 2 → ℝ := ![1, 0]
  have hU : Uᵀ * U = 1 := fin2_e0_col_orthonormal
  have hσ : ∀ i, 0 ≤ σ i := fun _ ↦ le_rfl
  have hlit : gingerIdealInvLiteral γ α U σ g = diagonal ![1 / 3, 1] := by
    rw [gingerIdealInvLiteral_def, gingerIdealComplementLiteral_def]; dsimp only
    rw [gingerDrT_zero_sigma, gingerDiagK_zero, gingerBetaLiteral_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, α, g, dotProduct, Fin.sum_univ_two]; norm_num
  have hema : (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U σ +
      (1 - α) • vecMulVec g g)⁻¹ = diagonal ![2 / 3, 1] := by
    rw [gingerIdealInv_eq_inv_ema (by norm_num : 0 < γ) (by norm_num : 0 < α)
      (by norm_num : α < 1) hU hσ g, gingerIdealInv_def, gingerIdealComplement_def]; dsimp only
    rw [gingerDrT_zero_sigma, gingerDiagK_zero, gingerBeta_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, α, g, dotProduct, Fin.sum_univ_two]; norm_num
  have hlit00 : gingerIdealInvLiteral γ α U σ g 0 0 = 1 / 3 := by rw [hlit]; simp
  have hema00 : (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U σ +
      (1 - α) • vecMulVec g g)⁻¹ 0 0 = 2 / 3 := by rw [hema]; simp
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, hU, hσ, hlit, hema, hlit00, hema00, ?_⟩
  intro h; have h00 := congrFun (congrFun h 0) 0; rw [hlit00, hema00] at h00; norm_num at h00

/-- **Counterexample 1b**: at `d = 2, τ = 1`, `γ = 1`, `α = 3 / 4`, `U = [[1], [0]]`, `σ = 0`,
and `g = ![2, 0]`, all standing assumptions hold, yet `(gingerIdealComplementLiteral γ α U σ g) 0 0`
equals `2 > 1 = γ⁻¹`, so `γ⁻¹ • 1 - gingerIdealComplementLiteral γ α U σ g` is not positive
definite. -/
theorem errata_beta_literal_violates_eig_bound :
    let γ : ℝ := 1
    let α : ℝ := 3 / 4
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let σ : Fin 1 → ℝ := 0
    let g : Fin 2 → ℝ := ![2, 0]
    (1 : ℕ) < 2 ∧ 0 < γ ∧ 0 < α ∧ α < 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      gingerIdealComplementLiteral γ α U σ g 0 0 = 2 ∧
      ¬ (γ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        gingerIdealComplementLiteral γ α U σ g).PosDef := by
  dsimp only
  let γ : ℝ := 1; let α : ℝ := 3 / 4; let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let σ : Fin 1 → ℝ := 0; let g : Fin 2 → ℝ := ![2, 0]
  have hU : Uᵀ * U = 1 := fin2_e0_col_orthonormal
  have hσ : ∀ i, 0 ≤ σ i := fun _ ↦ le_rfl
  have h00 : gingerIdealComplementLiteral γ α U σ g 0 0 = 2 := by
    rw [gingerIdealComplementLiteral_def]; dsimp only
    rw [gingerDrT_zero_sigma, gingerDiagK_zero, gingerBetaLiteral_def]
    simp [γ, α, g, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, hU, hσ, h00, ?_⟩
  intro hpd; let x : Fin 2 → ℝ := ![1, 0]
  have hx : x ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [x] at h0
  have hpos := hpd.re_dotProduct_pos hx
  have hquad : RCLike.re (star x ⬝ᵥ
      (γ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - gingerIdealComplementLiteral γ α U σ g) *ᵥ x) =
      -1 := by
    simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hxx : x ⬝ᵥ x = 1 := by simp [x, dotProduct, Fin.sum_univ_two]
    have hxSx : x ⬝ᵥ gingerIdealComplementLiteral γ α U σ g *ᵥ x = 2 := by
      simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00]
    rw [hxx, hxSx]; norm_num [γ]
  linarith

/-- **Repaired Sherman–Morrison EMA identity and complement bound**: using the corrected
`gingerBeta` and `t - 1` query direction `gingerDrT (γ / α) U σ g`, `gingerIdealInv` equals the
exact EMA inverse and `gingerIdealComplement` satisfies `0 ⪯ S_t ≺ γ⁻¹ I`. -/
theorem errata_beta_repaired {d τ : ℕ} {γ α : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α < 1)
    {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1) {σ : Fin τ → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (g : Fin d → ℝ) :
    (γ • (1 : Matrix (Fin d) (Fin d) ℝ) + α • gingerUndamped U σ +
        (1 - α) • vecMulVec g g)⁻¹ = gingerIdealInv γ α U σ g ∧
      (gingerIdealComplement γ α U σ g).PosSemidef ∧
      (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) -
        gingerIdealComplement γ α U σ g).PosDef :=
  ⟨gingerIdealInv_eq_inv_ema hγ hα₀ hα₁ hU hσ g,
    gingerIdealComplement_posSemidef hγ hα₀ hα₁ hU hσ g,
    inv_smul_one_sub_gingerIdealComplement_posDef hγ hα₀ hα₁ hU hσ g⟩

end BetaDiscrepancy

/-! ### 2. Discrepancy 2: Literal Algorithm 1 `upd` (`sections/2-approach.tex`, lines 205–221) -/

section Alg1UpdDiscrepancy

/-- Literal translation of the pseudocode `upd` rule: queries `h = gingerDrT γ U (α • σ) g`,
passes unscaled `gingerDiagK (γ / α) σ` to `gingerRank1Update`, and maps `K'` via
`gingerSigmaOfK γ` (whose `x / 0 = 0` matches the scalar Moore–Penrose pseudoinverse when
`1 - γ * K' i = 0`). -/
def gingerUpdAlg1Literal {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) : Matrix (Fin d) (Fin τ) ℝ × (Fin τ → ℝ) :=
  let h := gingerDrT γ U (α • σ) g
  let K_ga := gingerDiagK (γ / α) σ
  let β := gingerBeta α h g
  let (U', K') := gingerRank1Update U K_ga (Real.sqrt β • h)
  (U', gingerSigmaOfK γ K')

/-- Definitional unfolding of `gingerUpdAlg1Literal`. -/
theorem gingerUpdAlg1Literal_def {d τ : ℕ} (γ α : ℝ) (U : Matrix (Fin d) (Fin τ) ℝ)
    (σ : Fin τ → ℝ) (g : Fin d → ℝ) :
    gingerUpdAlg1Literal γ α U σ g =
      let h := gingerDrT γ U (α • σ) g
      let K_ga := gingerDiagK (γ / α) σ
      let β := gingerBeta α h g
      let (U', K') := gingerRank1Update U K_ga (Real.sqrt β • h)
      (U', gingerSigmaOfK γ K') := rfl

/-- **Counterexample 2a**: at `d = 2, τ = 1`, `γ = 1`, `α = 1 / 2`, `U₀ = [[1], [0]]`, `σ₀ = 0`,
and `g = ![1, 0]`, `gingerUpdAlg1Literal` hits `K' 0 = 1 = γ⁻¹`, so the pseudoinverse collapses
`σ_lit 0 = 0` (versus `1 / 2` for `gingerUpd`), yielding `(gingerMatrix γ U_lit σ_lit)⁻¹ 0 0 = 1 ≠
2 / 3`. -/
theorem errata_alg1_literal_ne_ema_at_zero :
    let γ : ℝ := 1
    let α : ℝ := 1 / 2
    let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let σ₀ : Fin 1 → ℝ := 0
    let g : Fin 2 → ℝ := ![1, 0]
    let lit := gingerUpdAlg1Literal γ α U₀ σ₀ g
    let corr := gingerUpd γ α U₀ σ₀ g
    (1 : ℕ) < 2 ∧ 0 < γ ∧ 0 < α ∧ α < 1 ∧ U₀ᵀ * U₀ = 1 ∧ (∀ i, 0 ≤ σ₀ i) ∧
      lit.2 0 = 0 ∧ corr.2 0 = 1 / 2 ∧
      (gingerMatrix γ lit.1 lit.2)⁻¹ 0 0 = 1 ∧
      (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U₀ σ₀ +
        (1 - α) • vecMulVec g g)⁻¹ 0 0 = 2 / 3 ∧
      (gingerMatrix γ lit.1 lit.2)⁻¹ ≠
        (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U₀ σ₀ +
          (1 - α) • vecMulVec g g)⁻¹ := by
  dsimp only
  let γ : ℝ := 1; let α : ℝ := 1 / 2; let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let σ₀ : Fin 1 → ℝ := 0; let g : Fin 2 → ℝ := ![1, 0]
  have hU₀ : U₀ᵀ * U₀ = 1 := fin2_e0_col_orthonormal
  have hσ₀ : ∀ i, 0 ≤ σ₀ i := fun _ ↦ le_rfl
  have hh_lit : gingerDrT γ U₀ (α • σ₀) g = ![1, 0] := by
    rw [smul_zero α, gingerDrT_zero_sigma]; ext i; fin_cases i <;> simp [γ, g]
  have hK_ga : gingerDiagK (γ / α) σ₀ = 0 := gingerDiagK_zero _
  set v_lit := Real.sqrt (gingerBeta α (gingerDrT γ U₀ (α • σ₀) g) g) •
    gingerDrT γ U₀ (α • σ₀) g
  have hv_lit : v_lit = ![1, 0] := by
    have hβ : gingerBeta α (gingerDrT γ U₀ (α • σ₀) g) g = 1 := by
      rw [hh_lit, gingerBeta_def]; simp [α, g, dotProduct, Fin.sum_univ_two]; norm_num
    dsimp only [v_lit]; rw [hβ, hh_lit, Real.sqrt_one, one_smul]
  set r1u := gingerRank1Update U₀ (gingerDiagK (γ / α) σ₀) v_lit
  have hS_lit_eq : U₀ * diagonal (gingerDiagK (γ / α) σ₀) * U₀ᵀ + vecMulVec v_lit v_lit =
      Matrix.of ![![1, 0], ![0, 0]] := by
    rw [hK_ga, hv_lit]; ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨_, _, _, hK'eig, _⟩ := gingerRank1Update_spec_proj (d := 2) (τ := 1) (by omega) hU₀
    (k := gingerDiagK (γ / α) σ₀) (fun i ↦ by rw [hK_ga]; exact le_rfl) v_lit
  have hK'0 : r1u.2 0 = 1 := by
    rw [hK'eig 0 (by rw [Fintype.card_fin]; omega)]
    exact eigenvalues₀_zero_of_eq_diag_c_zero _ (by norm_num) hS_lit_eq _
  have hlit_σ : (gingerUpdAlg1Literal γ α U₀ σ₀ g).2 0 = 0 := by
    rw [gingerUpdAlg1Literal_def]; dsimp only
    change gingerSigmaOfK γ r1u.2 0 = 0
    rw [gingerSigmaOfK_def, hK'0]; norm_num [γ]
  have hlit_zero : (gingerUpdAlg1Literal γ α U₀ σ₀ g).2 = 0 := by ext i; fin_cases i; exact hlit_σ
  have hlit_inv00 : (gingerMatrix γ (gingerUpdAlg1Literal γ α U₀ σ₀ g).1
      (gingerUpdAlg1Literal γ α U₀ σ₀ g).2)⁻¹ 0 0 = 1 := by
    rw [hlit_zero, gingerMatrix_zero_sigma]; simp [γ]
  have hS_corr_eq : gingerIdealComplement γ α U₀ σ₀ g =
      Matrix.of ![![(1 / 3 : ℝ), 0], ![0, 0]] := by
    rw [gingerIdealComplement_def]; dsimp only
    rw [gingerDrT_zero_sigma, gingerDiagK_zero, gingerBeta_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [γ, α, g, dotProduct, Fin.sum_univ_two]; norm_num
  obtain ⟨hcorr_σ, hema00⟩ :=
    fin2_corr_and_ema_of_complement_eq (by norm_num) (by norm_num) hU₀ hσ₀ g hS_corr_eq
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, hU₀, hσ₀, hlit_σ, hcorr_σ,
    hlit_inv00, hema00, ?_⟩
  intro h; have h00 := congrFun (congrFun h 0) 0; rw [hlit_inv00, hema00] at h00; norm_num at h00

/-- **Counterexample 2b**: at `d = 2, τ = 1`, `γ = 1`, `α = 1 / 2`, `U₀ = [[1], [0]]`, `σ₀ = ![1]`,
and `g = 0`, `h = 0` isolates the omitted `α⁻¹` factor on `K_{γ/α}` (away from any pseudoinverse
singularity): `gingerUpdAlg1Literal` produces `σ_lit 0 = 1 / 5` instead of `1 / 2`, so
`(gingerMatrix γ U_lit σ_lit)⁻¹ 0 0 = 5 / 6 ≠ 2 / 3`. -/
theorem errata_alg1_literal_ne_ema_of_nonzero_sigma :
    let γ : ℝ := 1
    let α : ℝ := 1 / 2
    let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let σ₀ : Fin 1 → ℝ := ![1]
    let g : Fin 2 → ℝ := 0
    let lit := gingerUpdAlg1Literal γ α U₀ σ₀ g
    let corr := gingerUpd γ α U₀ σ₀ g
    (1 : ℕ) < 2 ∧ 0 < γ ∧ 0 < α ∧ α < 1 ∧ U₀ᵀ * U₀ = 1 ∧ (∀ i, 0 ≤ σ₀ i) ∧
      lit.2 0 = 1 / 5 ∧ corr.2 0 = 1 / 2 ∧
      (gingerMatrix γ lit.1 lit.2)⁻¹ 0 0 = 5 / 6 ∧
      (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U₀ σ₀ +
        (1 - α) • vecMulVec g g)⁻¹ 0 0 = 2 / 3 ∧
      (gingerMatrix γ lit.1 lit.2)⁻¹ ≠
        (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + α • gingerUndamped U₀ σ₀ +
          (1 - α) • vecMulVec g g)⁻¹ := by
  dsimp only
  let γ : ℝ := 1; let α : ℝ := 1 / 2; let U₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let σ₀ : Fin 1 → ℝ := ![1]; let g : Fin 2 → ℝ := 0
  have hU₀ : U₀ᵀ * U₀ = 1 := fin2_e0_col_orthonormal
  have hσ₀ : ∀ i, 0 ≤ σ₀ i := fun i ↦ by fin_cases i; norm_num [σ₀]
  have hh_lit : gingerDrT γ U₀ (α • σ₀) g = 0 := by
    rw [gingerDrT_def]; ext i; simp [g, Matrix.mulVec, dotProduct]
  have hK_ga_0 : gingerDiagK (γ / α) σ₀ 0 = 1 / 6 := by
    rw [gingerDiagK_def]; norm_num [γ, α, σ₀]
  have hK_ga_nn : ∀ i, 0 ≤ gingerDiagK (γ / α) σ₀ i := fun i ↦ by
    fin_cases i; dsimp; rw [hK_ga_0]; norm_num
  set v_lit := Real.sqrt (gingerBeta α (gingerDrT γ U₀ (α • σ₀) g) g) •
    gingerDrT γ U₀ (α • σ₀) g
  have hv_lit : v_lit = 0 := by dsimp only [v_lit]; rw [hh_lit, smul_zero]
  set r1u := gingerRank1Update U₀ (gingerDiagK (γ / α) σ₀) v_lit
  have hS_lit_eq : U₀ * diagonal (gingerDiagK (γ / α) σ₀) * U₀ᵀ + vecMulVec v_lit v_lit =
      Matrix.of ![![(1 / 6 : ℝ), 0], ![0, 0]] := by
    rw [hv_lit]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Matrix.vecMul, dotProduct, hK_ga_0]
  obtain ⟨hU_lit, _, _, hK'eig, hMul⟩ :=
    gingerRank1Update_spec_proj (d := 2) (τ := 1) (by omega) hU₀ hK_ga_nn v_lit
  have hK'0 : r1u.2 0 = 1 / 6 := by
    rw [hK'eig 0 (by rw [Fintype.card_fin]; omega)]
    exact eigenvalues₀_zero_of_eq_diag_c_zero _ (by norm_num) hS_lit_eq _
  have hlit_σ : (gingerUpdAlg1Literal γ α U₀ σ₀ g).2 0 = 1 / 5 := by
    rw [gingerUpdAlg1Literal_def]; dsimp only
    change gingerSigmaOfK γ r1u.2 0 = 1 / 5
    rw [gingerSigmaOfK_def, hK'0]; norm_num [γ]
  have hlit_nn : ∀ i, 0 ≤ (gingerUpdAlg1Literal γ α U₀ σ₀ g).2 i := fun i ↦ by
    fin_cases i; dsimp; rw [hlit_σ]; norm_num
  have hlit_10 : r1u.1 1 0 = 0 := by
    have h10 := congrFun (congrFun hMul 1) 0; rw [hS_lit_eq] at h10
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero, diagonal_apply_eq,
      Fin.isValue] at h10
    change 0 = r1u.1 1 0 * r1u.2 0 at h10; rw [hK'0] at h10; linarith
  have hlit_00_sq : r1u.1 0 0 * r1u.1 0 0 = 1 := by
    have h00 := congrFun (congrFun hU_lit 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq] at h00
    change r1u.1 0 0 * r1u.1 0 0 + r1u.1 1 0 * r1u.1 1 0 = 1 at h00
    rw [hlit_10] at h00; linarith
  have hlit_inv00 : (gingerMatrix γ (gingerUpdAlg1Literal γ α U₀ σ₀ g).1
      (gingerUpdAlg1Literal γ α U₀ σ₀ g).2)⁻¹ 0 0 = 5 / 6 := by
    change (gingerMatrix γ r1u.1 (gingerUpdAlg1Literal γ α U₀ σ₀ g).2)⁻¹ 0 0 = 5 / 6
    rw [gingerMatrix_inv_eq_woodbury (by norm_num : 0 < γ) hU_lit hlit_nn, gingerDrTMatrix_def]
    change (γ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      r1u.1 * diagonal (gingerDiagK γ (gingerUpdAlg1Literal γ α U₀ σ₀ g).2) * r1u.1ᵀ) 0 0 = 5 / 6
    have hK_lit : gingerDiagK γ (gingerUpdAlg1Literal γ α U₀ σ₀ g).2 0 = 1 / 6 := by
      rw [gingerDiagK_def, hlit_σ]; norm_num [γ]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, diagonal_apply_eq]
    rw [hK_lit, show γ⁻¹ - r1u.1 0 0 * (1 / 6) * r1u.1 0 0 =
        γ⁻¹ - (r1u.1 0 0 * r1u.1 0 0) * (1 / 6) by ring, hlit_00_sq]
    norm_num [γ]
  have hS_corr_eq : gingerIdealComplement γ α U₀ σ₀ g =
      Matrix.of ![![(1 / 3 : ℝ), 0], ![0, 0]] := by
    rw [gingerIdealComplement_def]; dsimp only
    have hh_corr : gingerDrT (γ / α) U₀ σ₀ g = 0 := by
      rw [gingerDrT_def]; ext i; simp [g, Matrix.mulVec, dotProduct]
    have hK_scaled : (fun i ↦ α⁻¹ * gingerDiagK (γ / α) σ₀ i) = fun _ ↦ (1 / 3 : ℝ) := by
      ext i; fin_cases i; dsimp; rw [hK_ga_0]; norm_num [α]
    rw [hh_corr, hK_scaled]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.zero_apply, mul_zero,
      smul_zero, add_zero, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [U₀]
  obtain ⟨hcorr_σ, hema00⟩ :=
    fin2_corr_and_ema_of_complement_eq (by norm_num) (by norm_num) hU₀ hσ₀ g hS_corr_eq
  refine ⟨by omega, by norm_num, by norm_num, by norm_num, hU₀, hσ₀, hlit_σ, hcorr_σ,
    hlit_inv00, hema00, ?_⟩
  intro h; have h00 := congrFun (congrFun h 0) 0; rw [hlit_inv00, hema00] at h00; norm_num at h00

/-- **Repaired `upd` specification**: `gingerUpd` satisfies `IsGingerUpdateStep`, its output
satisfies the Woodbury inverse identity `gingerMatrix_inv_eq_woodbury`, and it preserves the
spectral bound `0 ≤ σ' i ≤ M_d ^ 2`. -/
theorem errata_alg1_repaired {d τ : ℕ} (hτ : τ < d) {γ α M_d : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hM : 0 ≤ M_d) {U : Matrix (Fin d) (Fin τ) ℝ} (hU : Uᵀ * U = 1)
    {σ : Fin τ → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i) (hσM : ∀ i, σ i ≤ M_d ^ 2) {g : Fin d → ℝ}
    (hg : ‖WithLp.toLp 2 g‖ ≤ M_d) :
    let (U', σ') := gingerUpd γ α U σ g
    IsGingerUpdateStep γ α U σ g U' σ' ∧
      (gingerMatrix γ U' σ')⁻¹ = gingerDrTMatrix γ U' σ' ∧
      (∀ i, 0 ≤ σ' i ∧ σ' i ≤ M_d ^ 2) := by
  dsimp only
  have hstep := gingerUpd_satisfies_isGingerUpdateStep hτ hγ hα₀ hα₁ hU hσ₀ g
  rcases id hstep with ⟨_, hU', hσ'₀, _, _, _⟩
  exact ⟨hstep, gingerMatrix_inv_eq_woodbury hγ hU' hσ'₀,
    fun i ↦ isGingerUpdateStep_preserves_bound hγ hα₀ hα₁ hM hU hσ₀ hσM hg hstep i⟩

end Alg1UpdDiscrepancy

end Papers.arxiv_2402_03295
