module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.LinearSolve
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2402_03633.Assumption

import CslibFrontier.Computability.Circuit.FullArithmetic
import CslibFrontier.Computability.Circuit.LinearSolve
import CslibFrontier.Crypto.Negligible.InversePolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 (Part 1): All-(Injective)-But-One and Two-Branch Lossy Trapdoor Functions

Formalizes Section 6 (`6-LTDF.tex`) and Theorem 1.2 (`1-intro.tex:77-81`) of Quang Dao and Aayush
Jain, *Lossy Cryptography from Code-Based Assumptions* (`arXiv:2402.03633`): full-rank difference
matrices over `GaloisField 2 L`, Lemma 6.2 (`ltdf_noise_bound`), Theorem 6.3
(`aboltdfConstruction_isABOLTDF`), and Theorem 1.2 (`ltdfConstruction_isLTDF`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix Cslib.Probability.PMF

namespace Papers.arxiv_2402_03633

/-! ### Source-Note Witness on $D'$ (`6-LTDF.tex:52`) -/

/-- **Source-Note Witness (`6-LTDF.tex:52`)**: for $1 < \Gamma < D$, the printed expression
$\frac{\Gamma D}{\Gamma - D}$ is strictly negative (and equals $-1 / (1 / \Gamma - 1 / D)$),
whereas $D' = \frac{\Gamma D}{D - \Gamma} > 0$ satisfies the harmonic identity
$\frac{1}{D} + \frac{1}{D'} = \frac{1}{\Gamma}$ stated on the same line. -/
theorem ltdf_dPrime_sign_note {Γ D : ℝ} (hΓ : 1 < Γ) (hD : Γ < D) :
    Γ * D / (Γ - D) < 0 ∧
    (let D' := Γ * D / (D - Γ)
     0 < D' ∧ 1 / D + 1 / D' = 1 / Γ) := by
  have hΓ0 : 0 < Γ := by linarith
  have hD0 : 0 < D := by linarith
  have hsub_neg : Γ - D < 0 := by linarith
  have hsub_pos : 0 < D - Γ := by linarith
  refine ⟨div_neg_of_pos_of_neg (mul_pos hΓ0 hD0) hsub_neg, ?_⟩
  dsimp only
  refine ⟨div_pos (mul_pos hΓ0 hD0) hsub_pos, ?_⟩
  field_simp [hΓ0.ne', hD0.ne', hsub_pos.ne']
  ring

/-! ### Full-Rank Difference Matrices over $\mathbb{F}_{2^L}$ (`6-LTDF.tex:78`) -/

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def gfBasis (L : ℕ) (hL : L ≠ 0) :
    Module.Basis (Fin L) (ZMod 2) (GaloisField 2 L) :=
  let b := IsNoetherian.finsetBasis (ZMod 2) (GaloisField 2 L)
  b.reindex (Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans
      ((GaloisField.finrank 2 hL).trans (Fintype.card_fin L).symm)))

private noncomputable def gfEndVec (L : ℕ) (hL : L ≠ 0) (α : GaloisField 2 L) :
    (Fin L → ZMod 2) →ₗ[ZMod 2] (Fin L → ZMod 2) :=
  let e := (gfBasis L hL).equivFun
  e.toLinearMap.comp
    ((Algebra.lmul (ZMod 2) (GaloisField 2 L) α).comp e.symm.toLinearMap)

private noncomputable def gfMat (L : ℕ) (hL : L ≠ 0) (α : GaloisField 2 L) :
    Matrix (Fin L) (Fin L) (ZMod 2) :=
  LinearMap.toMatrixAlgEquiv' (gfEndVec L hL α)

private lemma gfMat_one (L : ℕ) (hL : L ≠ 0) : gfMat L hL 1 = 1 := by
  unfold gfMat gfEndVec
  have hid :
      (gfBasis L hL).equivFun.toLinearMap.comp
        ((Algebra.lmul (ZMod 2) (GaloisField 2 L) 1).comp
          (gfBasis L hL).equivFun.symm.toLinearMap) = LinearMap.id := by
    ext v i
    simp [Pi.single_apply, eq_comm]
  rw [hid, LinearMap.toMatrixAlgEquiv'_id]

private lemma gfMat_mul (L : ℕ) (hL : L ≠ 0) (α β : GaloisField 2 L) :
    gfMat L hL (α * β) = gfMat L hL α * gfMat L hL β := by
  unfold gfMat
  rw [← LinearMap.toMatrixAlgEquiv'_comp]
  congr 1
  ext v i
  simp [gfEndVec, mul_assoc]

private lemma gfMat_add (L : ℕ) (hL : L ≠ 0) (α β : GaloisField 2 L) :
    gfMat L hL (α + β) = gfMat L hL α + gfMat L hL β := by
  unfold gfMat
  rw [← map_add]
  congr 1
  ext v i
  simp [gfEndVec]

private lemma gfMat_zero (L : ℕ) (hL : L ≠ 0) : gfMat L hL 0 = 0 := by
  unfold gfMat
  rw [← map_zero LinearMap.toMatrixAlgEquiv']
  congr 1
  ext v i
  simp [gfEndVec]

private lemma gfMat_smul (L : ℕ) (hL : L ≠ 0) (c : ZMod 2) (α : GaloisField 2 L) :
    gfMat L hL (c • α) = c • gfMat L hL α := by
  unfold gfMat
  rw [← map_smul]
  congr 1
  ext v i
  simp [gfEndVec]

/-- Full-rank difference (FRD) matrix $H_\tau \in \mathbb{F}_2^{L \times L}$ (`6-LTDF.tex:78`),
representing multiplication by $\tau \in \mathbb{F}_{2^L} \cong \mathbb{F}_2^L$. -/
noncomputable def frdMatrix (L : ℕ) (τ : Fin L → ZMod 2) : Matrix (Fin L) (Fin L) (ZMod 2) :=
  if hL : L = 0 then 0 else gfMat L hL ((gfBasis L hL).equivFun.symm τ)

/-- Explicit matrix inverse $(H_\tau)^{-1} \in \mathbb{F}_2^{L \times L}$ for $\tau \neq 0$,
realized as multiplication by $\tau^{-1}$ in $\mathbb{F}_{2^L}$ (and $0$ at $\tau = 0$). -/
noncomputable def frdInv (L : ℕ) (τ : Fin L → ZMod 2) : Matrix (Fin L) (Fin L) (ZMod 2) :=
  if hL : L = 0 then 0 else gfMat L hL (((gfBasis L hL).equivFun.symm τ)⁻¹)

@[simp] theorem frdMatrix_zero (L : ℕ) : frdMatrix L 0 = 0 := by
  unfold frdMatrix
  split_ifs with hL
  · rfl
  · simp [gfMat_zero]

theorem frdMatrix_add (L : ℕ) (τ₁ τ₂ : Fin L → ZMod 2) :
    frdMatrix L (τ₁ + τ₂) = frdMatrix L τ₁ + frdMatrix L τ₂ := by
  unfold frdMatrix
  split_ifs with hL
  · simp
  · simp [map_add, gfMat_add]

theorem frdMatrix_sub (L : ℕ) (τ₁ τ₂ : Fin L → ZMod 2) :
    frdMatrix L (τ₁ - τ₂) = frdMatrix L τ₁ - frdMatrix L τ₂ := by
  have hchar : ∀ x y : ZMod 2, x - y = x + y := by decide
  have h1 : τ₁ - τ₂ = τ₁ + τ₂ := funext fun idx ↦ hchar (τ₁ idx) (τ₂ idx)
  have h2 : frdMatrix L τ₁ - frdMatrix L τ₂ = frdMatrix L τ₁ + frdMatrix L τ₂ :=
    Matrix.ext fun i j ↦ hchar (frdMatrix L τ₁ i j) (frdMatrix L τ₂ i j)
  rw [h1, h2]
  exact frdMatrix_add L τ₁ τ₂

theorem frdMatrix_smul (L : ℕ) (c : ZMod 2) (τ : Fin L → ZMod 2) :
    frdMatrix L (c • τ) = c • frdMatrix L τ := by
  unfold frdMatrix
  split_ifs with hL
  · simp
  · simp [map_smul, gfMat_smul]

/-- Basis expansion of `frdMatrix L τ` in the coordinates of `τ`, showing each entry `(i, j)` of
`frdMatrix L τ` is a fixed $\mathbb{F}_2$-linear form in `τ`. -/
theorem frdMatrix_eq_sum_single (L : ℕ) (τ : Fin L → ZMod 2) :
    frdMatrix L τ = ∑ k : Fin L, τ k • frdMatrix L (Pi.single k 1) := by
  let f : (Fin L → ZMod 2) →ₗ[ZMod 2] Matrix (Fin L) (Fin L) (ZMod 2) :=
    { toFun := frdMatrix L
      map_add' := frdMatrix_add L
      map_smul' := frdMatrix_smul L }
  have hτ : τ = ∑ k : Fin L, τ k • Pi.single k 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change f τ = ∑ k : Fin L, τ k • f (Pi.single k 1)
  conv_lhs => rw [hτ]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_smul f (τ k) (Pi.single k 1)

/-- Left inverse law `(H_τ)⁻¹ * H_τ = 1` for every nonzero $\tau \in \mathbb{F}_2^L$
(`6-LTDF.tex:78`). -/
theorem frdInv_mul_frdMatrix {L : ℕ} {τ : Fin L → ZMod 2} (hτ : τ ≠ 0) :
    frdInv L τ * frdMatrix L τ = 1 := by
  have hL : L ≠ 0 := by
    rintro rfl
    exact hτ (Subsingleton.elim _ _)
  unfold frdInv frdMatrix
  rw [dite_eq_right hL, dite_eq_right hL, ← gfMat_mul]
  have hα : (gfBasis L hL).equivFun.symm τ ≠ 0 :=
    fun hz ↦ hτ ((gfBasis L hL).equivFun.symm.injective (hz.trans (map_zero _).symm))
  rw [inv_mul_cancel₀ hα, gfMat_one]

/-- Right inverse law `H_τ * (H_τ)⁻¹ = 1` for every nonzero $\tau \in \mathbb{F}_2^L$. -/
theorem frdMatrix_mul_frdInv {L : ℕ} {τ : Fin L → ZMod 2} (hτ : τ ≠ 0) :
    frdMatrix L τ * frdInv L τ = 1 := by
  have hL : L ≠ 0 := by
    rintro rfl
    exact hτ (Subsingleton.elim _ _)
  unfold frdInv frdMatrix
  rw [dite_eq_right hL, dite_eq_right hL, ← gfMat_mul]
  have hα : (gfBasis L hL).equivFun.symm τ ≠ 0 :=
    fun hz ↦ hτ ((gfBasis L hL).equivFun.symm.injective (hz.trans (map_zero _).symm))
  rw [mul_inv_cancel₀ hα, gfMat_one]

/-- Straight-line Gaussian elimination `Cslib.LinearAlgebra.vecMulSolve (frdMatrix L τ)ᵀ v`
computes `(H_τ)⁻¹ *ᵥ v` for every nonzero $\tau \in \mathbb{F}_2^L$. -/
theorem vecMulSolve_transpose_frdMatrix {L : ℕ} {τ : Fin L → ZMod 2} (hτ : τ ≠ 0)
    (v : Fin L → ZMod 2) :
    Cslib.LinearAlgebra.vecMulSolve (frdMatrix L τ)ᵀ v = frdInv L τ *ᵥ v := by
  let x₀ := frdInv L τ *ᵥ v
  have hx₀ : x₀ ᵥ* (frdMatrix L τ)ᵀ = v := by
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, frdMatrix_mul_frdInv hτ, Matrix.one_mulVec]
  have hsol := Cslib.LinearAlgebra.vecMul_vecMulSolve (frdMatrix L τ)ᵀ v ⟨x₀, hx₀⟩
  rw [Matrix.vecMul_transpose] at hsol
  have hmul := congrArg (frdInv L τ *ᵥ ·) hsol
  rwa [Matrix.mulVec_mulVec, frdInv_mul_frdMatrix hτ, Matrix.one_mulVec] at hmul

/-! ### Lemma 6.2: Noise Growth Bound (`lem:ltdf-noise-bound`, `6-LTDF.tex:82-100`) -/

/-- Pushing `matBernoulliPMF` forward along right matrix-vector multiplication `E ↦ E *ᵥ v` yields
the `ℓ`-fold i.i.d. product of single-row inner-product distributions. -/
private lemma map_matBernoulliPMF_mulVec_eq_pi {ℓ m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (v : Fin m → ZMod 2) :
    (matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).map (fun E ↦ E *ᵥ v) =
      Cslib.Probability.PMF.pi (fun _ : Fin ℓ ↦
        (vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).map (fun row ↦ dotProduct row v)) := by
  ext y
  rw [matBernoulliPMF_eq, PMF.map_comp, PMF.map_apply, Cslib.Probability.PMF.pi_apply,
    tsum_fintype]
  -- Bijection `(Fin ℓ × Fin m → ZMod 2) ≃ (Fin ℓ → Fin m → ZMod 2)`
  let curryEq : (Fin ℓ × Fin m → ZMod 2) ≃ (Fin ℓ → Fin m → ZMod 2) := Equiv.curry _ _ _
  rw [← Equiv.sum_comp curryEq.symm]
  have hprod_rows : ∀ rows : Fin ℓ → Fin m → ZMod 2,
      vecBernoulliPMF (ZMod 2) (Fin ℓ × Fin m) ε hε0 hε1 (curryEq.symm rows) =
        ∏ i : Fin ℓ, vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1 (rows i) := by
    intro rows
    simp only [vecBernoulliPMF_apply, Fintype.prod_prod_type]
    rfl
  have hcond_rows : ∀ rows : Fin ℓ → Fin m → ZMod 2,
      (y = (Matrix.of fun i j ↦ curryEq.symm rows (i, j)) *ᵥ v) ↔
        ∀ i : Fin ℓ, y i = dotProduct (rows i) v := by
    intro rows
    refine ⟨fun h i ↦ by simpa [Matrix.mulVec, curryEq] using congrFun h i,
      fun h ↦ funext fun i ↦ by simpa [Matrix.mulVec, curryEq] using h i⟩
  simp only [Function.comp_apply, hprod_rows, hcond_rows]
  -- Factor product of row sums via `Fintype.prod_sum`
  have hrhs :
      (∏ i : Fin ℓ,
        ((vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).map (fun row ↦ dotProduct row v)) (y i)) =
      ∑ rows : Fin ℓ → Fin m → ZMod 2,
        ∏ i : Fin ℓ,
          if y i = dotProduct (rows i) v then
            vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1 (rows i)
          else 0 := by
    simp only [PMF.map_apply, tsum_fintype]
    rw [← Fintype.prod_sum (fun (i : Fin ℓ) (row : Fin m → ZMod 2) ↦
      if y i = dotProduct row v then vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1 row else 0)]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.sum_congr rfl fun row _ ↦ ?_
    by_cases h : y i = dotProduct row v <;> simp [h]
  rw [hrhs]
  refine Finset.sum_congr rfl fun rows _ ↦ ?_
  by_cases hall : ∀ i : Fin ℓ, y i = dotProduct (rows i) v
  · rw [ite_eq_left hall]
    exact (Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)).symm
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm

/-- Single-input Chernoff bound inside **Lemma 6.2 (`lem:ltdf-noise-bound`, `6-LTDF.tex:88-97`)**:
for any fixed $x \in \mathbb{F}_2^{t s}$ (`wt(spfy(x)) = t`), if $\varepsilon t \le \gamma /
(\alpha + 1)$, then $\Pr_{E \sim \mathrm{Ber}(\varepsilon)^{\ell \times m}}[\mathrm{wt}(E \cdot
\mathrm{spfy}(x)) \ge \gamma \ell] \le \exp\left(\frac{\gamma \ell}{\alpha + 1} (\alpha -
(1 + \alpha) \ln(1 + \alpha))\right)$. -/
theorem ltdf_single_noise_bound {ℓ m t s : ℕ} (hw : t * 2 ^ s ≤ m)
    {ε γ α : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (_hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hε_rate : ε * (t : ℝ) ≤ γ / (α + 1))
    (x : Fin (t * s) → ZMod 2) :
    (((matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).toOuterMeasure
      {E | γ * (ℓ : ℝ) ≤ (hammingNorm (E *ᵥ sparsifyInto m t s hw x) : ℝ)}).toReal) ≤
      Real.exp ((γ * (ℓ : ℝ) / (α + 1)) * (α - (1 + α) * Real.log (1 + α))) := by
  let v := sparsifyInto m t s hw x
  let pRow : PMF (ZMod 2) :=
    (vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).map fun row ↦ dotProduct row v
  -- Push the event `{E | γ * ℓ ≤ wt(E *ᵥ v)}` forward along `E ↦ E *ᵥ v`!
  have hpush :
      (matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).toOuterMeasure
        {E | γ * (ℓ : ℝ) ≤ (hammingNorm (E *ᵥ v) : ℝ)} =
      ((matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).map (fun E ↦ E *ᵥ v)).toOuterMeasure
        {y | γ * (ℓ : ℝ) ≤ (hammingNorm y : ℝ)} := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpush, map_matBernoulliPMF_mulVec_eq_pi hε0 hε1 v]
  -- Bound `(pRow 1).toReal = (1 - (1 - 2 * ε) ^ t) / 2 ≤ ε * t ≤ γ / (α + 1)`
  have hpRow_le : (pRow 1).toReal ≤ γ / (α + 1) := by
    have hcomm : (fun row : Fin m → ZMod 2 ↦ dotProduct row v) = fun row ↦ dotProduct v row :=
      funext fun row ↦ dotProduct_comm row v
    have h1 : (pRow 1).toReal =
        (((vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).map
          fun row ↦ decide (dotProduct v row = 1)) true).toReal := by
      dsimp only [pRow]
      rw [hcomm, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      congr 1
      refine Finset.sum_congr rfl fun row _ ↦ ?_
      by_cases hd : dotProduct v row = 1
      · simp [hd]
      · have hne : (1 : ZMod 2) ≠ dotProduct v row := Ne.symm hd
        simp [hd, hne]
    rw [h1, pilingUp_dotProduct_eq_one v hε0 hε1, hammingNorm_sparsifyInto hw x]
    exact (pilingUp_le_mul t hε0 hε1).trans hε_rate
  have hmean :
      (∑ _i : Fin ℓ, (pRow 1).toReal) ≤ γ * (ℓ : ℝ) / (α + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (ℓ : ℝ) * (pRow 1).toReal
          ≤ (ℓ : ℝ) * (γ / (α + 1)) := mul_le_mul_of_nonneg_left hpRow_le (Nat.cast_nonneg ℓ)
      _ = γ * (ℓ : ℝ) / (α + 1) := by ring
  have hprod_eq : (1 + α) * (γ * (ℓ : ℝ) / (α + 1)) = γ * (ℓ : ℝ) := by
    have hpos : 0 < α + 1 := by linarith
    field_simp [hpos.ne']
    ring
  have hcher := chernoff_entropic_le (fun _ : Fin ℓ ↦ pRow) hmean hα
  rwa [hprod_eq] at hcher

/-- **Lemma 6.2 (`lem:ltdf-noise-bound`, `6-LTDF.tex:82-100`)**: union-bounding
`ltdf_single_noise_bound` over all $2^{t s}$ inputs $x \in \mathbb{F}_2^{t s}$ gives
$\Pr_{E}[\exists x,\, \mathrm{wt}(E \cdot \mathrm{spfy}(x)) > \gamma \ell] \le 2^{t s} \exp\left(
\frac{\gamma \ell}{\alpha + 1}(\alpha - (1 + \alpha) \ln(1 + \alpha))\right)$. -/
theorem ltdf_noise_bound {ℓ m t s : ℕ} (hw : t * 2 ^ s ≤ m)
    {ε γ α : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hε_rate : ε * (t : ℝ) ≤ γ / (α + 1)) :
    (((matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1).toOuterMeasure
      {E | ¬ ∀ x : Fin (t * s) → ZMod 2,
        (hammingNorm (E *ᵥ sparsifyInto m t s hw x) : ℝ) ≤ γ * (ℓ : ℝ)}).toReal) ≤
      (2 : ℝ) ^ (t * s) *
        Real.exp ((γ * (ℓ : ℝ) / (α + 1)) * (α - (1 + α) * Real.log (1 + α))) := by
  let P_E := matBernoulliPMF (ZMod 2) ℓ m ε hε0 hε1
  have hsub :
      ({E : Matrix (Fin ℓ) (Fin m) (ZMod 2) | ¬ ∀ x : Fin (t * s) → ZMod 2,
        (hammingNorm (E *ᵥ sparsifyInto m t s hw x) : ℝ) ≤ γ * (ℓ : ℝ)} :
          Set (Matrix (Fin ℓ) (Fin m) (ZMod 2))) ⊆
      ⋃ x ∈ (Finset.univ : Finset (Fin (t * s) → ZMod 2)),
        {E | γ * (ℓ : ℝ) ≤ (hammingNorm (E *ᵥ sparsifyInto m t s hw x) : ℝ)} := by
    intro E hE
    simp only [Set.mem_ofPred, not_forall, not_le] at hE
    obtain ⟨x, hx⟩ := hE
    exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_univ x, hx.le⟩
  have hunion := (measure_mono (μ := P_E.toOuterMeasure) hsub).trans
    (measure_biUnion_finset_le Finset.univ _)
  have hfin :
      (∑ x : Fin (t * s) → ZMod 2,
        P_E.toOuterMeasure
          {E | γ * (ℓ : ℝ) ≤ (hammingNorm (E *ᵥ sparsifyInto m t s hw x) : ℝ)}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
  have htoR :
      (P_E.toOuterMeasure
        {E | ¬ ∀ x : Fin (t * s) → ZMod 2,
          (hammingNorm (E *ᵥ sparsifyInto m t s hw x) : ℝ) ≤ γ * (ℓ : ℝ)}).toReal ≤
      ∑ x : Fin (t * s) → ZMod 2,
        (P_E.toOuterMeasure
          {E | γ * (ℓ : ℝ) ≤ (hammingNorm (E *ᵥ sparsifyInto m t s hw x) : ℝ)}).toReal :=
    (ENNReal.toReal_mono hfin hunion).trans_eq
      (ENNReal.toReal_sum fun _ _ ↦
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
  calc
    _ ≤ ∑ _x : Fin (t * s) → ZMod 2,
          Real.exp ((γ * (ℓ : ℝ) / (α + 1)) * (α - (1 + α) * Real.log (1 + α))) :=
        htoR.trans (Finset.sum_le_sum fun x _ ↦
          ltdf_single_noise_bound hw hε0 hε1 hγ hα hε_rate x)
    _ = (2 : ℝ) ^ (t * s) *
          Real.exp ((γ * (ℓ : ℝ) / (α + 1)) * (α - (1 + α) * Real.log (1 + α))) := by
        simp [Finset.sum_const, ZMod.card, Fintype.card_fin, nsmul_eq_mul]

/-! ### Construction (`fig:LTDF`) and Theorem 6.3 (`thm:ltdf`, `6-LTDF.tex:102-145`) -/

/-- Concatenates two $\mathbb{F}_2$-vectors into `Fin (m₁ + m₂) → ZMod 2` via `finSumFinEquiv`. -/
def appendZMod2Equiv (m₁ m₂ : ℕ) :
    ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) ≃ (Fin (m₁ + m₂) → ZMod 2) where
  toFun p idx := Sum.elim p.1 p.2 (finSumFinEquiv.symm idx)
  invFun f :=
    (fun i ↦ f (finSumFinEquiv (Sum.inl i)), fun j ↦ f (finSumFinEquiv (Sum.inr j)))
  left_inv p := by
    rcases p with ⟨u, v⟩
    ext <;> simp
  right_inv f := by
    ext idx
    rcases h : finSumFinEquiv.symm idx with i | j
    · have hidx : idx = finSumFinEquiv (Sum.inl i) := ((Equiv.eq_symm_apply _).mp h.symm).symm
      subst hidx
      simp
    · have hidx : idx = finSumFinEquiv (Sum.inr j) := ((Equiv.eq_symm_apply _).mp h.symm).symm
      subst hidx
      simp

/-- Parameter bundle for the Dense-Sparse LPN $\mathrm{ABO\text{-}LTDF}$ construction (`fig:LTDF`,
`6-LTDF.tex:44-55`). -/
structure LTDFParams where
  /-- Column sparsity $k \ge 3$. -/
  k : ℕ
  /-- Desired lossiness factor $\Gamma > 1$. -/
  Γ : ℝ
  /-- Compression factor $D > \Gamma$. -/
  D : ℝ
  /-- Sparsity exponent $\delta \in (\delta_{\mathrm{compress}}(k, D), 1)$. -/
  δ : ℝ
  /-- Relative decoding radius $\delta_{\mathcal{C}} \in (0, 1 / 2)$ of the linear code family. -/
  δ_C : ℝ
  /-- Noise sparsity fraction $\gamma \in (0, \delta_{\mathcal{C}}]$. -/
  γ : ℝ
  /-- Chernoff slack parameter $\alpha > 0$. -/
  α : ℝ
  /-- Sparse-matrix row count $n(\lambda)$. -/
  nDim : ℕ → ℕ
  /-- Dense compression row count $r(\lambda)$ (e.g. $n(\lambda) / 2$). -/
  rDim : ℕ → ℕ
  /-- Sample count $m(\lambda)$. -/
  m : ℕ → ℕ
  /-- Block count $t(\lambda) = \lfloor n(\lambda)^\delta \rfloor$. -/
  t : ℕ → ℕ
  /-- Log-block-width $s(\lambda) = \lfloor \log_2(m(\lambda) / t(\lambda)) \rfloor$. -/
  sBlock : ℕ → ℕ
  /-- Codeword block length $\ell(\lambda)$. -/
  ell : ℕ → ℕ
  /-- Noise rate $\varepsilon(\lambda) \in [0, 1]$. -/
  ε : ℕ → ℝ
  /-- Good sparse matrix distribution ensemble $\mathcal{M}_{\mathrm{sparse}}$. -/
  M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2))
  /-- Generator matrices $C_\lambda \in \mathbb{F}_2^{(t s) \times \ell}$ of the code family. -/
  C_gen : (sec : ℕ) → Matrix (Fin (t sec * sBlock sec)) (Fin (ell sec)) (ZMod 2)
  /-- Bounded-distance decoders $\mathrm{Decode}_\lambda$. -/
  dec : (sec : ℕ) → (Fin (ell sec) → ZMod 2) → (Fin (t sec * sBlock sec) → ZMod 2)
  /-- Gate-complexity bound for $\mathrm{Decode}_\lambda$. -/
  decSize : ℕ → ℕ
  /-- Parameter range assumptions from `fig:LTDF`. -/
  hk : 3 ≤ k
  hΓ : 1 < Γ
  hD : Γ < D
  hδ_lo : deltaCompress k D < δ
  hδ_hi : δ < 1
  hγ_pos : 0 < γ
  hγ_le_δC : γ ≤ δ_C
  hα_pos : 0 < α
  hw : ∀ sec, t sec * 2 ^ (sBlock sec) ≤ m sec
  hn_poly : Cslib.PolynomiallyBounded nDim
  hr_poly : Cslib.PolynomiallyBounded rDim
  hm_poly : Cslib.PolynomiallyBounded m
  hs_poly : Cslib.PolynomiallyBounded sBlock
  hell_poly : Cslib.PolynomiallyBounded ell
  hdec_poly : Cslib.PolynomiallyBounded decSize
  hGood : IsGoodSparseDist nDim m (fun _ ↦ k) M
  hDec : ∀ sec, InformationTheory.HasPolyCircuitDecoder (C_gen sec) (dec sec) δ_C (decSize sec)
  hε0 : ∀ sec, 0 ≤ ε sec
  hε1 : ∀ sec, ε sec ≤ 1
  hε_rate : ∀ᶠ sec in Filter.atTop, ε sec * (t sec : ℝ) ≤ γ / (α + 1)
  /-- Chernoff tail bound `exp(...) ≤ 2 ^ (-2 * t * s)` (`6-LTDF.tex:96`). -/
  hNoise_tail : ∀ᶠ sec in Filter.atTop,
    Real.exp ((γ * (ell sec : ℝ) / (α + 1)) * (α - (1 + α) * Real.log (1 + α))) ≤
      (2 : ℝ) ^ (-2 * ((t sec * sBlock sec : ℕ) : ℝ))
  /-- Input length growth `2 * sec ≤ t * s` ensuring `2 ^ (-(t * s)) ≤ (1 / 4) ^ sec = negl`. -/
  htTilde_ge_sec : ∀ᶠ sec in Filter.atTop, 2 * sec ≤ t sec * sBlock sec
  /-- Lossy-branch range cardinality bound (`6-LTDF.tex:139-143`):
  $|\mathcal{B}_{\le}(n, k t)| \cdot |\mathcal{B}_{\le}(\ell, \lfloor \gamma \ell \rfloor)| \le
  2^{(t s) / \Gamma}$. -/
  hLossy_bound : ∀ᶠ sec in Filter.atTop,
    ((hammingBallLe (nDim sec) (k * t sec)).card : ℝ) *
      ((hammingBallLe (ell sec) ⌊γ * (ell sec : ℝ)⌋₊).card : ℝ) ≤
      (2 : ℝ) ^ (((t sec * sBlock sec : ℕ) : ℝ) / Γ)

/-- Branch-offset matrix $K_\tau = C^\top \cdot H_\tau \cdot G_{m, t} \in \mathbb{F}_2^{\ell \times
m}$ (`fig:LTDF`, `6-LTDF.tex:61,65`). -/
noncomputable def ltdfBranchMatrix (P : LTDFParams) (sec : ℕ)
    (τ : Fin (P.t sec * P.sBlock sec) → ZMod 2) :
    Matrix (Fin (P.ell sec)) (Fin (P.m sec)) (ZMod 2) :=
  (P.C_gen sec)ᵀ * frdMatrix (P.t sec * P.sBlock sec) τ *
    gadgetMatrixInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)

/-- **ABO-LTDF Construction (`fig:LTDF`, `6-LTDF.tex:57-73`)**:
- $\mathrm{Gen}(1^\lambda, \tau^*)$: sample $A \leftarrow \mathcal{M}_{\mathrm{DS}}$,
  $S \leftarrow \mathbb{F}_2^{\ell \times r}$, $E \leftarrow \mathrm{Ber}(\varepsilon)^{\ell \times
  m}$, set $B = S A + E + C^\top H_{\tau^*} G_{m, t}$, output $\mathrm{fk} = (A, B)$ and
  $\mathrm{td} = (S, \tau^*)$.
- $F(\mathrm{fk}, \tau, x)$: let $\tilde{x} = \mathrm{spfy}_{m, t}(x)$ and
  $B_\tau = B - C^\top H_\tau G_{m, t}$, output $(A \tilde{x}, B_\tau \tilde{x})$.
- $F^{-1}(\mathrm{td}, \tau, (y_1, y_2))$: output
  $(H_{\tau^* - \tau})^{-1} \cdot \mathrm{Decode}(y_2 - S y_1)$ via
  `Cslib.LinearAlgebra.vecMulSolve`. -/
@[expose] noncomputable def aboltdfConstruction (P : LTDFParams) : ABOLTDFFamily where
  inputLen sec := P.t sec * P.sBlock sec
  outputLen sec := P.rDim sec + P.ell sec
  fkLen sec := P.rDim sec * P.m sec + P.ell sec * P.m sec
  tdLen sec := P.ell sec * P.rDim sec + (P.t sec * P.sBlock sec)
  branchType sec := Fin (P.t sec * P.sBlock sec) → ZMod 2
  instFintypeBranch _ := inferInstance
  gen sec τStar :=
    (denseSparseMatrixDist (r := P.rDim sec) (P.M sec)).bind fun A ↦
      (PMF.uniformOfFintype (Matrix (Fin (P.ell sec)) (Fin (P.rDim sec)) (ZMod 2))).bind fun S ↦
        (matBernoulliPMF (ZMod 2) (P.ell sec) (P.m sec) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
          fun E ↦
            (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
              (A, S * A + E + ltdfBranchMatrix P sec τStar),
             appendBitsEquiv (P.ell sec * P.rDim sec) (P.t sec * P.sBlock sec)
              (matBitsEquiv (P.ell sec) (P.rDim sec) S,
               vecBitsEquiv (P.t sec * P.sBlock sec) τStar))
  eval sec fk τ x :=
    let p := (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)).symm fk
    let xTilde := sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) x
    let B_τ := p.2 - ltdfBranchMatrix P sec τ
    appendZMod2Equiv (P.rDim sec) (P.ell sec) (p.1 *ᵥ xTilde, B_τ *ᵥ xTilde)
  inv sec td τ y :=
    let tdPair := (appendBitsEquiv (P.ell sec * P.rDim sec) (P.t sec * P.sBlock sec)).symm td
    let S := (matBitsEquiv (P.ell sec) (P.rDim sec)).symm tdPair.1
    let τStar := (vecBitsEquiv (P.t sec * P.sBlock sec)).symm tdPair.2
    let yPair := (appendZMod2Equiv (P.rDim sec) (P.ell sec)).symm y
    let yPrime := yPair.2 - S *ᵥ yPair.1
    let v := P.dec sec yPrime
    Cslib.LinearAlgebra.vecMulSolve (frdMatrix (P.t sec * P.sBlock sec) (τStar - τ))ᵀ v

private lemma complexity_addConstMatPair_le (r m ℓ : ℕ)
    (K : Matrix (Fin ℓ) (Fin m) (ZMod 2)) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (abBits : Fin (r * m + ℓ * m) → Bool) ↦
        let p := (matPairBitsEquiv r m ℓ m).symm abBits
        matPairBitsEquiv r m ℓ m (p.1, p.2 + K)) ≤
      25 * (ℓ * m) := by
  let F : Fin (r * m + ℓ * m) → (Fin (r * m + ℓ * m) → ZMod 2) → ZMod 2 := fun out inp ↦
    match finSumFinEquiv.symm out with
    | Sum.inl idx => inp (finSumFinEquiv (Sum.inl idx))
    | Sum.inr idx =>
      let ij := finProdFinEquiv.symm idx
      inp (finSumFinEquiv (Sum.inr idx)) + K ij.1 ij.2
  have hsyn :
      Cslib.Circuits.Synthesis
        (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
        (Cslib.Circuits.inputs (r * m + ℓ * m)) (Set.range F) (ℓ * m) := by
    let cost : Fin (r * m + ℓ * m) → ℕ := fun out ↦
      match finSumFinEquiv.symm out with
      | Sum.inl _ => 0
      | Sum.inr _ => 1
    refine (Cslib.Circuits.Synthesis.family F cost ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · intro out
      rcases h : finSumFinEquiv.symm out with idx | idx
      · simp only [F, cost, h]
        exact Cslib.Circuits.Synthesis.of_mem ⟨_, rfl⟩
      · simp only [F, cost, h]
        exact Cslib.Circuits.Synthesis.full_unary
          (s := Cslib.Circuits.inputs (r * m + ℓ * m))
          (· + K (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) ⟨_, rfl⟩
    · rw [← Equiv.sum_comp finSumFinEquiv cost, Fintype.sum_sum_type]
      simp [cost]
  have hbridge := complexity_boolean_of_fullTwo_zmod2 hsyn
  refine (le_of_eq ?_).trans hbridge
  congr 1
  funext abBits out
  dsimp only [F]
  rcases h : finSumFinEquiv.symm out with idx | idx
  · have hout : out = finSumFinEquiv (Sum.inl idx) := ((Equiv.eq_symm_apply _).mp h.symm).symm
    subst hout
    simp
  · have hout : out = finSumFinEquiv (Sum.inr idx) := ((Equiv.eq_symm_apply _).mp h.symm).symm
    subst hout
    rcases hp : finProdFinEquiv.symm idx with ⟨i, j⟩
    have hidx : idx = finProdFinEquiv (i, j) := ((Equiv.eq_symm_apply _).mp hp.symm).symm
    subst hidx
    simp

/-- **Theorem 6.3 (`thm:ltdf`, `6-LTDF.tex:102-145`)**: assuming the Dense-Sparse LPN assumption
(`IsDSLPNPolyHard P.rDim P.nDim P.m P.M P.ε P.hε0 P.hε1`), `aboltdfConstruction P` is an
$\mathrm{ABO\text{-}LTDF}$ with input length $t(\lambda) s(\lambda)$, branches
$\mathbb{F}_2^{t(\lambda) s(\lambda)}$, and residual leakage
$r(\lambda) = (t(\lambda) s(\lambda)) / \Gamma$ (lossiness factor $\Gamma > 1$). -/
theorem aboltdfConstruction_isABOLTDF (P : LTDFParams)
    (hDSLPN : IsDSLPNPolyHard P.rDim P.nDim P.m P.M P.ε P.hε0 P.hε1) :
    IsABOLTDF (aboltdfConstruction P)
      (fun sec ↦ ((P.t sec * P.sBlock sec : ℕ) : ℝ) / P.Γ) := by
  have ht_poly : Cslib.PolynomiallyBounded P.t :=
    P.hm_poly.mono_of_le fun sec ↦
      (Nat.le_mul_of_pos_right (P.t sec) (pow_pos (by decide : 0 < 2) (P.sBlock sec))).trans
        (P.hw sec)
  have htTilde_poly : Cslib.PolynomiallyBounded (fun sec ↦ P.t sec * P.sBlock sec) :=
    ht_poly.mul P.hs_poly
  have herr_geom : Cslib.Crypto.Negligible (fun sec ↦ ((1 / 4 : ℝ≥0) ^ sec)) :=
    Cslib.Crypto.negligible_geometric (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Polynomial-size De Morgan circuit evaluation `(fk, x) ↦ F(fk, b, x)`
    intro b
    dsimp only [aboltdfConstruction] at b ⊢
    have hbound :
        Cslib.PolynomiallyBounded (fun sec ↦
          P.m sec * (2 * P.sBlock sec + 2) +
            25 * ((P.rDim sec + P.ell sec) * (3 * P.m sec + 2))) :=
      (P.hm_poly.mul (((Cslib.PolynomiallyBounded.const 2).mul P.hs_poly).add
        (Cslib.PolynomiallyBounded.const 2))).add
        ((Cslib.PolynomiallyBounded.const 25).mul
          ((P.hr_poly.add P.hell_poly).mul
            (((Cslib.PolynomiallyBounded.const 3).mul P.hm_poly).add
              (Cslib.PolynomiallyBounded.const 2))))
    refine hbound.mono_of_le fun sec ↦ ?_
    dsimp only
    set Lfk := P.rDim sec * P.m sec + P.ell sec * P.m sec
    set Lin := P.t sec * P.sBlock sec
    set Lout := P.rDim sec + P.ell sec
    let stage1 : (Fin (Lfk + Lin) → Bool) → (Fin (Lfk + P.m sec) → Bool) := fun fkx ↦
      Fin.append (fun i ↦ fkx (finSumFinEquiv (Sum.inl i)))
        (vecBitsEquiv (P.m sec) (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
          ((vecBitsEquiv Lin).symm (fun j ↦ fkx (finSumFinEquiv (Sum.inr j))))))
    let K_b := ltdfBranchMatrix P sec (b sec)
    let F_eval : Fin Lout → (Fin (Lfk + P.m sec) → ZMod 2) → ZMod 2 := fun out w ↦
      match finSumFinEquiv.symm out with
      | Sum.inl i =>
        ∑ j : Fin (P.m sec),
          w (Fin.castAdd (P.m sec) (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j))))) *
            w (Fin.natAdd Lfk j)
      | Sum.inr i =>
        ∑ j : Fin (P.m sec),
          (w (Fin.castAdd (P.m sec) (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j))))) -
            K_b i j) * w (Fin.natAdd Lfk j)
    have hs1 :
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation stage1 ≤
          P.m sec * (2 * P.sBlock sec + 2) := by
      have happ := Cslib.Circuits.complexity_append_le
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun fkx : Fin (Lfk + Lin) → Bool ↦ fkx ∘ fun i ↦ finSumFinEquiv (Sum.inl i))
        (fun fkx ↦ vecBitsEquiv (P.m sec)
          (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
            ((vecBitsEquiv Lin).symm (fkx ∘ fun j ↦ finSumFinEquiv (Sum.inr j)))))
      have hc2 := Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun fkx : Fin (Lfk + Lin) → Bool ↦ fkx ∘ fun j ↦ finSumFinEquiv (Sum.inr j))
        (fun xBits ↦ vecBitsEquiv (P.m sec)
          (sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec)
            ((vecBitsEquiv Lin).symm xBits)))
      rw [Cslib.Circuits.complexity_wiring, zero_add] at hc2
      have hw1 := Cslib.Circuits.complexity_wiring
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun i : Fin Lfk ↦ (finSumFinEquiv (Sum.inl i) : Fin (Lfk + Lin)))
      rw [hw1, zero_add] at happ
      exact happ.trans (hc2.trans (complexity_sparsifyInto_le (P.hw sec)))
    have hsF :
        Cslib.Circuits.Synthesis
          (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
          (Cslib.Circuits.inputs (Lfk + P.m sec)) (Set.range F_eval)
          (Lout * (3 * P.m sec + 2)) := by
      refine (Cslib.Circuits.Synthesis.family F_eval (fun _ ↦ 3 * P.m sec + 2) ?_).mono
        Set.Subset.rfl Set.Subset.rfl (by simp [Lout])
      intro out
      rcases h : finSumFinEquiv.symm out with i | i
      · simp only [F_eval, h]
        have hdot := Cslib.Circuits.Synthesis.full_dot
          (s := Cslib.Circuits.inputs (Lfk + P.m sec)) Finset.univ
          (fun j (w : Fin (Lfk + P.m sec) → ZMod 2) ↦
            w (Fin.castAdd (P.m sec) (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, j))))))
          (fun j w ↦ w (Fin.natAdd Lfk j))
          (fun j _ ↦ ⟨_, rfl⟩) (fun j _ ↦ ⟨_, rfl⟩)
        refine hdot.mono Set.Subset.rfl Set.Subset.rfl ?_
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      · simp only [F_eval, h]
        let diffEntry (j : Fin (P.m sec)) (w : Fin (Lfk + P.m sec) → ZMod 2) : ZMod 2 :=
          w (Fin.castAdd (P.m sec) (finSumFinEquiv (Sum.inr (finProdFinEquiv (i, j))))) - K_b i j
        have hsub_fam := Cslib.Circuits.Synthesis.family diffEntry (fun _ ↦ 1) fun j ↦
          Cslib.Circuits.Synthesis.full_unary
            (s := Cslib.Circuits.inputs (Lfk + P.m sec)) (· - K_b i j) ⟨_, rfl⟩
        have hdot := Cslib.Circuits.Synthesis.full_dot
          (s := Cslib.Circuits.inputs (Lfk + P.m sec) ∪ Set.range diffEntry) Finset.univ
          diffEntry (fun j w ↦ w (Fin.natAdd Lfk j))
          (fun j _ ↦ Set.mem_union_right _ ⟨j, rfl⟩)
          (fun j _ ↦ Set.mem_union_left _ ⟨_, rfl⟩)
        refine (hsub_fam.trans hdot).mono Set.Subset.rfl Set.Subset.rfl ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
    have hs2 := complexity_boolean_of_fullTwo_zmod2 hsF
    have heq_fn :
        (fun (fkx : Fin (Lfk + Lin) → Bool) ↦
          let p := (appendBitsEquiv Lfk Lin).symm fkx
          vecBitsEquiv Lout
            ((aboltdfConstruction P).eval sec p.1 (b sec) ((vecBitsEquiv Lin).symm p.2))) =
        (fun (wBits : Fin (Lfk + P.m sec) → Bool) (out : Fin Lout) ↦
          Cslib.BitString.bitEquiv (F_eval out (Cslib.BitString.bitEquiv.symm ∘ wBits))) ∘
          stage1 := by
      funext fkx out
      dsimp only [Function.comp_apply, aboltdfConstruction, stage1, F_eval, K_b]
      rcases h : finSumFinEquiv.symm out with i | i
      · have hout : out = finSumFinEquiv (Sum.inl i) := ((Equiv.eq_symm_apply _).mp h.symm).symm
        subst hout
        simp [appendZMod2Equiv,
          Fin.append_left, Fin.append_right, Matrix.mulVec, dotProduct]
      · have hout : out = finSumFinEquiv (Sum.inr i) := ((Equiv.eq_symm_apply _).mp h.symm).symm
        subst hout
        simp [appendZMod2Equiv,
          Fin.append_left, Fin.append_right, Matrix.mulVec, dotProduct]
    refine (le_of_eq (congrArg _ heq_fn)).trans
      ((Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation) stage1 _).trans
        (Nat.add_le_add hs1 hs2))
  · -- (2) Polynomial-size De Morgan circuit trapdoor inversion `(td, y) ↦ F⁻¹(td, b, y)`
    intro b
    dsimp only [aboltdfConstruction] at b ⊢
    have hkvc_id :
        Cslib.PolynomiallyBounded (fun n ↦
          25 * (n + (n * n) * (2 * n + 1) +
            (Cslib.Circuits.kernelVecCost n (n + 1) + n))) := by
      unfold Cslib.Circuits.kernelVecCost
      fun_prop
    have hbound :
        Cslib.PolynomiallyBounded (fun sec ↦
          25 * (P.ell sec * (2 * P.rDim sec + 3)) +
            P.decSize sec +
            25 * ((P.t sec * P.sBlock sec) +
              ((P.t sec * P.sBlock sec) * (P.t sec * P.sBlock sec)) *
                (2 * (P.t sec * P.sBlock sec) + 1) +
              (Cslib.Circuits.kernelVecCost (P.t sec * P.sBlock sec)
                (P.t sec * P.sBlock sec + 1) + (P.t sec * P.sBlock sec)))) :=
      (((Cslib.PolynomiallyBounded.const 25).mul
        (P.hell_poly.mul
          (((Cslib.PolynomiallyBounded.const 2).mul P.hr_poly).add
            (Cslib.PolynomiallyBounded.const 3)))).add P.hdec_poly).add
        (hkvc_id.comp htTilde_poly)
    refine hbound.mono_of_le fun sec ↦ ?_
    dsimp only
    set Lin := P.t sec * P.sBlock sec
    set Ltd := P.ell sec * P.rDim sec + Lin
    set Lout := P.rDim sec + P.ell sec
    -- Stage 1: `(td, y)` -> `(τ*, y' = y₂ - S *ᵥ y₁)` as bits (`Fin (Lin + ell) → Bool`)
    let F_yPrime : Fin (P.ell sec) → (Fin (Ltd + Lout) → ZMod 2) → ZMod 2 := fun i w ↦
      w (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr i)))) -
        ∑ k : Fin (P.rDim sec),
          w (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, k)))))) *
            w (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl k))))
    have hs_yP :
        Cslib.Circuits.Synthesis
          (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
          (Cslib.Circuits.inputs (Ltd + Lout)) (Set.range F_yPrime)
          (P.ell sec * (2 * P.rDim sec + 3)) := by
      refine (Cslib.Circuits.Synthesis.family F_yPrime (fun _ ↦ 2 * P.rDim sec + 3) ?_).mono
        Set.Subset.rfl Set.Subset.rfl (by simp)
      intro i
      have hdot := Cslib.Circuits.Synthesis.full_dot
        (s := Cslib.Circuits.inputs (Ltd + Lout)) Finset.univ
        (fun k (w : Fin (Ltd + Lout) → ZMod 2) ↦
          w (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, k)))))))
        (fun k w ↦ w (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl k)))))
        (fun k _ ↦ ⟨_, rfl⟩) (fun k _ ↦ ⟨_, rfl⟩)
      have hsub := hdot.trans (Cslib.Circuits.Synthesis.full_binary_mem
        (s := Cslib.Circuits.inputs (Ltd + Lout) ∪ _) (· - ·)
        (Set.mem_union_left _ ⟨finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr i))), rfl⟩)
        (Set.mem_union_right _ rfl))
      refine hsub.mono Set.Subset.rfl Set.Subset.rfl ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    let invStage1 : (Fin (Ltd + Lout) → Bool) → (Fin (Lin + P.ell sec) → Bool) := fun tdy ↦
      Fin.append
        (fun k ↦ tdy (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr k)))))
        (fun i ↦ Cslib.BitString.bitEquiv (F_yPrime i (Cslib.BitString.bitEquiv.symm ∘ tdy)))
    have hinv1 :
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation invStage1 ≤
          25 * (P.ell sec * (2 * P.rDim sec + 3)) := by
      have happ := Cslib.Circuits.complexity_append_le
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun tdy : Fin (Ltd + Lout) → Bool ↦
          tdy ∘ fun k ↦ finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr k))))
        (fun tdy i ↦ Cslib.BitString.bitEquiv
          (F_yPrime i (Cslib.BitString.bitEquiv.symm ∘ tdy)))
      rw [Cslib.Circuits.complexity_wiring, zero_add] at happ
      exact happ.trans (complexity_boolean_of_fullTwo_zmod2 hs_yP)
    -- Stage 2: `(τ*, y')` -> `(τ*, dec(y'))` (`Fin (Lin + Lin) → Bool`)
    let decBool : (Fin (P.ell sec) → Bool) → (Fin Lin → Bool) := fun yBits i ↦
      Cslib.BitString.bitEquiv
        (P.dec sec (fun j ↦ Cslib.BitString.bitEquiv.symm (yBits j)) i)
    let invStage2 : (Fin (Lin + P.ell sec) → Bool) → (Fin (Lin + Lin) → Bool) := fun u ↦
      Fin.append (fun k ↦ u (Fin.castAdd (P.ell sec) k))
        (decBool (fun j ↦ u (Fin.natAdd Lin j)))
    have hinv2 :
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation invStage2 ≤
          P.decSize sec := by
      have happ := Cslib.Circuits.complexity_append_le
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun u : Fin (Lin + P.ell sec) → Bool ↦ u ∘ Fin.castAdd (P.ell sec))
        (fun u ↦ decBool (u ∘ Fin.natAdd Lin))
      rw [Cslib.Circuits.complexity_wiring, zero_add] at happ
      have hc := Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation)
        (fun u : Fin (Lin + P.ell sec) → Bool ↦ u ∘ Fin.natAdd Lin) decBool
      rw [Cslib.Circuits.complexity_wiring, zero_add] at hc
      exact happ.trans (hc.trans (P.hDec sec).complexity_le)
    -- Stage 3: `(τ*, v)` -> `vecMulSolve (frdMatrix Lin (τ* - b sec))ᵀ v`
    let F_solve : Fin Lin → (Fin (Lin + Lin) → ZMod 2) → ZMod 2 := fun k w ↦
      Cslib.LinearAlgebra.vecMulSolve
        (frdMatrix Lin ((fun i ↦ w (Fin.castAdd Lin i)) - b sec))ᵀ
        (fun l ↦ w (Fin.natAdd Lin l)) k
    have hs_solve :
        Cslib.Circuits.Synthesis
          (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
          (Cslib.Circuits.inputs (Lin + Lin)) (Set.range F_solve)
          (Lin + (Lin * Lin) * (2 * Lin + 1) +
            (Cslib.Circuits.kernelVecCost Lin (Lin + 1) + Lin)) := by
      -- First compute `d k w = w (castAdd k) - b sec k` (`Lin` gates)
      let dFn (k : Fin Lin) (w : Fin (Lin + Lin) → ZMod 2) : ZMod 2 :=
        w (Fin.castAdd Lin k) - b sec k
      have hd_syn :
          Cslib.Circuits.Synthesis
            (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
            (Cslib.Circuits.inputs (Lin + Lin)) (Set.range dFn) Lin := by
        simpa using Cslib.Circuits.Synthesis.family dFn (fun _ ↦ 1) fun k ↦
          Cslib.Circuits.Synthesis.full_unary
            (s := Cslib.Circuits.inputs (Lin + Lin)) (· - b sec k) ⟨_, rfl⟩
      set S1 := Cslib.Circuits.inputs (Lin + Lin) ∪ Set.range dFn
      -- Next compute every `(i, l)` entry of `(frdMatrix Lin (d w))ᵀ`:
      -- `(frdMatrix Lin (d w))ᵀ i l = ∑ k : Fin Lin, dFn k w * frdMatrix Lin (Pi.single k 1) l i`
      let mEntry (il : Fin Lin × Fin Lin) (w : Fin (Lin + Lin) → ZMod 2) : ZMod 2 :=
        ∑ k : Fin Lin, dFn k w * frdMatrix Lin (Pi.single k 1) il.2 il.1
      have hm_syn :
          Cslib.Circuits.Synthesis
            (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2))
            S1 (Set.range mEntry) ((Lin * Lin) * (2 * Lin + 1)) := by
        refine (Cslib.Circuits.Synthesis.family mEntry (fun _ ↦ 2 * Lin + 1) ?_).mono
          Set.Subset.rfl Set.Subset.rfl (by simp)
        intro il
        let termEntry (k : Fin Lin) (w : Fin (Lin + Lin) → ZMod 2) : ZMod 2 :=
          dFn k w * frdMatrix Lin (Pi.single k 1) il.2 il.1
        have hconst : ∀ k : Fin Lin,
            Cslib.Circuits.Synthesis
              (Cslib.Circuits.fullInterpretation (Carrier := ZMod 2) (k := 2)) S1
              {termEntry k} 1 := fun k ↦
          Cslib.Circuits.Synthesis.full_unary (s := S1)
            (· * frdMatrix Lin (Pi.single k 1) il.2 il.1)
            (Set.mem_union_right _ ⟨k, rfl⟩)
        have hfam := Cslib.Circuits.Synthesis.family termEntry (fun _ ↦ 1) hconst
        have hsum := Cslib.Circuits.Synthesis.full_sum
          (s := S1 ∪ Set.range termEntry) Finset.univ termEntry
          (fun k _ ↦ Set.mem_union_right _ ⟨k, rfl⟩)
        refine (hfam.trans hsum).mono Set.Subset.rfl Set.Subset.rfl ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      set S2 := S1 ∪ Set.range mEntry
      have hsolve_raw := Cslib.Circuits.Synthesis.full_vecMulSolve
        (F := ZMod 2) (N := Lin + Lin) (s := S2)
        (fun i l w ↦ mEntry (i, l) w)
        (fun l w ↦ w (Fin.natAdd Lin l))
        (fun i l ↦ Set.mem_union_right _ ⟨(i, l), rfl⟩)
        (fun l ↦ Set.mem_union_left _ (Set.mem_union_left _ ⟨_, rfl⟩))
      refine (hd_syn.comp (hm_syn.comp hsolve_raw)).mono Set.Subset.rfl ?_ (by omega)
      rintro _ ⟨k, rfl⟩
      refine Set.mem_union_right _ (Set.mem_union_right _ ⟨k, funext fun w ↦ ?_⟩)
      dsimp only [F_solve]
      congr 2
      · ext i l
        have hexp := congrFun (congrFun (frdMatrix_eq_sum_single Lin
          ((fun idx ↦ w (Fin.castAdd Lin idx)) - b sec)) l) i
        simpa [Matrix.transpose_apply, Finset.sum_apply, mEntry, dFn] using hexp.symm
    let invStage3 : (Fin (Lin + Lin) → Bool) → (Fin Lin → Bool) := fun zBits k ↦
      Cslib.BitString.bitEquiv (F_solve k (Cslib.BitString.bitEquiv.symm ∘ zBits))
    have hinv3 :
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation invStage3 ≤
          25 * (Lin + (Lin * Lin) * (2 * Lin + 1) +
            (Cslib.Circuits.kernelVecCost Lin (Lin + 1) + Lin)) :=
      complexity_boolean_of_fullTwo_zmod2 hs_solve
    have heq_inv :
        (fun (tdy : Fin (Ltd + Lout) → Bool) ↦
          let p := (appendBitsEquiv Ltd Lout).symm tdy
          vecBitsEquiv Lin
            ((aboltdfConstruction P).inv sec p.1 (b sec) ((vecBitsEquiv Lout).symm p.2))) =
        invStage3 ∘ invStage2 ∘ invStage1 := by
      funext tdy k
      dsimp only [Function.comp_apply, aboltdfConstruction, invStage3, F_solve]
      rw [vecBitsEquiv_apply]
      -- Match `τ*` and `v = P.dec sec y'`
      have htau :
          (fun i : Fin Lin ↦
            Cslib.BitString.bitEquiv.symm
              ((invStage2 (invStage1 tdy)) (Fin.castAdd Lin i))) =
          (vecBitsEquiv Lin).symm
            (((appendBitsEquiv (P.ell sec * P.rDim sec) Lin).symm
              ((appendBitsEquiv Ltd Lout).symm tdy).1).2) := by
        ext i
        simp [invStage2, invStage1, Fin.append_left]
      have hv :
          (fun l : Fin Lin ↦
            Cslib.BitString.bitEquiv.symm
              ((invStage2 (invStage1 tdy)) (Fin.natAdd Lin l))) =
          P.dec sec
            (((appendZMod2Equiv (P.rDim sec) (P.ell sec)).symm
              ((vecBitsEquiv Lout).symm ((appendBitsEquiv Ltd Lout).symm tdy).2)).2 -
            (matBitsEquiv (P.ell sec) (P.rDim sec)).symm
              (((appendBitsEquiv (P.ell sec * P.rDim sec) Lin).symm
                ((appendBitsEquiv Ltd Lout).symm tdy).1).1) *ᵥ
              ((appendZMod2Equiv (P.rDim sec) (P.ell sec)).symm
                ((vecBitsEquiv Lout).symm ((appendBitsEquiv Ltd Lout).symm tdy).2)).1) := by
        ext l
        simp only [invStage2, invStage1, decBool, Fin.append_right,
          Cslib.BitString.bitEquiv.symm_apply_apply]
        congr 2
        ext i
        simp [F_yPrime, appendZMod2Equiv,
          Matrix.mulVec, dotProduct]
      rw [htau, hv]
    refine (le_of_eq (congrArg _ heq_inv)).trans ?_
    have hc1 := Cslib.Circuits.complexity_comp_le
      (I := Cslib.Circuits.Boolean.interpretation) (invStage2 ∘ invStage1) invStage3
    have hc2 := Cslib.Circuits.complexity_comp_le
      (I := Cslib.Circuits.Boolean.interpretation) invStage1 invStage2
    exact (hc1.trans (Nat.add_le_add hc2 hinv3)).trans
      (Nat.add_le_add (Nat.add_le_add hinv1 hinv2) le_rfl)
  · -- (3) Branch / mode indistinguishability (`6-LTDF.tex:111`)
    intro b₀ b₁ _
    dsimp only [aboltdfConstruction] at b₀ b₁ ⊢
    have hmat_lpn :=
      matrixLpn_indistinguishable_of_isLPNPolyHard P.hell_poly P.hr_poly P.hm_poly hDSLPN
    have hbranch_unif : ∀ b : (sec : ℕ) → Fin (P.t sec * P.sBlock sec) → ZMod 2,
        CircuitIndistinguishable (fun sec ↦ P.rDim sec * P.m sec + P.ell sec * P.m sec)
          (fun sec ↦ ((aboltdfConstruction P).gen sec (b sec)).map Prod.fst)
          (fun sec ↦ (matrixLpnUniformPMF (ℓ := P.ell sec)
            (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))).map
              (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec))) := by
      intro b
      let shiftFn (sec : ℕ) :
          (Fin (P.rDim sec * P.m sec + P.ell sec * P.m sec) → Bool) →
            (Fin (P.rDim sec * P.m sec + P.ell sec * P.m sec) → Bool) := fun abBits ↦
        let p := (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)).symm abBits
        matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
          (p.1, p.2 + ltdfBranchMatrix P sec (b sec))
      have hshift_poly :
          Cslib.PolynomiallyBounded (fun sec ↦
            Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (shiftFn sec)) := by
        have hbnd : Cslib.PolynomiallyBounded (fun sec ↦ 25 * (P.ell sec * P.m sec)) :=
          (Cslib.PolynomiallyBounded.const 25).mul (P.hell_poly.mul P.hm_poly)
        exact hbnd.mono_of_le fun sec ↦ complexity_addConstMatPair_le _ _ _ _
      have hmapped := hmat_lpn.map shiftFn hshift_poly
      have hlhs : ∀ sec,
          (((matrixLpnSamplePMF (ℓ := P.ell sec)
            (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))
            (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
              (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec))).map
              (shiftFn sec)) =
          ((aboltdfConstruction P).gen sec (b sec)).map Prod.fst := by
        intro sec
        simp only [matrixLpnSamplePMF_eq, aboltdfConstruction, shiftFn, PMF.map_bind, PMF.map_comp,
          Function.comp_def, Equiv.symm_apply_apply]
      have hrhs : ∀ sec,
          (((matrixLpnUniformPMF (ℓ := P.ell sec)
            (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))).map
              (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec))).map
              (shiftFn sec)) =
          (matrixLpnUniformPMF (ℓ := P.ell sec)
            (denseSparseMatrixDist (r := P.rDim sec) (P.M sec))).map
              (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)) := by
        intro sec
        simp only [matrixLpnUniformPMF_eq, shiftFn, PMF.map_bind, PMF.map_comp, Function.comp_def,
          Equiv.symm_apply_apply]
        congr 1; funext A
        -- `U ↦ U + K` preserves `PMF.uniformOfFintype`!
        set K := ltdfBranchMatrix P sec (b sec)
        have hunif_shift :
            (PMF.uniformOfFintype (Matrix (Fin (P.ell sec)) (Fin (P.m sec)) (ZMod 2))).map
              (· + K) =
            PMF.uniformOfFintype (Matrix (Fin (P.ell sec)) (Fin (P.m sec)) (ZMod 2)) := by
          ext U₀
          rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
          simp only [PMF.uniformOfFintype_apply]
          rw [Finset.sum_eq_single (U₀ - K)]
          · simp
          · intro U _ hne
            rw [ite_eq_right]
            intro heq
            exact hne (eq_sub_of_add_eq heq.symm)
          · simp
        have hcomp :
            (PMF.uniformOfFintype (Matrix (Fin (P.ell sec)) (Fin (P.m sec)) (ZMod 2))).map
              (fun U ↦ matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec) (A, U + K)) =
            ((PMF.uniformOfFintype (Matrix (Fin (P.ell sec)) (Fin (P.m sec)) (ZMod 2))).map
              (· + K)).map
              (fun U ↦ matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec) (A, U)) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, hunif_shift]
      rwa [funext hlhs, funext hrhs] at hmapped
    exact (hbranch_unif b₀).trans (hbranch_unif b₁).symm
  · -- (4) Correct inversion on injective branches (`b sec ≠ bStar sec`, `6-LTDF.tex:115-129`)
    intro bStar b hne
    dsimp only [aboltdfConstruction] at bStar b hne
    refine Cslib.Crypto.negligible_of_eventually_le herr_geom ?_
    filter_upwards [P.hε_rate, P.hNoise_tail, P.htTilde_ge_sec] with sec hε_rate htail ht_sec
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    dsimp only [aboltdfConstruction]
    -- Whenever `∀ x, wt(E *ᵥ spfy(x)) ≤ γ * ell`, `inv` inverts `eval` on ALL `x` simultaneously!
    let P_A := denseSparseMatrixDist (r := P.rDim sec) (P.M sec)
    let P_S := PMF.uniformOfFintype (Matrix (Fin (P.ell sec)) (Fin (P.rDim sec)) (ZMod 2))
    let P_E := matBernoulliPMF (ZMod 2) (P.ell sec) (P.m sec) (P.ε sec) (P.hε0 sec) (P.hε1 sec)
    let goodE (E : Matrix (Fin (P.ell sec)) (Fin (P.m sec)) (ZMod 2)) : Prop :=
      ∀ x : Fin (P.t sec * P.sBlock sec) → ZMod 2,
        (hammingNorm (E *ᵥ sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) x) : ℝ) ≤
          P.γ * (P.ell sec : ℝ)
    have hinv_of_goodE : ∀ A S E, goodE E →
        let fk := matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
          (A, S * A + E + ltdfBranchMatrix P sec (bStar sec))
        let td := appendBitsEquiv (P.ell sec * P.rDim sec) (P.t sec * P.sBlock sec)
          (matBitsEquiv (P.ell sec) (P.rDim sec) S,
           vecBitsEquiv (P.t sec * P.sBlock sec) (bStar sec))
        ∀ x : Fin (P.t sec * P.sBlock sec) → ZMod 2,
          (aboltdfConstruction P).inv sec td (b sec)
            ((aboltdfConstruction P).eval sec fk (b sec) x) = x := by
      intro A S E hgood fk td x
      dsimp +zetaDelta only [aboltdfConstruction]
      simp only [Equiv.symm_apply_apply]
      set xTilde := sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) x
      set Δ := bStar sec - b sec
      have hΔ : Δ ≠ 0 := sub_ne_zero.mpr (hne sec).symm
      -- Simplify `(S * A + E + K_{b*}) - K_b` applied to `xTilde`, minus `S *ᵥ (A *ᵥ xTilde)`!
      have hyPrime_eq :
          (S * A + E + ltdfBranchMatrix P sec (bStar sec) - ltdfBranchMatrix P sec (b sec)) *ᵥ
            xTilde - S *ᵥ (A *ᵥ xTilde) =
          (frdMatrix (P.t sec * P.sBlock sec) Δ *ᵥ x) ᵥ* P.C_gen sec + E *ᵥ xTilde := by
        have hK_diff :
            ltdfBranchMatrix P sec (bStar sec) - ltdfBranchMatrix P sec (b sec) =
              (P.C_gen sec)ᵀ * frdMatrix (P.t sec * P.sBlock sec) Δ *
                gadgetMatrixInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) := by
          dsimp only [ltdfBranchMatrix, Δ]
          rw [frdMatrix_sub, Matrix.mul_sub, Matrix.sub_mul]
        have hmat :
            S * A + E + ltdfBranchMatrix P sec (bStar sec) - ltdfBranchMatrix P sec (b sec) =
              S * A + E + (ltdfBranchMatrix P sec (bStar sec) - ltdfBranchMatrix P sec (b sec)) :=
          add_sub_assoc _ _ _
        rw [hmat, hK_diff, Matrix.add_mulVec, Matrix.add_mulVec,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          gadgetMatrixInto_mulVec_sparsifyInto (P.hw sec) x,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
        abel
      rw [hyPrime_eq]
      have herr_wt : (hammingNorm (E *ᵥ xTilde) : ℝ) ≤ P.δ_C * (P.ell sec : ℝ) :=
        (hgood x).trans (mul_le_mul_of_nonneg_right P.hγ_le_δC (Nat.cast_nonneg _))
      have hdecoded :=
        (InformationTheory.isBoundedDistanceDecoder_iff _ _ _).mp
          (P.hDec sec).isBoundedDistanceDecoder
          (frdMatrix (P.t sec * P.sBlock sec) Δ *ᵥ x) (E *ᵥ xTilde) herr_wt
      rw [hdecoded, vecMulSolve_transpose_frdMatrix hΔ, Matrix.mulVec_mulVec,
        frdInv_mul_frdMatrix hΔ, Matrix.one_mulVec]
    -- Therefore `{p | ¬ ∀ x, inv ... = x}` under `gen` has probability at most `P_E {¬ goodE}`!
    let badPair : Set ((Fin (P.rDim sec * P.m sec + P.ell sec * P.m sec) → Bool) ×
        (Fin (P.ell sec * P.rDim sec + P.t sec * P.sBlock sec) → Bool)) :=
      {p | ¬ ∀ x : Fin (P.t sec * P.sBlock sec) → ZMod 2,
        (aboltdfConstruction P).inv sec p.2 (b sec)
          ((aboltdfConstruction P).eval sec p.1 (b sec) x) = x}
    have hprob_le :
        ((((denseSparseMatrixDist (r := P.rDim sec) (P.M sec)).bind fun A ↦
          (PMF.uniformOfFintype
            (Matrix (Fin (P.ell sec)) (Fin (P.rDim sec)) (ZMod 2))).bind fun S ↦
            (matBernoulliPMF (ZMod 2) (P.ell sec) (P.m sec) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
              fun E ↦
                (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
                  (A, S * A + E + ltdfBranchMatrix P sec (bStar sec)),
                 appendBitsEquiv (P.ell sec * P.rDim sec) (P.t sec * P.sBlock sec)
                  (matBitsEquiv (P.ell sec) (P.rDim sec) S,
                   vecBitsEquiv (P.t sec * P.sBlock sec) (bStar sec)))).toOuterMeasure
            badPair).toReal) ≤
          (P_E.toOuterMeasure {E | ¬ goodE E}).toReal := by
      have hgen_bind :
          (((denseSparseMatrixDist (r := P.rDim sec) (P.M sec)).bind fun A ↦
            (PMF.uniformOfFintype
              (Matrix (Fin (P.ell sec)) (Fin (P.rDim sec)) (ZMod 2))).bind fun S ↦
              (matBernoulliPMF (ZMod 2) (P.ell sec) (P.m sec) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
                fun E ↦
                  (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
                    (A, S * A + E + ltdfBranchMatrix P sec (bStar sec)),
                   appendBitsEquiv (P.ell sec * P.rDim sec) (P.t sec * P.sBlock sec)
                    (matBitsEquiv (P.ell sec) (P.rDim sec) S,
                     vecBitsEquiv (P.t sec * P.sBlock sec) (bStar sec)))).toOuterMeasure
              badPair) ≤
            P_E.toOuterMeasure {E | ¬ goodE E} := by
        rw [PMF.toOuterMeasure_bind_apply]
        have hAS : ∀ A S,
            ((P_E.map fun E ↦
              (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
                (A, S * A + E + ltdfBranchMatrix P sec (bStar sec)),
               appendBitsEquiv (P.ell sec * P.rDim sec) (P.t sec * P.sBlock sec)
                (matBitsEquiv (P.ell sec) (P.rDim sec) S,
                 vecBitsEquiv (P.t sec * P.sBlock sec) (bStar sec)))).toOuterMeasure badPair) ≤
            P_E.toOuterMeasure {E | ¬ goodE E} := by
          intro A S
          rw [PMF.toOuterMeasure_map_apply]
          exact measure_mono (μ := P_E.toOuterMeasure) fun E hbad hgood ↦
            hbad (hinv_of_goodE A S E hgood)
        calc
          (∑' A, P_A A * (P_S.bind fun S ↦ P_E.map _).toOuterMeasure badPair)
              ≤ ∑' A, P_A A * P_E.toOuterMeasure {E | ¬ goodE E} := by
                refine tsum_le_tsum fun A ↦ mul_le_mul_of_nonneg_left ?_ zero_le
                rw [PMF.toOuterMeasure_bind_apply]
                calc
                  (∑' S, P_S S * _)
                      ≤ ∑' S, P_S S * P_E.toOuterMeasure {E | ¬ goodE E} :=
                        tsum_le_tsum fun S ↦ mul_le_mul_of_nonneg_left (hAS A S) zero_le
                  _ = (∑' S, P_S S) * P_E.toOuterMeasure {E | ¬ goodE E} := ENNReal.tsum_mul_right
                  _ = P_E.toOuterMeasure {E | ¬ goodE E} := by rw [P_S.tsum_coe, one_mul]
          _ = (∑' A, P_A A) * P_E.toOuterMeasure {E | ¬ goodE E} := ENNReal.tsum_mul_right
          _ = P_E.toOuterMeasure {E | ¬ goodE E} := by rw [P_A.tsum_coe, one_mul]
      exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)) hgen_bind
    have hnoise := ltdf_noise_bound (ℓ := P.ell sec) (P.hw sec) (P.hε0 sec) (P.hε1 sec)
      P.hγ_pos.le P.hα_pos.le hε_rate
    have hprod_le :
        (2 : ℝ) ^ (P.t sec * P.sBlock sec) *
          Real.exp ((P.γ * (P.ell sec : ℝ) / (P.α + 1)) *
            (P.α - (1 + P.α) * Real.log (1 + P.α))) ≤
        ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
      calc
        (2 : ℝ) ^ (P.t sec * P.sBlock sec) *
            Real.exp ((P.γ * (P.ell sec : ℝ) / (P.α + 1)) *
              (P.α - (1 + P.α) * Real.log (1 + P.α)))
            ≤ (2 : ℝ) ^ (P.t sec * P.sBlock sec) *
                (2 : ℝ) ^ (-2 * ((P.t sec * P.sBlock sec : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (2 : ℝ) ^ (-((P.t sec * P.sBlock sec : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
        _ ≤ (2 : ℝ) ^ (-2 * (sec : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hcast : 2 * (sec : ℝ) ≤ ((P.t sec * P.sBlock sec : ℕ) : ℝ) := by
                exact_mod_cast ht_sec
              linarith
        _ = ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
              rw [show -2 * (sec : ℝ) = (-2 : ℝ) * (sec : ℕ) by ring,
                Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
              norm_num
    exact hprob_le.trans (hnoise.trans hprod_le)
  · -- (5) Lossiness on the lossy branch `bStar` (`6-LTDF.tex:132-144`)
    intro bStar
    dsimp only [aboltdfConstruction] at bStar
    obtain ⟨_, _, _, _, _, ⟨N_sp, hM_sparse⟩, _⟩ := P.hGood
    refine Cslib.Crypto.negligible_of_eventually_le herr_geom ?_
    filter_upwards [Filter.eventually_ge_atTop N_sp, P.hε_rate, P.hNoise_tail, P.htTilde_ge_sec,
      P.hLossy_bound] with sec hsec_sp hε_rate htail ht_sec hlossy
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    dsimp only [aboltdfConstruction]
    let P_T := PMF.uniformOfFintype (Matrix (Fin (P.rDim sec)) (Fin (P.nDim sec)) (ZMod 2))
    let P_S := PMF.uniformOfFintype (Matrix (Fin (P.ell sec)) (Fin (P.rDim sec)) (ZMod 2))
    let P_E := matBernoulliPMF (ZMod 2) (P.ell sec) (P.m sec) (P.ε sec) (P.hε0 sec) (P.hε1 sec)
    let goodE (E : Matrix (Fin (P.ell sec)) (Fin (P.m sec)) (ZMod 2)) : Prop :=
      ∀ x : Fin (P.t sec * P.sBlock sec) → ZMod 2,
        (hammingNorm (E *ᵥ sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) x) : ℝ) ≤
          P.γ * (P.ell sec : ℝ)
    -- Whenever `M_mat ∈ support` (so column-`k`-sparse) and `goodE E`, the range of `eval` at
    -- `bStar`
    -- is contained in `(hammingBallLe n (k * t) ×ˢ hammingBallLe ℓ ⌊γ * ℓ⌋₊).image ...`!
    have hrange_of_good : ∀ T M_mat S E, M_mat ∈ (P.M sec).support → goodE E →
        let fk := matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
          (T * M_mat, S * (T * M_mat) + E + ltdfBranchMatrix P sec (bStar sec))
        ((Finset.univ.image
          (fun x ↦ (aboltdfConstruction P).eval sec fk (bStar sec) x)).card : ℝ) ≤
          (2 : ℝ) ^ (((P.t sec * P.sBlock sec : ℕ) : ℝ) / P.Γ) := by
      intro T M_mat S E hM_supp hgood
      have hsp := hM_sparse sec hsec_sp M_mat hM_supp
      let mapPair : ((Fin (P.nDim sec) → ZMod 2) × (Fin (P.ell sec) → ZMod 2)) →
          (Fin (P.rDim sec + P.ell sec) → ZMod 2) := fun ue ↦
        appendZMod2Equiv (P.rDim sec) (P.ell sec) (T *ᵥ ue.1, S *ᵥ (T *ᵥ ue.1) + ue.2)
      let prodSet :=
        hammingBallLe (P.nDim sec) (P.k * P.t sec) ×ˢ
          hammingBallLe (P.ell sec) ⌊P.γ * (P.ell sec : ℝ)⌋₊
      have himg_sub :
          Finset.univ.image (fun x ↦ (aboltdfConstruction P).eval sec
            (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
              (T * M_mat, S * (T * M_mat) + E + ltdfBranchMatrix P sec (bStar sec)))
            (bStar sec) x) ⊆
          prodSet.image mapPair := by
        intro y hy
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
        dsimp only [aboltdfConstruction] at x ⊢
        set xTilde := sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) x
        refine Finset.mem_image.mpr ⟨(M_mat *ᵥ xTilde, E *ᵥ xTilde), ?_, ?_⟩
        · rw [Finset.mem_product, mem_hammingBallLe, mem_hammingBallLe]
          refine ⟨?_, ?_⟩
          · calc
              hammingNorm (M_mat *ᵥ xTilde)
                  ≤ P.k * hammingNorm xTilde := hsp.hammingNorm_mulVec_le xTilde
              _ = P.k * P.t sec := by
                  rw [show xTilde = sparsifyInto (P.m sec) (P.t sec) (P.sBlock sec) (P.hw sec) x
                    from rfl, hammingNorm_sparsifyInto (P.hw sec) x]
          · exact Nat.le_floor (hgood x)
        · dsimp only [mapPair, aboltdfConstruction]
          simp only [Equiv.symm_apply_apply, add_sub_cancel_right, Matrix.add_mulVec,
            Matrix.mulVec_mulVec]
      have hcard_nat :
          (Finset.univ.image (fun x ↦ (aboltdfConstruction P).eval sec
            (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
              (T * M_mat, S * (T * M_mat) + E + ltdfBranchMatrix P sec (bStar sec)))
            (bStar sec) x)).card ≤
          (hammingBallLe (P.nDim sec) (P.k * P.t sec)).card *
            (hammingBallLe (P.ell sec) ⌊P.γ * (P.ell sec : ℝ)⌋₊).card :=
        (Finset.card_le_card himg_sub).trans
          (Finset.card_image_le.trans_eq (Finset.card_product _ _))
      exact (show (_ : ℝ) ≤ _ by exact_mod_cast hcard_nat).trans hlossy
    let badLossy : Set ((Fin (P.rDim sec * P.m sec + P.ell sec * P.m sec) → Bool) ×
        (Fin (P.ell sec * P.rDim sec + P.t sec * P.sBlock sec) → Bool)) :=
      {p | ¬ ((Finset.univ.image
        (fun x : Fin (P.t sec * P.sBlock sec) → ZMod 2 ↦
          (aboltdfConstruction P).eval sec p.1 (bStar sec) x)).card : ℝ) ≤
          (2 : ℝ) ^ (((P.t sec * P.sBlock sec : ℕ) : ℝ) / P.Γ)}
    have hprob_le :
        ((((denseSparseMatrixDist (r := P.rDim sec) (P.M sec)).bind fun A ↦
          (PMF.uniformOfFintype
            (Matrix (Fin (P.ell sec)) (Fin (P.rDim sec)) (ZMod 2))).bind fun S ↦
            (matBernoulliPMF (ZMod 2) (P.ell sec) (P.m sec) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
              fun E ↦
                (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
                  (A, S * A + E + ltdfBranchMatrix P sec (bStar sec)),
                 appendBitsEquiv (P.ell sec * P.rDim sec) (P.t sec * P.sBlock sec)
                  (matBitsEquiv (P.ell sec) (P.rDim sec) S,
                   vecBitsEquiv (P.t sec * P.sBlock sec) (bStar sec)))).toOuterMeasure
            badLossy).toReal) ≤
          (P_E.toOuterMeasure {E | ¬ goodE E}).toReal := by
      have hgen_le :
          (((denseSparseMatrixDist (r := P.rDim sec) (P.M sec)).bind fun A ↦
            (PMF.uniformOfFintype
              (Matrix (Fin (P.ell sec)) (Fin (P.rDim sec)) (ZMod 2))).bind fun S ↦
              (matBernoulliPMF (ZMod 2) (P.ell sec) (P.m sec) (P.ε sec) (P.hε0 sec) (P.hε1 sec)).map
                fun E ↦
                  (matPairBitsEquiv (P.rDim sec) (P.m sec) (P.ell sec) (P.m sec)
                    (A, S * A + E + ltdfBranchMatrix P sec (bStar sec)),
                   appendBitsEquiv (P.ell sec * P.rDim sec) (P.t sec * P.sBlock sec)
                    (matBitsEquiv (P.ell sec) (P.rDim sec) S,
                     vecBitsEquiv (P.t sec * P.sBlock sec) (bStar sec)))).toOuterMeasure
              badLossy) ≤
            P_E.toOuterMeasure {E | ¬ goodE E} := by
        simp only [denseSparseMatrixDist_eq, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        rw [PMF.toOuterMeasure_bind_apply]
        calc
          (∑' T, P_T T * ((P.M sec).bind _).toOuterMeasure badLossy)
              ≤ ∑' T, P_T T * P_E.toOuterMeasure {E | ¬ goodE E} := by
                refine tsum_le_tsum fun T ↦ mul_le_mul_of_nonneg_left ?_ zero_le
                rw [PMF.toOuterMeasure_bind_apply]
                calc
                  (∑' M_mat, P.M sec M_mat * _)
                      ≤ ∑' M_mat, P.M sec M_mat * P_E.toOuterMeasure {E | ¬ goodE E} := by
                        refine tsum_le_tsum fun M_mat ↦ ?_
                        by_cases hsupp : M_mat ∈ (P.M sec).support
                        · refine mul_le_mul_of_nonneg_left ?_ zero_le
                          rw [PMF.toOuterMeasure_bind_apply]
                          calc
                            (∑' S, P_S S * _)
                                ≤ ∑' S, P_S S * P_E.toOuterMeasure {E | ¬ goodE E} := by
                                  refine tsum_le_tsum fun S ↦
                                    mul_le_mul_of_nonneg_left ?_ zero_le
                                  rw [PMF.toOuterMeasure_map_apply]
                                  exact measure_mono (μ := P_E.toOuterMeasure) fun E hbad hgood ↦
                                    hbad (hrange_of_good T M_mat S E hsupp hgood)
                            _ = (∑' S, P_S S) * P_E.toOuterMeasure {E | ¬ goodE E} :=
                                  ENNReal.tsum_mul_right
                            _ = P_E.toOuterMeasure {E | ¬ goodE E} := by rw [P_S.tsum_coe, one_mul]
                        · have hz : P.M sec M_mat = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
                          rw [hz, zero_mul]
                          exact zero_le
                  _ = (∑' M_mat, P.M sec M_mat) * P_E.toOuterMeasure {E | ¬ goodE E} :=
                        ENNReal.tsum_mul_right
                  _ = P_E.toOuterMeasure {E | ¬ goodE E} := by rw [(P.M sec).tsum_coe, one_mul]
          _ = (∑' T, P_T T) * P_E.toOuterMeasure {E | ¬ goodE E} := ENNReal.tsum_mul_right
          _ = P_E.toOuterMeasure {E | ¬ goodE E} := by rw [P_T.tsum_coe, one_mul]
      exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)) hgen_le
    have hnoise := ltdf_noise_bound (ℓ := P.ell sec) (P.hw sec) (P.hε0 sec) (P.hε1 sec)
      P.hγ_pos.le P.hα_pos.le hε_rate
    have hprod_le :
        (2 : ℝ) ^ (P.t sec * P.sBlock sec) *
          Real.exp ((P.γ * (P.ell sec : ℝ) / (P.α + 1)) *
            (P.α - (1 + P.α) * Real.log (1 + P.α))) ≤
        ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
      calc
        (2 : ℝ) ^ (P.t sec * P.sBlock sec) *
            Real.exp ((P.γ * (P.ell sec : ℝ) / (P.α + 1)) *
              (P.α - (1 + P.α) * Real.log (1 + P.α)))
            ≤ (2 : ℝ) ^ (P.t sec * P.sBlock sec) *
                (2 : ℝ) ^ (-2 * ((P.t sec * P.sBlock sec : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (2 : ℝ) ^ (-((P.t sec * P.sBlock sec : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
        _ ≤ (2 : ℝ) ^ (-2 * (sec : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hcast : 2 * (sec : ℝ) ≤ ((P.t sec * P.sBlock sec : ℕ) : ℝ) := by
                exact_mod_cast ht_sec
              linarith
        _ = ((1 / 4 : ℝ≥0) ^ sec : ℝ) := by
              rw [show -2 * (sec : ℝ) = (-2 : ℝ) * (sec : ℕ) by ring,
                Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
              norm_num
    exact hprob_le.trans (hnoise.trans hprod_le)

/-! ### Theorem 1.2: Two-Branch LTDF Specialization (`1-intro.tex:77-81`, `6-LTDF.tex:31`) -/

/-- Embedding `Fin 2 ↪ (Fin L → ZMod 2)` for $L \ge 1$ (`0 ↦ 0`, `1 ↦ e₀`). -/
def finTwoBranchEmb {L : ℕ} (hL : 1 ≤ L) (b : Fin 2) : Fin L → ZMod 2 :=
  if b = 0 then 0 else Pi.single ⟨0, hL⟩ 1

theorem finTwoBranchEmb_injective {L : ℕ} (hL : 1 ≤ L) :
    Function.Injective (finTwoBranchEmb hL) := by
  intro b₁ b₂ heq
  by_cases h1 : b₁ = 0 <;> by_cases h2 : b₂ = 0
  · rw [h1, h2]
  · exfalso
    have h0 := congrFun heq ⟨0, hL⟩
    simp [finTwoBranchEmb, h1, h2] at h0
  · exfalso
    have h0 := congrFun heq ⟨0, hL⟩
    simp [finTwoBranchEmb, h1, h2] at h0
  · fin_cases b₁ <;> fin_cases b₂ <;> simp_all

/-- Two-branch $\mathrm{LTDF}$ restriction (`6-LTDF.tex:31`) obtained from `aboltdfConstruction P`
by restricting branches to `Fin 2` via `finTwoBranchEmb`. -/
@[expose] noncomputable def ltdfFromABO (P : LTDFParams)
    (hpos : ∀ sec, 1 ≤ P.t sec * P.sBlock sec) : ABOLTDFFamily where
  inputLen := (aboltdfConstruction P).inputLen
  outputLen := (aboltdfConstruction P).outputLen
  fkLen := (aboltdfConstruction P).fkLen
  tdLen := (aboltdfConstruction P).tdLen
  branchType _ := Fin 2
  instFintypeBranch _ := inferInstance
  gen sec b := (aboltdfConstruction P).gen sec (finTwoBranchEmb (hpos sec) b)
  eval sec fk b x := (aboltdfConstruction P).eval sec fk (finTwoBranchEmb (hpos sec) b) x
  inv sec td b y := (aboltdfConstruction P).inv sec td (finTwoBranchEmb (hpos sec) b) y

/-- **Theorem 1.2 (`thm:ltdf-informal`, `1-intro.tex:77-81` & `6-LTDF.tex:31`)**: assuming
Dense-Sparse LPN, `ltdfFromABO P hpos` is a 2-branch lossy trapdoor function (`IsLTDF`) with
lossiness factor $\Gamma > 1$ (losing a constant fraction $1 - 1 / \Gamma > 0$ of the input length
in lossy mode). -/
theorem ltdfConstruction_isLTDF (P : LTDFParams)
    (hpos : ∀ sec, 1 ≤ P.t sec * P.sBlock sec)
    (hDSLPN : IsDSLPNPolyHard P.rDim P.nDim P.m P.M P.ε P.hε0 P.hε1) :
    IsLTDF (ltdfFromABO P hpos)
      (fun sec ↦ ((P.t sec * P.sBlock sec : ℕ) : ℝ) / P.Γ) := by
  obtain ⟨heval, hinv, hind, hcorr, hloss⟩ := aboltdfConstruction_isABOLTDF P hDSLPN
  refine ⟨fun _ ↦ ⟨Equiv.refl (Fin 2)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact heval (fun sec ↦ finTwoBranchEmb (hpos sec) (b sec))
  · intro b
    exact hinv (fun sec ↦ finTwoBranchEmb (hpos sec) (b sec))
  · intro b₀ b₁ hne
    exact hind
      (fun sec ↦ finTwoBranchEmb (hpos sec) (b₀ sec))
      (fun sec ↦ finTwoBranchEmb (hpos sec) (b₁ sec))
      (fun sec h ↦ hne sec (finTwoBranchEmb_injective (hpos sec) h))
  · intro bStar b hne
    exact hcorr
      (fun sec ↦ finTwoBranchEmb (hpos sec) (bStar sec))
      (fun sec ↦ finTwoBranchEmb (hpos sec) (b sec))
      (fun sec h ↦ hne sec (finTwoBranchEmb_injective (hpos sec) h))
  · intro bStar
    exact hloss (fun sec ↦ finTwoBranchEmb (hpos sec) (bStar sec))

end Papers.arxiv_2402_03633

end
