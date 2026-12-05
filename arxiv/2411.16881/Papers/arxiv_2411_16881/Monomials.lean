module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Axinn, Calvin Osborne, Kasso A.
   Okoudjou, Olivia Rigatti, Helen Shi, "Orthogonal Polynomials on Bubble-Diamond Fractals",
   arXiv:2411.16881v1, https://arxiv.org/abs/2411.16881. Copyright (c) 2025 Elena Axinn, Calvin
   Osborne, Kasso A. Okoudjou, Olivia Rigatti, Helen Shi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16881.MultiharmonicRecurrences
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Monomial Basis $\{P_{jk}\}$ and Monomial Inner Products on $K_b$

This module formalizes Section 4.1 of Axinn, Osborne, Okoudjou, Rigatti, and Shi
(`arXiv:2411.16881`):

- **Second Green's identity and normal derivatives of multiharmonic basis functions**
  (`gauss_green_symmetric`, `normalDerivQ1_greenOperator`, `normalDerivQ2_greenOperator`).
- **Monomial basis $\{P_{jk}\}$** (`monomialPoly`, Definition `def:mono`):
  constructed recursively so that $\Delta^m P_{jk}(q_1) = \delta_{mj}\delta_{k0}$ and
  $\partial_n \Delta^m P_{jk}(q_1) = \delta_{mj}\delta_{k1}$ for all $m \le j$.
- **Corner-cell scaling of monomials** (`monomialPoly_corner_scaling`,
  Proposition 4.2, Equation `\eqref{eq:monoscaling}` on cell $F_{b+1}$ fixing $q_1$).
- **Boundary parameters $\alpha_j, \beta_j, \eta_j, \gamma_j$ and recurrences**
  (`monoAlpha`, `monoBeta`, `monoEta`, `monoGamma`, `monoConst_recurrence`,
  Equation `\eqref{monoconst}` and Theorem 4.3).
- **Monomial $L^2(K_b, \mu)$ inner products** (`monomialPoly_inner`,
  Theorem 4.4, Equation `\eqref{innerforGS}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-! ### Normal Derivative Calculus and Second Green's Identity -/

theorem normalDerivQ1_add {b : ℕ} (hb : 1 ≤ b)
    {u₁ u₂ f₁ f₂ : BubbleDiamondFractal b → ℝ}
    (h₁ : HasWeakLaplacian b u₁ f₁) (h₂ : HasWeakLaplacian b u₂ f₂) :
    normalDerivQ1 b (u₁ + u₂) = normalDerivQ1 b u₁ + normalDerivQ1 b u₂ := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have h12 := hasWeakLaplacian_add hb h₁ h₂
  rw [normalDerivQ1_eq_pairing hb h12, normalDerivQ1_eq_pairing hb h₁,
    normalDerivQ1_eq_pairing hb h₂]
  have hf01 : HasFiniteEnergy b (restrictStar (harmonicBasis01 b)) :=
    (tentFunction_inEnergyDom hb 0 _).2
  have hres : restrictStar (u₁ + u₂) = restrictStar u₁ + restrictStar u₂ := rfl
  rw [hres, energyForm_symm, energyForm_add_right hb hf01 h₁.1.2 h₂.1.2,
    energyForm_symm b (restrictStar (harmonicBasis01 b)) _,
    energyForm_symm b (restrictStar (harmonicBasis01 b)) _]
  have hint1 : Integrable (fun p ↦ f₁ p * harmonicBasis01 b p) (selfSimilarMeasure b) :=
    (h₁.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun p ↦ f₂ p * harmonicBasis01 b p) (selfSimilarMeasure b) :=
    (h₂.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfn : (fun p ↦ (f₁ + f₂) p * harmonicBasis01 b p) =
      fun p ↦ f₁ p * harmonicBasis01 b p + f₂ p * harmonicBasis01 b p := by
    ext p; simp [add_mul]
  rw [hfn, integral_add hint1 hint2]
  ring

theorem normalDerivQ1_sub {b : ℕ} (hb : 1 ≤ b)
    {u₁ u₂ f₁ f₂ : BubbleDiamondFractal b → ℝ}
    (h₁ : HasWeakLaplacian b u₁ f₁) (h₂ : HasWeakLaplacian b u₂ f₂) :
    normalDerivQ1 b (u₁ - u₂) = normalDerivQ1 b u₁ - normalDerivQ1 b u₂ := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have h12 := hasWeakLaplacian_sub hb h₁ h₂
  rw [normalDerivQ1_eq_pairing hb h12, normalDerivQ1_eq_pairing hb h₁,
    normalDerivQ1_eq_pairing hb h₂]
  have hf01 : HasFiniteEnergy b (restrictStar (harmonicBasis01 b)) :=
    (tentFunction_inEnergyDom hb 0 _).2
  have hres : restrictStar (u₁ - u₂) = restrictStar u₁ - restrictStar u₂ := rfl
  rw [hres, energyForm_symm, energyForm_sub_right hb hf01 h₁.1.2 h₂.1.2,
    energyForm_symm b (restrictStar (harmonicBasis01 b)) _,
    energyForm_symm b (restrictStar (harmonicBasis01 b)) _]
  have hint1 : Integrable (fun p ↦ f₁ p * harmonicBasis01 b p) (selfSimilarMeasure b) :=
    (h₁.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun p ↦ f₂ p * harmonicBasis01 b p) (selfSimilarMeasure b) :=
    (h₂.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfn : (fun p ↦ (f₁ - f₂) p * harmonicBasis01 b p) =
      fun p ↦ f₁ p * harmonicBasis01 b p - f₂ p * harmonicBasis01 b p := by
    ext p; simp [sub_mul]
  rw [hfn, integral_sub hint1 hint2]
  ring

theorem normalDerivQ1_smul {b : ℕ} (hb : 1 ≤ b) (c : ℝ)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) :
    normalDerivQ1 b (c • u) = c * normalDerivQ1 b u := by
  have hc := hasWeakLaplacian_smul hb c hu
  rw [normalDerivQ1_eq_pairing hb hc, normalDerivQ1_eq_pairing hb hu]
  have hf01 : HasFiniteEnergy b (restrictStar (harmonicBasis01 b)) :=
    (tentFunction_inEnergyDom hb 0 _).2
  have hres : restrictStar (c • u) = c • restrictStar u := rfl
  rw [hres, energyForm_symm, energyForm_smul_right hb c hf01 hu.1.2,
    energyForm_symm b (restrictStar (harmonicBasis01 b)) _]
  have hfn : (fun p ↦ (c • f) p * harmonicBasis01 b p) =
      fun p ↦ c * (f p * harmonicBasis01 b p) := by
    ext p; simp [mul_assoc]
  rw [hfn, integral_const_mul]
  ring

theorem normalDerivQ2_add {b : ℕ} (hb : 1 ≤ b)
    {u₁ u₂ f₁ f₂ : BubbleDiamondFractal b → ℝ}
    (h₁ : HasWeakLaplacian b u₁ f₁) (h₂ : HasWeakLaplacian b u₂ f₂) :
    normalDerivQ2 b (u₁ + u₂) = normalDerivQ2 b u₁ + normalDerivQ2 b u₂ := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have h12 := hasWeakLaplacian_add hb h₁ h₂
  rw [normalDerivQ2_eq_pairing hb h12, normalDerivQ2_eq_pairing hb h₁,
    normalDerivQ2_eq_pairing hb h₂]
  have hf02 : HasFiniteEnergy b (restrictStar (harmonicBasis02 b)) :=
    (tentFunction_inEnergyDom hb 0 _).2
  have hres : restrictStar (u₁ + u₂) = restrictStar u₁ + restrictStar u₂ := rfl
  rw [hres, energyForm_symm, energyForm_add_right hb hf02 h₁.1.2 h₂.1.2,
    energyForm_symm b (restrictStar (harmonicBasis02 b)) _,
    energyForm_symm b (restrictStar (harmonicBasis02 b)) _]
  have hint1 : Integrable (fun p ↦ f₁ p * harmonicBasis02 b p) (selfSimilarMeasure b) :=
    (h₁.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun p ↦ f₂ p * harmonicBasis02 b p) (selfSimilarMeasure b) :=
    (h₂.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfn : (fun p ↦ (f₁ + f₂) p * harmonicBasis02 b p) =
      fun p ↦ f₁ p * harmonicBasis02 b p + f₂ p * harmonicBasis02 b p := by
    ext p; simp [add_mul]
  rw [hfn, integral_add hint1 hint2]
  ring

theorem normalDerivQ2_smul {b : ℕ} (hb : 1 ≤ b) (c : ℝ)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) :
    normalDerivQ2 b (c • u) = c * normalDerivQ2 b u := by
  have hc := hasWeakLaplacian_smul hb c hu
  rw [normalDerivQ2_eq_pairing hb hc, normalDerivQ2_eq_pairing hb hu]
  have hf02 : HasFiniteEnergy b (restrictStar (harmonicBasis02 b)) :=
    (tentFunction_inEnergyDom hb 0 _).2
  have hres : restrictStar (c • u) = c • restrictStar u := rfl
  rw [hres, energyForm_symm, energyForm_smul_right hb c hf02 hu.1.2,
    energyForm_symm b (restrictStar (harmonicBasis02 b)) _]
  have hfn : (fun p ↦ (c • f) p * harmonicBasis02 b p) =
      fun p ↦ c * (f p * harmonicBasis02 b p) := by
    ext p; simp [mul_assoc]
  rw [hfn, integral_const_mul]
  ring

/-- Second Green's identity on $K_b$: for $u, v \in \mathrm{dom}\,\Delta$ with
$\Delta u = f_u$ and $\Delta v = f_v$,
$$\int_{K_b} (u \Delta v - v \Delta u)\,d\mu =
  \bigl(u(q_1)\partial_n v(q_1) - v(q_1)\partial_n u(q_1)\bigr) +
  \bigl(u(q_2)\partial_n v(q_2) - v(q_2)\partial_n u(q_2)\bigr).$$ -/
theorem gauss_green_symmetric {b : ℕ} (hb : 1 ≤ b)
    {u fu v fv : BubbleDiamondFractal b → ℝ}
    (hu : HasWeakLaplacian b u fu) (hv : HasWeakLaplacian b v fv) :
    ∫ p, (u p * fv p - v p * fu p) ∂(selfSimilarMeasure b) =
      (u (q1Fractal b) * normalDerivQ1 b v - v (q1Fractal b) * normalDerivQ1 b u) +
      (u (q2Fractal b) * normalDerivQ2 b v - v (q2Fractal b) * normalDerivQ2 b u) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hgg1 := gauss_green hb hv hu.1
  have hgg2 := gauss_green hb hu hv.1
  rw [energyForm_symm] at hgg1
  have hint1 : Integrable (fun p ↦ fv p * u p) (selfSimilarMeasure b) :=
    (hv.2.1.mul hu.1.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun p ↦ fu p * v p) (selfSimilarMeasure b) :=
    (hu.2.1.mul hv.1.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn : (fun p ↦ u p * fv p - v p * fu p) = fun p ↦ fv p * u p - fu p * v p := by
    ext p; ring
  rw [hfn, integral_sub hint1 hint2]
  linarith [hgg1, hgg2]

theorem normalDerivQ1_harmonicBasis01 {b : ℕ} (hb : 1 ≤ b) :
    normalDerivQ1 b (harmonicBasis01 b) = 1 := by
  rw [normalDerivQ1_eq_pairing hb (hasWeakLaplacian_harmonicBasis01 hb), harmonicBasis01_def,
    restrictStar_tentFunction hb 0 _, energyForm_harmonicExtStar hb 0 _
    (graphEnergy_harmonicExtStar hb 0 _).1, energyFormLevel_eq_sum]
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Nat.cast_zero, neg_zero,
    zpow_zero, renormConst_def, one_mul]
  simp_rw [bdSrc_zero, bdDst_zero]
  simp only [Finset.sum_const, Finset.card_univ, card_bdEdge, pow_zero, one_nsmul, ↓reduceIte,
    (q1Vertex_ne_q2Vertex b 0).symm, sub_zero, one_mul, Function.comp_apply,
    toVertexStar_q1Vertex, toVertexStar_q2Vertex]
  exact sub_eq_iff_eq_add.mpr (by
    have h1 := harmonicExtStar_toVertexStar b 0 (fun y ↦ if y = q1Vertex b 0 then 1 else 0)
      (q1Vertex b 0)
    have h2 := harmonicExtStar_toVertexStar b 0 (fun y ↦ if y = q1Vertex b 0 then 1 else 0)
      (q2Vertex b 0)
    simp only [toVertexStar_q1Vertex, toVertexStar_q2Vertex, ↓reduceIte,
      (q1Vertex_ne_q2Vertex b 0).symm] at h1 h2
    linarith)

theorem normalDerivQ1_harmonicBasis02 {b : ℕ} (hb : 1 ≤ b) :
    normalDerivQ1 b (harmonicBasis02 b) = -1 := by
  rw [normalDerivQ1_eq_pairing hb (hasWeakLaplacian_harmonicBasis02 hb),
    harmonicBasis02_def, harmonicBasis01_def,
    restrictStar_tentFunction hb 0 _, restrictStar_tentFunction hb 0 _,
    energyForm_harmonicExtStar hb 0 _ (graphEnergy_harmonicExtStar hb 0 _).1,
    energyFormLevel_eq_sum]
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Nat.cast_zero, neg_zero,
    zpow_zero, renormConst_def, one_mul]
  simp_rw [bdSrc_zero, bdDst_zero]
  simp only [Finset.sum_const, Finset.card_univ, card_bdEdge, pow_zero, one_nsmul, ↓reduceIte,
    q1Vertex_ne_q2Vertex b 0, zero_sub, neg_one_mul, Function.comp_apply,
    toVertexStar_q1Vertex, toVertexStar_q2Vertex]
  have h1 := harmonicExtStar_toVertexStar b 0 (fun y ↦ if y = q1Vertex b 0 then 1 else 0)
    (q1Vertex b 0)
  have h2 := harmonicExtStar_toVertexStar b 0 (fun y ↦ if y = q1Vertex b 0 then 1 else 0)
    (q2Vertex b 0)
  simp only [toVertexStar_q1Vertex, toVertexStar_q2Vertex, ↓reduceIte,
    (q1Vertex_ne_q2Vertex b 0).symm] at h1 h2
  linarith

theorem normalDerivQ2_harmonicBasis01 {b : ℕ} (hb : 1 ≤ b) :
    normalDerivQ2 b (harmonicBasis01 b) = -1 := by
  rw [normalDerivQ2_eq_pairing hb (hasWeakLaplacian_harmonicBasis01 hb),
    harmonicBasis01_def, harmonicBasis02_def,
    restrictStar_tentFunction hb 0 _, restrictStar_tentFunction hb 0 _,
    energyForm_harmonicExtStar hb 0 _ (graphEnergy_harmonicExtStar hb 0 _).1,
    energyFormLevel_eq_sum]
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Nat.cast_zero, neg_zero,
    zpow_zero, renormConst_def, one_mul]
  simp_rw [bdSrc_zero, bdDst_zero]
  simp only [Finset.sum_const, Finset.card_univ, card_bdEdge, pow_zero, one_nsmul, ↓reduceIte,
    (q1Vertex_ne_q2Vertex b 0).symm, sub_zero, one_mul, Function.comp_apply,
    toVertexStar_q1Vertex, toVertexStar_q2Vertex]
  have h1 := harmonicExtStar_toVertexStar b 0 (fun y ↦ if y = q2Vertex b 0 then 1 else 0)
    (q1Vertex b 0)
  have h2 := harmonicExtStar_toVertexStar b 0 (fun y ↦ if y = q2Vertex b 0 then 1 else 0)
    (q2Vertex b 0)
  simp only [toVertexStar_q1Vertex, toVertexStar_q2Vertex, ↓reduceIte,
    q1Vertex_ne_q2Vertex b 0] at h1 h2
  linarith

theorem normalDerivQ2_harmonicBasis02 {b : ℕ} (hb : 1 ≤ b) :
    normalDerivQ2 b (harmonicBasis02 b) = 1 := by
  rw [normalDerivQ2_eq_pairing hb (hasWeakLaplacian_harmonicBasis02 hb), harmonicBasis02_def,
    restrictStar_tentFunction hb 0 _, energyForm_harmonicExtStar hb 0 _
    (graphEnergy_harmonicExtStar hb 0 _).1, energyFormLevel_eq_sum]
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, Nat.cast_zero, neg_zero,
    zpow_zero, renormConst_def, one_mul]
  simp_rw [bdSrc_zero, bdDst_zero]
  simp only [Finset.sum_const, Finset.card_univ, card_bdEdge, pow_zero, one_nsmul, ↓reduceIte,
    q1Vertex_ne_q2Vertex b 0, zero_sub, neg_one_mul, Function.comp_apply,
    toVertexStar_q1Vertex, toVertexStar_q2Vertex]
  have h1 := harmonicExtStar_toVertexStar b 0 (fun y ↦ if y = q2Vertex b 0 then 1 else 0)
    (q1Vertex b 0)
  have h2 := harmonicExtStar_toVertexStar b 0 (fun y ↦ if y = q2Vertex b 0 then 1 else 0)
    (q2Vertex b 0)
  simp only [toVertexStar_q1Vertex, toVertexStar_q2Vertex, ↓reduceIte,
    q1Vertex_ne_q2Vertex b 0] at h1 h2
  linarith

theorem normalDerivQ1_greenOperator {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) :
    normalDerivQ1 b (greenOperator b f) =
      ∫ p, f p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b) := by
  have hg := (dirichlet_solver hb hf).1
  rw [normalDerivQ1_eq_pairing hb hg]
  have hharm := (hasWeakLaplacian_harmonicBasis01 hb).2.2 (greenOperator b f) hg.1
    (greenOperator_q1 hb f) (greenOperator_q2 hb f)
  rw [energyForm_symm] at hharm
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at hharm
  rw [multiharmonicBasis_zero_zero]
  linarith

theorem normalDerivQ2_greenOperator {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) :
    normalDerivQ2 b (greenOperator b f) =
      ∫ p, f p * multiharmonicBasis b 0 1 p ∂(selfSimilarMeasure b) := by
  have hg := (dirichlet_solver hb hf).1
  rw [normalDerivQ2_eq_pairing hb hg]
  have hharm := (hasWeakLaplacian_harmonicBasis02 hb).2.2 (greenOperator b f) hg.1
    (greenOperator_q1 hb f) (greenOperator_q2 hb f)
  rw [energyForm_symm] at hharm
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at hharm
  rw [multiharmonicBasis_zero_one]
  linarith

/-! ### Monomial Basis $\{P_{jk}\}$ (`Definition def:mono`) -/

/-- Monomial basis functions $P_{jk} \in \mathcal{H}_j$ on $K_b$ ($j \ge 0$,
$k \in \mathrm{Fin}\,2$, Definition `def:mono`), constructed recursively by
$P_{00} = f_{00} + f_{01} = 1$, $P_{01} = -f_{01}$, and
$P_{(j+1)k} = G_{\mathrm{op}}(P_{jk}) + \langle P_{jk}, f_{00}\rangle f_{01}$
so that $\Delta^m P_{jk}(q_1) = \delta_{mj}\delta_{k0}$ and
$\partial_n \Delta^m P_{jk}(q_1) = \delta_{mj}\delta_{k1}$ for all $m \le j$. -/
def monomialPoly (b : ℕ) : ℕ → Fin 2 → BubbleDiamondFractal b → ℝ
  | 0, ⟨0, _⟩ => multiharmonicBasis b 0 0 + multiharmonicBasis b 0 1
  | 0, ⟨1, _⟩ => -multiharmonicBasis b 0 1
  | j + 1, k =>
      greenOperator b (monomialPoly b j k) +
        (∫ p, monomialPoly b j k p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b)) •
          multiharmonicBasis b 0 1

theorem monomialPoly_zero_zero (b : ℕ) :
    monomialPoly b 0 0 = multiharmonicBasis b 0 0 + multiharmonicBasis b 0 1 :=
  rfl

theorem monomialPoly_zero_one (b : ℕ) :
    monomialPoly b 0 1 = -multiharmonicBasis b 0 1 :=
  rfl

theorem monomialPoly_succ (b j : ℕ) (k : Fin 2) :
    monomialPoly b (j + 1) k =
      greenOperator b (monomialPoly b j k) +
        (∫ p, monomialPoly b j k p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b)) •
          multiharmonicBasis b 0 1 :=
  rfl

theorem continuous_monomialPoly {b : ℕ} (hb : 1 ≤ b) :
    (j : ℕ) → (k : Fin 2) → Continuous (monomialPoly b j k)
  | 0, ⟨0, _⟩ =>
      (continuous_multiharmonicBasis hb 0 0).add (continuous_multiharmonicBasis hb 0 1)
  | 0, ⟨1, _⟩ => (continuous_multiharmonicBasis hb 0 1).neg
  | j + 1, k =>
      (continuous_greenOperator hb (continuous_monomialPoly hb j k)).add
        ((continuous_multiharmonicBasis hb 0 1).const_smul _)

theorem hasWeakLaplacian_monomialPoly_zero {b : ℕ} (hb : 1 ≤ b) :
    (k : Fin 2) → HasWeakLaplacian b (monomialPoly b 0 k) 0
  | ⟨0, _⟩ => by
      simpa [monomialPoly] using hasWeakLaplacian_add hb
        (hasWeakLaplacian_multiharmonicBasis_zero hb 0)
        (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
  | ⟨1, _⟩ => by
      have hneg := hasWeakLaplacian_smul hb (-1 : ℝ)
        (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
      convert hneg using 1 <;> ext p <;> simp [monomialPoly]

theorem hasWeakLaplacian_monomialPoly_succ {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    HasWeakLaplacian b (monomialPoly b (j + 1) k) (monomialPoly b j k) := by
  have hg := (dirichlet_solver hb (continuous_monomialPoly hb j k)).1
  have hf01 := hasWeakLaplacian_smul hb
    (∫ p, monomialPoly b j k p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b))
    (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
  have hsum := hasWeakLaplacian_add hb hg hf01
  simpa [monomialPoly] using hsum

theorem hasIteratedWeakLaplacian_monomialPoly_le {b : ℕ} (hb : 1 ≤ b) :
    (m j : ℕ) → (hm : m ≤ j) → (k : Fin 2) →
      HasIteratedWeakLaplacian b m (monomialPoly b j k) (monomialPoly b (j - m) k)
  | 0, j, _, k => ⟨continuous_monomialPoly hb j k, by simp⟩
  | m + 1, 0, hm, _ => by omega
  | m + 1, j + 1, hm, k => by
      have hm' : m ≤ j := by omega
      refine ⟨monomialPoly b j k, hasWeakLaplacian_monomialPoly_succ hb j k, ?_⟩
      simpa [Nat.succ_sub_succ] using hasIteratedWeakLaplacian_monomialPoly_le hb m j hm' k

private theorem hasIteratedWeakLaplacian_monomialPoly_succ {b : ℕ} (hb : 1 ≤ b) :
    (j : ℕ) → (k : Fin 2) → HasIteratedWeakLaplacian b (j + 1) (monomialPoly b j k) 0
  | 0, k => ⟨0, hasWeakLaplacian_monomialPoly_zero hb k, continuous_const, rfl⟩
  | j + 1, k =>
      ⟨monomialPoly b j k, hasWeakLaplacian_monomialPoly_succ hb j k,
        hasIteratedWeakLaplacian_monomialPoly_succ hb j k⟩

theorem monomialPoly_inMultiharmonicSpace {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    InMultiharmonicSpace b j (monomialPoly b j k) :=
  hasIteratedWeakLaplacian_monomialPoly_succ hb j k

theorem monomialPoly_zero_q1 {b : ℕ} (hb : 1 ≤ b) (k : Fin 2) :
    monomialPoly b 0 k (q1Fractal b) = if k = 0 then 1 else 0 := by
  fin_cases k <;>
    simp [monomialPoly, multiharmonicBasis_zero_q1 hb]

theorem monomialPoly_succ_q1 {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    monomialPoly b (j + 1) k (q1Fractal b) = 0 := by
  simp [monomialPoly, greenOperator_q1 hb, multiharmonicBasis_zero_q1 hb]

theorem normalDerivQ1_monomialPoly_zero {b : ℕ} (hb : 1 ≤ b) (k : Fin 2) :
    normalDerivQ1 b (monomialPoly b 0 k) = if k = 1 then 1 else 0 := by
  fin_cases k
  · dsimp only
    have hsum := normalDerivQ1_add hb
      (hasWeakLaplacian_multiharmonicBasis_zero hb 0)
      (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
    change normalDerivQ1 b (monomialPoly b 0 ⟨0, by omega⟩) = _ at hsum
    rw [hsum]
    change normalDerivQ1 b (harmonicBasis01 b) + normalDerivQ1 b (harmonicBasis02 b) = _
    rw [normalDerivQ1_harmonicBasis01 hb, normalDerivQ1_harmonicBasis02 hb]
    norm_num
  · dsimp only
    have hsm := normalDerivQ1_smul hb (-1 : ℝ)
      (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
    have heq : (-1 : ℝ) • multiharmonicBasis b 0 1 = monomialPoly b 0 ⟨1, by omega⟩ := by
      ext p; simp [monomialPoly]
    rw [heq] at hsm
    rw [hsm]
    change -1 * normalDerivQ1 b (harmonicBasis02 b) = _
    rw [normalDerivQ1_harmonicBasis02 hb]
    norm_num

theorem normalDerivQ1_monomialPoly_succ {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    normalDerivQ1 b (monomialPoly b (j + 1) k) = 0 := by
  set c : ℝ := ∫ p, monomialPoly b j k p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b)
  have hg := (dirichlet_solver hb (continuous_monomialPoly hb j k)).1
  have hf01 := normalDerivQ1_smul hb c (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
  have hsum := normalDerivQ1_add hb hg
    (hasWeakLaplacian_smul hb c (hasWeakLaplacian_multiharmonicBasis_zero hb 1))
  change normalDerivQ1 b (monomialPoly b (j + 1) k) = _ at hsum
  rw [hsum, normalDerivQ1_greenOperator hb (continuous_monomialPoly hb j k), hf01]
  change c + c * normalDerivQ1 b (harmonicBasis02 b) = 0
  rw [normalDerivQ1_harmonicBasis02 hb]
  ring

/-- Boundary delta conditions at $q_1$ for the monomials $P_{jk}$ (Definition `def:mono`):
$\Delta^m P_{jk}(q_1) = \delta_{mj}\delta_{k0}$ and
$\partial_n \Delta^m P_{jk}(q_1) = \delta_{mj}\delta_{k1}$ for all $m \le j$. -/
theorem monomialPoly_boundary_delta {b : ℕ} (hb : 1 ≤ b)
    (m j : ℕ) (hm : m ≤ j) (k : Fin 2) :
    iteratedWeakLaplacian b m (monomialPoly b j k) (q1Fractal b) =
      (if j = m then 1 else 0) * (if k = 0 then 1 else 0) ∧
    normalDerivQ1 b (iteratedWeakLaplacian b m (monomialPoly b j k)) =
      (if j = m then 1 else 0) * (if k = 1 then 1 else 0) := by
  rw [(hasIteratedWeakLaplacian_monomialPoly_le hb m j hm k).eq_iteratedWeakLaplacian hb m]
  by_cases hjm : j = m
  · subst hjm
    rw [Nat.sub_self]
    simp [monomialPoly_zero_q1 hb, normalDerivQ1_monomialPoly_zero hb]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - m ≠ 0)
    rw [hd]
    simp [hjm, monomialPoly_succ_q1 hb, normalDerivQ1_monomialPoly_succ hb]

/-- Uniqueness in $\mathcal{H}_j$ from Cauchy data at $q_1$: if $f \in \mathcal{H}_j$ has
$\Delta^m f(q_1) = 0$ and $\partial_n \Delta^m f(q_1) = 0$ for all $m \le j$, then $f = 0$. -/
theorem monomialPoly_unique {b : ℕ} (hb : 1 ≤ b) :
    (j : ℕ) → {f : BubbleDiamondFractal b → ℝ} → InMultiharmonicSpace b j f →
      (∀ m ≤ j, iteratedWeakLaplacian b m f (q1Fractal b) = 0 ∧
        normalDerivQ1 b (iteratedWeakLaplacian b m f) = 0) → f = 0
  | 0, f, hf, hdata => by
      rcases hf with ⟨g, hg, _, rfl⟩
      obtain ⟨hq1, hnq1⟩ := hdata 0 le_rfl
      change f (q1Fractal b) = 0 at hq1
      change normalDerivQ1 b f = 0 at hnq1
      let h : BubbleDiamondFractal b → ℝ := f - f (q2Fractal b) • harmonicBasis02 b
      have hh_lap : HasWeakLaplacian b h 0 := by
        have h0 := hasWeakLaplacian_smul hb (f (q2Fractal b))
          (hasWeakLaplacian_harmonicBasis02 hb)
        simpa [h] using hasWeakLaplacian_sub hb hg h0
      have hh_q1 : h (q1Fractal b) = 0 := by
        dsimp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hf02 : harmonicBasis02 b (q1Fractal b) = 0 :=
          tentFunction_q1Fractal_eq_zero hb 0 (q1Vertex_ne_q2Vertex b 0).symm
        rw [hq1, hf02, mul_zero, sub_zero]
      have hh_q2 : h (q2Fractal b) = 0 := by
        dsimp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hf02 : harmonicBasis02 b (q2Fractal b) = 1 := by
          rw [harmonicBasis02_def, q2Fractal_def, ← toVertexStar_q2Vertex b 0,
            tentFunction_toVertexStar hb]
          simp
        rw [hf02, mul_one, sub_self]
      have hh_zero : h = 0 :=
        dirichlet_unique hb hh_lap (hasWeakLaplacian_zero hb 0) hh_q1 hh_q2
      have hfq2 : f (q2Fractal b) = 0 := by
        have hnq1' := normalDerivQ1_sub hb hg
          (hasWeakLaplacian_smul hb (f (q2Fractal b)) (hasWeakLaplacian_harmonicBasis02 hb))
        change normalDerivQ1 b h = _ at hnq1'
        have h0 : (0 : BubbleDiamondFractal b → ℝ) = (0 : ℝ) • harmonicBasis01 b := by
          ext p; simp
        rw [hh_zero, h0, normalDerivQ1_smul hb 0 (hasWeakLaplacian_harmonicBasis01 hb),
          normalDerivQ1_smul hb _ (hasWeakLaplacian_harmonicBasis02 hb),
          normalDerivQ1_harmonicBasis02 hb, hnq1] at hnq1'
        linarith
      ext p
      have hp := congrFun hh_zero p
      simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfq2, zero_mul, sub_zero,
        Pi.zero_apply] at hp
      exact hp
  | j + 1, f, hf, hdata => by
      rcases hf with ⟨g, hg, hgm⟩
      have hlap_eq : weakLaplacian b f = g := hg.eq_weakLaplacian hb
      have hg_zero : g = 0 := by
        refine monomialPoly_unique hb j hgm fun m hm ↦ ?_
        have h1 := hdata (m + 1) (Nat.succ_le_succ hm)
        simpa [iteratedWeakLaplacian_succ, hlap_eq] using h1
      rw [hg_zero] at hg
      refine monomialPoly_unique hb 0 ⟨0, hg, continuous_const, rfl⟩ fun m hm ↦ ?_
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      exact hdata 0 (Nat.zero_le _)

/-! ### Corner-Cell Scaling of Monomials (`Proposition 4.2`, `Equation \eqref{eq:monoscaling}`) -/

private theorem normalDerivQ1_cornerCell {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) :
    normalDerivQ1 b (fun z ↦ u (fractalCellMap b ⟨b, by omega⟩ z)) =
      renormConst b * normalDerivQ1 b u := by
  have hr_pos : 0 < renormConst b := renormConst_pos hb
  have hcell := hasWeakLaplacian_cellMap hb hu ⟨b, by omega⟩
  have ht1 : Tendsto
      (normalDerivSeqQ1 b (fun z ↦ u (fractalCellMap b ⟨b, by omega⟩ z)))
      atTop
      (𝓝 (normalDerivQ1 b (fun z ↦ u (fractalCellMap b ⟨b, by omega⟩ z)))) := by
    have h := tendsto_normalDerivSeqQ1 hb hcell
    rw [← normalDerivQ1_eq_pairing hb hcell] at h
    exact h
  have ht2 := (tendsto_const_nhds (x := renormConst b)).mul
    ((tendsto_normalDerivSeqQ1 hb hu).comp (tendsto_add_atTop_nat 1))
  rw [← normalDerivQ1_eq_pairing hb hu] at ht2
  dsimp only [Function.comp_apply] at ht2
  have hseq : ∀ m : ℕ, normalDerivSeqQ1 b (fun z ↦ u (fractalCellMap b ⟨b, by omega⟩ z)) m =
      renormConst b * normalDerivSeqQ1 b u (m + 1) := by
    intro m
    rw [normalDerivSeqQ1_def, normalDerivSeqQ1_def]
    have hq1 : fractalCellMap b ⟨b, by omega⟩ (q1Fractal b) = q1Fractal b := by
      change fractalCellMap b ⟨b, by omega⟩
        ((toVertexStar b 0 (q1Vertex b 0) : BDVertexStar b) : BubbleDiamondFractal b) =
        ((toVertexStar b 0 (q1Vertex b 0) : BDVertexStar b) : BubbleDiamondFractal b)
      rw [fractalCellMap_coe hb, cellMapStar_toVertexStar, cellMap_left_q1, toVertexStar_q1Vertex]
      rfl
    have hrep : fractalCellMap b ⟨b, by omega⟩
        (wordMap b (List.replicate m ⟨b, by omega⟩) (q2Fractal b)) =
        wordMap b (List.replicate (m + 1) ⟨b, by omega⟩) (q2Fractal b) := by
      rw [fractalCellMap_def, List.replicate_succ]
      rfl
    rw [hq1, hrep, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
    field_simp [hr_pos.ne']
  exact tendsto_nhds_unique ht1 (ht2.congr fun m ↦ (hseq m).symm)

private theorem hasIteratedWeakLaplacian_step {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) → {u g f : BubbleDiamondFractal b → ℝ} →
      HasIteratedWeakLaplacian b m u g → HasWeakLaplacian b g f →
      HasIteratedWeakLaplacian b (m + 1) u f
  | 0, _, _, _, ⟨_, rfl⟩, hgf => ⟨_, hgf, hgf.2.1, rfl⟩
  | m + 1, _, _, _, ⟨g', hug', hgm⟩, hgf =>
      ⟨g', hug', hasIteratedWeakLaplacian_step hb m hgm hgf⟩

/-- **Proposition 4.2** (`Equation \eqref{eq:monoscaling}`): on the corner cell $F_{b+1}$
(`i = ⟨b, by omega⟩`) fixing $q_1$, the monomials satisfy
$$P_{j0} \circ F_{b+1} = \left(\frac{r}{b+2}\right)^j P_{j0}, \qquad
  P_{j1} \circ F_{b+1} = r \left(\frac{r}{b+2}\right)^j P_{j1}.$$ -/
theorem monomialPoly_corner_scaling {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (k : Fin 2) :
    (fun z ↦ monomialPoly b j k (fractalCellMap b ⟨b, by omega⟩ z)) =
      ((if k = 0 then 1 else renormConst b) * (laplacianScale b) ^ j) •
        monomialPoly b j k := by
  let c : ℝ := (if k = 0 then 1 else renormConst b) * (laplacianScale b) ^ j
  have hiter_le : ∀ m ≤ j, HasIteratedWeakLaplacian b m
      (fun z ↦ monomialPoly b j k (fractalCellMap b ⟨b, by omega⟩ z))
      ((laplacianScale b) ^ m •
        fun z ↦ monomialPoly b (j - m) k (fractalCellMap b ⟨b, by omega⟩ z)) := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨(continuous_monomialPoly hb j k).comp
          (fractalCellMap_lipschitz hb _).continuous, ?_⟩
        ext z; simp
    | succ m ih =>
        intro hm
        have hm' : m ≤ j := by omega
        have hsub1 : j - m = (j - (m + 1)) + 1 := by omega
        have hstep : HasWeakLaplacian b
            ((laplacianScale b) ^ m •
              fun z ↦ monomialPoly b (j - m) k (fractalCellMap b ⟨b, by omega⟩ z))
            ((laplacianScale b) ^ (m + 1) •
              fun z ↦ monomialPoly b (j - (m + 1)) k (fractalCellMap b ⟨b, by omega⟩ z)) := by
          rw [hsub1]
          have hcell := hasWeakLaplacian_cellMap hb
            (hasWeakLaplacian_monomialPoly_succ hb (j - (m + 1)) k) ⟨b, by omega⟩
          have hsm := hasWeakLaplacian_smul hb ((laplacianScale b) ^ m) hcell
          convert hsm using 1
          · rfl
          · ext z
            simp [pow_succ, laplacianScale_def, measureWeight_def]
            ring
        exact hasIteratedWeakLaplacian_step hb m (ih hm') hstep
  have hin : InMultiharmonicSpace b j
      ((fun z ↦ monomialPoly b j k (fractalCellMap b ⟨b, by omega⟩ z)) -
        c • monomialPoly b j k) := by
    refine inMultiharmonicSpace_sub hb j ?_
      (inMultiharmonicSpace_smul hb j c (monomialPoly_inMultiharmonicSpace hb j k))
    rw [InMultiharmonicSpace_def]
    have hj := hiter_le j le_rfl
    rw [Nat.sub_self] at hj
    have hstep0 : HasWeakLaplacian b
        ((laplacianScale b) ^ j •
          fun z ↦ monomialPoly b 0 k (fractalCellMap b ⟨b, by omega⟩ z)) 0 := by
      have h0 := hasWeakLaplacian_smul hb ((laplacianScale b) ^ j)
        (hasWeakLaplacian_cellMap hb (hasWeakLaplacian_monomialPoly_zero hb k) ⟨b, by omega⟩)
      convert h0 using 1
      · rfl
      · ext z; simp
    exact hasIteratedWeakLaplacian_step hb j hj hstep0
  have hdiff_zero :
      (fun z ↦ monomialPoly b j k (fractalCellMap b ⟨b, by omega⟩ z)) -
        c • monomialPoly b j k = 0 := by
    refine monomialPoly_unique hb j hin fun m hm ↦ ?_
    have hq1_fix : fractalCellMap b ⟨b, by omega⟩ (q1Fractal b) = q1Fractal b := by
      change fractalCellMap b ⟨b, by omega⟩
        ((toVertexStar b 0 (q1Vertex b 0) : BDVertexStar b) : BubbleDiamondFractal b) =
        ((toVertexStar b 0 (q1Vertex b 0) : BDVertexStar b) : BubbleDiamondFractal b)
      rw [fractalCellMap_coe hb, cellMapStar_toVertexStar, cellMap_left_q1, toVertexStar_q1Vertex]
      rfl
    have hL_iter := hiter_le m hm
    have hR_iter := hasIteratedWeakLaplacian_smul hb c m
      (hasIteratedWeakLaplacian_monomialPoly_le hb m j hm k)
    have hsub_iter := hasIteratedWeakLaplacian_sub hb m hL_iter hR_iter
    rw [hsub_iter.eq_iteratedWeakLaplacian hb m]
    obtain ⟨hd1, hd2⟩ := monomialPoly_boundary_delta hb m j hm k
    rw [(hasIteratedWeakLaplacian_monomialPoly_le hb m j hm k).eq_iteratedWeakLaplacian hb m]
      at hd1 hd2
    have hlap_sub : HasWeakLaplacian b
        ((laplacianScale b) ^ m •
          fun z ↦ monomialPoly b (j - m) k (fractalCellMap b ⟨b, by omega⟩ z))
        ((laplacianScale b) ^ m •
          if h0 : j - m = 0 then 0
          else (laplacianScale b) •
            fun z ↦ monomialPoly b (j - m - 1) k (fractalCellMap b ⟨b, by omega⟩ z)) := by
      by_cases h0 : j - m = 0
      · simp only [h0, ↓reduceDIte]
        have h0' := hasWeakLaplacian_smul hb ((laplacianScale b) ^ m)
          (hasWeakLaplacian_cellMap hb (hasWeakLaplacian_monomialPoly_zero hb k) ⟨b, by omega⟩)
        convert h0' using 1
        · rfl
        · ext z; simp
      · simp only [h0, ↓reduceDIte]
        have hsub1 : j - m = (j - m - 1) + 1 := by omega
        rw [hsub1]
        have h1 := hasWeakLaplacian_smul hb ((laplacianScale b) ^ m)
          (hasWeakLaplacian_cellMap hb
            (hasWeakLaplacian_monomialPoly_succ hb (j - m - 1) k) ⟨b, by omega⟩)
        convert h1 using 1
        · rfl
        · ext z
          simp only [Pi.smul_apply, smul_eq_mul, laplacianScale_def, measureWeight_def,
            Nat.add_sub_cancel]
          ring
    have hlap_R : HasWeakLaplacian b (c • monomialPoly b (j - m) k)
        (c • if h0 : j - m = 0 then 0 else monomialPoly b (j - m - 1) k) := by
      by_cases h0 : j - m = 0
      · simp only [h0, ↓reduceDIte]
        exact hasWeakLaplacian_smul hb c (hasWeakLaplacian_monomialPoly_zero hb k)
      · simp only [h0, ↓reduceDIte]
        have hsub1 : j - m = (j - m - 1) + 1 := by omega
        rw [hsub1]
        exact hasWeakLaplacian_smul hb c (hasWeakLaplacian_monomialPoly_succ hb (j - m - 1) k)
    have hlap_jm : HasWeakLaplacian b (monomialPoly b (j - m) k)
        (if h0 : j - m = 0 then 0 else monomialPoly b (j - m - 1) k) := by
      by_cases h0 : j - m = 0
      · simp only [h0, ↓reduceDIte]
        exact hasWeakLaplacian_monomialPoly_zero hb k
      · simp only [h0, ↓reduceDIte]
        have hsub1 : j - m = (j - m - 1) + 1 := by omega
        rw [hsub1]
        exact hasWeakLaplacian_monomialPoly_succ hb (j - m - 1) k
    have hcell_jm : HasWeakLaplacian b
        (fun z ↦ monomialPoly b (j - m) k (fractalCellMap b ⟨b, by omega⟩ z))
        (fun z ↦ renormConst b / ((b : ℝ) + 2) *
          (if h0 : j - m = 0 then 0 else monomialPoly b (j - m - 1) k)
            (fractalCellMap b ⟨b, by omega⟩ z)) :=
      hasWeakLaplacian_cellMap hb hlap_jm ⟨b, by omega⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hq1_fix, hd1, c]
      by_cases hjm : j = m
      · subst hjm
        fin_cases k <;> simp
      · simp [hjm]
    · rw [normalDerivQ1_sub hb hlap_sub hlap_R,
        normalDerivQ1_smul hb _ hcell_jm,
        normalDerivQ1_cornerCell hb hlap_jm,
        normalDerivQ1_smul hb c hlap_jm,
        hd2]
      dsimp only [c]
      by_cases hjm : j = m
      · subst hjm
        fin_cases k <;> simp; ring
      · simp [hjm]
  exact sub_eq_zero.mp hdiff_zero

/-! ### Boundary Constants $\alpha_j, \beta_j, \eta_j, \gamma_j$ and Recurrences (`Theorem 4.3`) -/

/-- Boundary value $\alpha_j = P_{j0}(q_2)$ (Equation `\eqref{monoconst}`). -/
def monoAlpha (b j : ℕ) : ℝ := monomialPoly b j 0 (q2Fractal b)

/-- Boundary value $\beta_j = P_{j1}(q_2)$ (Equation `\eqref{monoconst}`). -/
def monoBeta (b j : ℕ) : ℝ := monomialPoly b j 1 (q2Fractal b)

/-- Normal derivative $\eta_j = \partial_n P_{j0}(q_2)$ (Equation `\eqref{monoconst}`). -/
def monoEta (b j : ℕ) : ℝ := normalDerivQ2 b (monomialPoly b j 0)

/-- Normal derivative $\gamma_j = \partial_n P_{j1}(q_2)$ (Equation `\eqref{monoconst}`). -/
def monoGamma (b j : ℕ) : ℝ := normalDerivQ2 b (monomialPoly b j 1)

theorem monoConst_zero {b : ℕ} (hb : 1 ≤ b) :
    monoAlpha b 0 = 1 ∧ monoBeta b 0 = -1 ∧ monoEta b 0 = 0 ∧ monoGamma b 0 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [monoAlpha, monomialPoly, multiharmonicBasis_zero_q2 hb]
  · simp [monoBeta, monomialPoly, multiharmonicBasis_zero_q2 hb]
  · unfold monoEta
    have hsum := normalDerivQ2_add hb
      (hasWeakLaplacian_multiharmonicBasis_zero hb 0)
      (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
    change normalDerivQ2 b (monomialPoly b 0 0) = _ at hsum
    rw [hsum]
    change normalDerivQ2 b (harmonicBasis01 b) + normalDerivQ2 b (harmonicBasis02 b) = 0
    rw [normalDerivQ2_harmonicBasis01 hb, normalDerivQ2_harmonicBasis02 hb]
    ring
  · unfold monoGamma
    have hsm := normalDerivQ2_smul hb (-1 : ℝ)
      (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
    have heq : (-1 : ℝ) • multiharmonicBasis b 0 1 = monomialPoly b 0 1 := by
      ext p; simp [monomialPoly]
    rw [heq] at hsm
    rw [hsm]
    change -1 * normalDerivQ2 b (harmonicBasis02 b) = -1
    rw [normalDerivQ2_harmonicBasis02 hb]
    ring

private theorem multiharmonicBasis_zero_sum_one {b : ℕ} (hb : 1 ≤ b)
    (p : BubbleDiamondFractal b) :
    multiharmonicBasis b 0 0 p + multiharmonicBasis b 0 1 p = 1 := by
  have h00 : multiharmonicBasis b 0 0 p + multiharmonicBasis b 0 1 p = monomialPoly b 0 0 p := rfl
  rw [h00]
  have hconst : monomialPoly b 0 0 - (fun _ ↦ (1 : ℝ)) = 0 := by
    refine monomialPoly_unique hb 0
      (inMultiharmonicSpace_sub hb 0 (monomialPoly_inMultiharmonicSpace hb 0 0)
        ⟨0, hasWeakLaplacian_zero hb 1, continuous_const, rfl⟩)
      fun m hm ↦ ?_
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    refine ⟨?_, ?_⟩
    · change monomialPoly b 0 0 (q1Fractal b) - (1 : ℝ) = 0
      simp [monomialPoly_zero_q1 hb]
    · change normalDerivQ1 b (monomialPoly b 0 0 - fun _ ↦ (1 : ℝ)) = 0
      rw [normalDerivQ1_sub hb (hasWeakLaplacian_monomialPoly_zero hb 0)
            (hasWeakLaplacian_zero hb 1)]
      have h0' := normalDerivQ1_monomialPoly_zero hb 0
      simp only [zero_ne_one, ↓reduceIte] at h0'
      rw [h0']
      have hz : normalDerivQ1 b (fun _ : BubbleDiamondFractal b ↦ (1 : ℝ)) = 0 := by
        rw [normalDerivQ1_eq_pairing hb (hasWeakLaplacian_zero hb 1)]
        have he0 : energyForm b (fun _ ↦ (1 : ℝ)) (restrictStar (harmonicBasis01 b)) = 0 := by
          rw [energyForm_def, graphEnergy_def, graphEnergy_def]
          simp only [energySeq_def]
          have hseq : ∀ ℓ, graphEnergyLevel b ℓ
              (((fun _ : BDVertexStar b ↦ (1 : ℝ)) +
                restrictStar (harmonicBasis01 b)) ∘ toVertexStar b ℓ) =
              graphEnergyLevel b ℓ
              (((fun _ : BDVertexStar b ↦ (1 : ℝ)) -
                restrictStar (harmonicBasis01 b)) ∘ toVertexStar b ℓ) := fun ℓ ↦ by
            rw [← energyFormLevel_self, ← energyFormLevel_self]
            simp only [energyFormLevel_eq_sum, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
            congr 1
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            ring
          simp_rw [hseq]
          ring
        simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
        exact he0
      rw [hz]; ring
  have hp0 := congrFun hconst p
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hp0
  exact hp0

theorem monoConst_succ_integral {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    monoAlpha b (j + 1) =
      ∫ p, monomialPoly b j 0 p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b) ∧
    monoBeta b (j + 1) =
      ∫ p, monomialPoly b j 1 p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b) ∧
    monoEta b (j + 1) =
      ∫ p, monomialPoly b j 0 p ∂(selfSimilarMeasure b) ∧
    monoGamma b (j + 1) =
      ∫ p, monomialPoly b j 1 p ∂(selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [monoAlpha, monomialPoly, greenOperator_q2 hb, multiharmonicBasis_zero_q2 hb]
  · simp [monoBeta, monomialPoly, greenOperator_q2 hb, multiharmonicBasis_zero_q2 hb]
  · unfold monoEta
    have hg := (dirichlet_solver hb (continuous_monomialPoly hb j 0)).1
    set c0 := ∫ p, monomialPoly b j 0 p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b)
    have hf01 := normalDerivQ2_smul hb c0 (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
    have hsum := normalDerivQ2_add hb hg
      (hasWeakLaplacian_smul hb c0 (hasWeakLaplacian_multiharmonicBasis_zero hb 1))
    change normalDerivQ2 b (monomialPoly b (j + 1) 0) = _ at hsum
    rw [hsum, normalDerivQ2_greenOperator hb (continuous_monomialPoly hb j 0), hf01]
    change _ + _ * normalDerivQ2 b (harmonicBasis02 b) = _
    rw [normalDerivQ2_harmonicBasis02 hb, mul_one]
    have hint1 : Integrable (fun p ↦ monomialPoly b j 0 p * multiharmonicBasis b 0 1 p)
        (selfSimilarMeasure b) :=
      ((continuous_monomialPoly hb j 0).mul
        (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p ↦ monomialPoly b j 0 p * multiharmonicBasis b 0 0 p)
        (selfSimilarMeasure b) :=
      ((continuous_monomialPoly hb j 0).mul
        (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    calc
      monomialPoly b j 0 p * multiharmonicBasis b 0 1 p +
          monomialPoly b j 0 p * multiharmonicBasis b 0 0 p =
        monomialPoly b j 0 p * (multiharmonicBasis b 0 0 p + multiharmonicBasis b 0 1 p) := by ring
      _ = monomialPoly b j 0 p * 1 := by rw [multiharmonicBasis_zero_sum_one hb p]
      _ = monomialPoly b j 0 p := mul_one _
  · unfold monoGamma
    have hg := (dirichlet_solver hb (continuous_monomialPoly hb j 1)).1
    set c1 := ∫ p, monomialPoly b j 1 p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b)
    have hf01 := normalDerivQ2_smul hb c1 (hasWeakLaplacian_multiharmonicBasis_zero hb 1)
    have hsum := normalDerivQ2_add hb hg
      (hasWeakLaplacian_smul hb c1 (hasWeakLaplacian_multiharmonicBasis_zero hb 1))
    change normalDerivQ2 b (monomialPoly b (j + 1) 1) = _ at hsum
    rw [hsum, normalDerivQ2_greenOperator hb (continuous_monomialPoly hb j 1), hf01]
    change _ + _ * normalDerivQ2 b (harmonicBasis02 b) = _
    rw [normalDerivQ2_harmonicBasis02 hb, mul_one]
    have hint1 : Integrable (fun p ↦ monomialPoly b j 1 p * multiharmonicBasis b 0 1 p)
        (selfSimilarMeasure b) :=
      ((continuous_monomialPoly hb j 1).mul
        (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p ↦ monomialPoly b j 1 p * multiharmonicBasis b 0 0 p)
        (selfSimilarMeasure b) :=
      ((continuous_monomialPoly hb j 1).mul
        (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    calc
      monomialPoly b j 1 p * multiharmonicBasis b 0 1 p +
          monomialPoly b j 1 p * multiharmonicBasis b 0 0 p =
        monomialPoly b j 1 p * (multiharmonicBasis b 0 0 p + multiharmonicBasis b 0 1 p) := by ring
      _ = monomialPoly b j 1 p * 1 := by rw [multiharmonicBasis_zero_sum_one hb p]
      _ = monomialPoly b j 1 p := mul_one _

private theorem continuous_finset_sum_bd {α : Type*} {ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (∑ i ∈ (∅ : Finset ι), f i) = fun _ ↦ (0 : ℝ) := by ext; simp
      rw [h0]
      exact continuous_const
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_add_bd {b : ℕ} {f g : BubbleDiamondFractal b → ℝ}
    (hf : Integrable f (selfSimilarMeasure b)) (hg : Integrable g (selfSimilarMeasure b)) :
    Integrable (fun p ↦ f p + g p) (selfSimilarMeasure b) :=
  hf.add hg

/-- Expansion of the monomials $P_{j0}$ and $P_{j1}$ in the multiharmonic basis $\{f_{mk}\}$:
$$P_{j0} = f_{j0} + f_{j1} + \sum_{r=1}^j \alpha_r f_{(j-r)1}, \qquad
  P_{j1} = -f_{j1} + \sum_{r=1}^j \beta_r f_{(j-r)1}.$$ -/
theorem monomialPoly_basis_expand {b : ℕ} (hb : 1 ≤ b) :
    (j : ℕ) →
      monomialPoly b j 0 =
        multiharmonicBasis b j 0 + multiharmonicBasis b j 1 +
          ∑ r ∈ Finset.Icc 1 j, monoAlpha b r • multiharmonicBasis b (j - r) 1 ∧
      monomialPoly b j 1 =
        -multiharmonicBasis b j 1 +
          ∑ r ∈ Finset.Icc 1 j, monoBeta b r • multiharmonicBasis b (j - r) 1
  | 0 => by simp [monomialPoly]
  | j + 1 => by
      obtain ⟨ih0, ih1⟩ := monomialPoly_basis_expand hb j
      have hG_add : ∀ (f g : BubbleDiamondFractal b → ℝ),
          Continuous f → Continuous g →
          greenOperator b (f + g) = greenOperator b f + greenOperator b g := by
        intro f g hf hg
        refine dirichlet_unique hb
          (dirichlet_solver hb (hf.add hg)).1
          (hasWeakLaplacian_add hb (dirichlet_solver hb hf).1 (dirichlet_solver hb hg).1)
          (by simp [greenOperator_q1 hb]) (by simp [greenOperator_q2 hb])
      have hG_neg : ∀ (f : BubbleDiamondFractal b → ℝ),
          Continuous f → greenOperator b (-f) = -greenOperator b f := by
        intro f hf
        have hsm := hasWeakLaplacian_smul hb (-1 : ℝ) (dirichlet_solver hb hf).1
        have heq : (-1 : ℝ) • greenOperator b f = -greenOperator b f := by ext p; simp
        have heq2 : (-1 : ℝ) • f = -f := by ext p; simp
        rw [heq, heq2] at hsm
        refine dirichlet_unique hb (dirichlet_solver hb hf.neg).1 hsm
          (by simp [greenOperator_q1 hb]) (by simp [greenOperator_q2 hb])
      have hG_smul : ∀ (c : ℝ) (f : BubbleDiamondFractal b → ℝ),
          Continuous f → greenOperator b (c • f) = c • greenOperator b f := by
        intro c f hf
        refine dirichlet_unique hb
          (dirichlet_solver hb (hf.const_smul c)).1
          (hasWeakLaplacian_smul hb c (dirichlet_solver hb hf).1)
          (by simp [greenOperator_q1 hb]) (by simp [greenOperator_q2 hb])
      have hG_sum : ∀ (s : Finset ℕ) (g : ℕ → BubbleDiamondFractal b → ℝ),
          (∀ r ∈ s, Continuous (g r)) →
          greenOperator b (∑ r ∈ s, g r) = ∑ r ∈ s, greenOperator b (g r) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            intro g _
            simp only [Finset.sum_empty]
            exact dirichlet_unique hb (dirichlet_solver hb continuous_const).1
              (hasWeakLaplacian_zero hb 0) (greenOperator_q1 hb 0) (greenOperator_q2 hb 0)
        | insert a s ha ih =>
            intro g hg
            rw [Finset.sum_insert ha, Finset.sum_insert ha,
              hG_add _ _ (hg a (Finset.mem_insert_self a s))
                (continuous_finset_sum_bd s g (fun r hr ↦ hg r (Finset.mem_insert_of_mem hr))),
              ih g (fun r hr ↦ hg r (Finset.mem_insert_of_mem hr))]
      have hsum_split : ∀ (f : ℕ → BubbleDiamondFractal b → ℝ),
          (∑ r ∈ Finset.Icc 1 (j + 1), f r) =
            (∑ r ∈ Finset.Icc 1 j, f r) + f (j + 1) := by
        intro f
        have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_comm]
      refine ⟨?_, ?_⟩
      · have ha := (monoConst_succ_integral hb j).1
        have hdef : monomialPoly b (j + 1) 0 =
            greenOperator b (monomialPoly b j 0) +
              monoAlpha b (j + 1) • multiharmonicBasis b 0 1 := by
          change greenOperator b (monomialPoly b j 0) +
            (∫ p, monomialPoly b j 0 p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b)) •
              multiharmonicBasis b 0 1 = _
          rw [ha]
        rw [hdef, ih0,
          hG_add _ _ ((continuous_multiharmonicBasis hb j 0).add
            (continuous_multiharmonicBasis hb j 1))
            (continuous_finset_sum_bd _ _ fun r _ ↦
              (continuous_multiharmonicBasis hb (j - r) 1).const_smul (monoAlpha b r)),
          hG_add _ _ (continuous_multiharmonicBasis hb j 0) (continuous_multiharmonicBasis hb j 1),
          hG_sum _ _ fun r _ ↦
            (continuous_multiharmonicBasis hb (j - r) 1).const_smul (monoAlpha b r),
          hsum_split]
        ext p
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.sub_self]
        have hterm : ∀ r ∈ Finset.Icc 1 j,
            greenOperator b (monoAlpha b r • multiharmonicBasis b (j - r) 1) p =
              monoAlpha b r * multiharmonicBasis b (j + 1 - r) 1 p := by
          intro r hr
          have hr_le : r ≤ j := (Finset.mem_Icc.mp hr).2
          rw [hG_smul (monoAlpha b r) _ (continuous_multiharmonicBasis hb (j - r) 1)]
          have hsub : j + 1 - r = (j - r) + 1 := by omega
          rw [hsub]
          rfl
        rw [Finset.sum_congr rfl hterm]
        change multiharmonicBasis b (j + 1) 0 p + multiharmonicBasis b (j + 1) 1 p + _ + _ = _
        rw [add_assoc]
      · have hb_int := (monoConst_succ_integral hb j).2.1
        have hdef : monomialPoly b (j + 1) 1 =
            greenOperator b (monomialPoly b j 1) +
              monoBeta b (j + 1) • multiharmonicBasis b 0 1 := by
          change greenOperator b (monomialPoly b j 1) +
            (∫ p, monomialPoly b j 1 p * multiharmonicBasis b 0 0 p ∂(selfSimilarMeasure b)) •
              multiharmonicBasis b 0 1 = _
          rw [hb_int]
        rw [hdef, ih1,
          hG_add _ _ (continuous_multiharmonicBasis hb j 1).neg
            (continuous_finset_sum_bd _ _ fun r _ ↦
              (continuous_multiharmonicBasis hb (j - r) 1).const_smul (monoBeta b r)),
          hG_neg _ (continuous_multiharmonicBasis hb j 1),
          hG_sum _ _ fun r _ ↦
            (continuous_multiharmonicBasis hb (j - r) 1).const_smul (monoBeta b r),
          hsum_split]
        ext p
        simp only [Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Nat.sub_self]
        have hterm : ∀ r ∈ Finset.Icc 1 j,
            greenOperator b (monoBeta b r • multiharmonicBasis b (j - r) 1) p =
              monoBeta b r * multiharmonicBasis b (j + 1 - r) 1 p := by
          intro r hr
          have hr_le : r ≤ j := (Finset.mem_Icc.mp hr).2
          rw [hG_smul (monoBeta b r) _ (continuous_multiharmonicBasis hb (j - r) 1)]
          have hsub : j + 1 - r = (j - r) + 1 := by omega
          rw [hsub]
          rfl
        rw [Finset.sum_congr rfl hterm]
        change -multiharmonicBasis b (j + 1) 1 p + _ + _ = _
        rw [add_assoc]

/-- **Theorem 4.3** (exact recurrences for $\alpha_j, \beta_j, \eta_j, \gamma_j$):
for all $j \ge 0$,
$$\alpha_{j+1} = a_j + b_j + \sum_{r=1}^j \alpha_r b_{j-r}, \qquad
  \beta_{j+1} = -b_j + \sum_{r=1}^j \beta_r b_{j-r},$$
$$\eta_{j+1} = 2(a_j + b_j) + \sum_{r=1}^j \alpha_r (a_{j-r} + b_{j-r}), \qquad
  \gamma_{j+1} = -(a_j + b_j) + \sum_{r=1}^j \beta_r (a_{j-r} + b_{j-r}).$$ -/
theorem monoConst_recurrence {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    monoAlpha b (j + 1) =
      polyInnerA b j + polyInnerB b j +
        ∑ r ∈ Finset.Icc 1 j, monoAlpha b r * polyInnerB b (j - r) ∧
    monoBeta b (j + 1) =
      -polyInnerB b j +
        ∑ r ∈ Finset.Icc 1 j, monoBeta b r * polyInnerB b (j - r) ∧
    monoEta b (j + 1) =
      2 * (polyInnerA b j + polyInnerB b j) +
        ∑ r ∈ Finset.Icc 1 j, monoAlpha b r * (polyInnerA b (j - r) + polyInnerB b (j - r)) ∧
    monoGamma b (j + 1) =
      -(polyInnerA b j + polyInnerB b j) +
        ∑ r ∈ Finset.Icc 1 j, monoBeta b r * (polyInnerA b (j - r) + polyInnerB b (j - r)) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  obtain ⟨hα_int, hβ_int, hη_int, hγ_int⟩ := monoConst_succ_integral hb j
  obtain ⟨hexp0, hexp1⟩ := monomialPoly_basis_expand hb j
  have hbasis_inner : ∀ (m : ℕ) (k n : Fin 2),
      ∫ p, multiharmonicBasis b m k p * multiharmonicBasis b 0 n p ∂(selfSimilarMeasure b) =
        if k = n then polyInnerA b m else polyInnerB b m := by
    intro m k n
    change multiharmonicInner b m k 0 n = _
    fin_cases k <;> fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rfl
    · rfl
    · rw [multiharmonicInner_offdiag_symm hb m]; rfl
    · rw [multiharmonicInner_diag_symm hb m]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hα_int, hexp0]
    have hint1 : Integrable (fun p ↦ multiharmonicBasis b j 0 p * multiharmonicBasis b 0 0 p)
        (selfSimilarMeasure b) :=
      ((continuous_multiharmonicBasis hb j 0).mul
        (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p ↦ multiharmonicBasis b j 1 p * multiharmonicBasis b 0 0 p)
        (selfSimilarMeasure b) :=
      ((continuous_multiharmonicBasis hb j 1).mul
        (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintS : Integrable (fun p ↦
        (∑ r ∈ Finset.Icc 1 j, monoAlpha b r * multiharmonicBasis b (j - r) 1 p) *
          multiharmonicBasis b 0 0 p) (selfSimilarMeasure b) := by
      have heqS : (fun p ↦
          (∑ r ∈ Finset.Icc 1 j, monoAlpha b r * multiharmonicBasis b (j - r) 1 p) *
            multiharmonicBasis b 0 0 p) =
          ((∑ r ∈ Finset.Icc 1 j, fun p ↦ monoAlpha b r * multiharmonicBasis b (j - r) 1 p) *
            multiharmonicBasis b 0 0) := by
        ext p; simp [Finset.sum_apply]
      rw [heqS]
      exact ((continuous_finset_sum_bd _ _ fun r _ ↦
        (continuous_multiharmonicBasis hb (j - r) 1).const_mul (monoAlpha b r)).mul
        (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun p ↦
        (multiharmonicBasis b j 0 + multiharmonicBasis b j 1 +
          ∑ r ∈ Finset.Icc 1 j, monoAlpha b r • multiharmonicBasis b (j - r) 1) p *
        multiharmonicBasis b 0 0 p) = fun p ↦
        (multiharmonicBasis b j 0 p * multiharmonicBasis b 0 0 p +
          multiharmonicBasis b j 1 p * multiharmonicBasis b 0 0 p) +
        (∑ r ∈ Finset.Icc 1 j, monoAlpha b r * multiharmonicBasis b (j - r) 1 p) *
          multiharmonicBasis b 0 0 p := by
      ext p
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfn, integral_add_bd (integrable_add_bd hint1 hint2) hintS, integral_add_bd hint1 hint2,
      hbasis_inner j 0 0, hbasis_inner j 1 0]
    simp only [↓reduceIte, one_ne_zero]
    congr 1
    have hsum_fn : (fun p ↦
        (∑ r ∈ Finset.Icc 1 j, monoAlpha b r * multiharmonicBasis b (j - r) 1 p) *
          multiharmonicBasis b 0 0 p) = fun p ↦
        ∑ r ∈ Finset.Icc 1 j,
          monoAlpha b r * (multiharmonicBasis b (j - r) 1 p * multiharmonicBasis b 0 0 p) := by
      ext p; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_fn, integral_finset_sum_bd]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, hbasis_inner (j - r) 1 0]
      simp
    · intro r _
      exact (((continuous_multiharmonicBasis hb (j - r) 1).mul
        (continuous_multiharmonicBasis hb 0 0)).const_mul
        (monoAlpha b r)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · rw [hβ_int, hexp1]
    have hint1 : Integrable (fun p ↦ -(multiharmonicBasis b j 1 p * multiharmonicBasis b 0 0 p))
        (selfSimilarMeasure b) :=
      ((continuous_multiharmonicBasis hb j 1).mul
        (continuous_multiharmonicBasis hb 0 0)).neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintS : Integrable (fun p ↦
        (∑ r ∈ Finset.Icc 1 j, monoBeta b r * multiharmonicBasis b (j - r) 1 p) *
          multiharmonicBasis b 0 0 p) (selfSimilarMeasure b) := by
      have heqS : (fun p ↦
          (∑ r ∈ Finset.Icc 1 j, monoBeta b r * multiharmonicBasis b (j - r) 1 p) *
            multiharmonicBasis b 0 0 p) =
          ((∑ r ∈ Finset.Icc 1 j, fun p ↦ monoBeta b r * multiharmonicBasis b (j - r) 1 p) *
            multiharmonicBasis b 0 0) := by
        ext p; simp [Finset.sum_apply]
      rw [heqS]
      exact ((continuous_finset_sum_bd _ _ fun r _ ↦
        (continuous_multiharmonicBasis hb (j - r) 1).const_mul (monoBeta b r)).mul
        (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun p ↦
        (-multiharmonicBasis b j 1 +
          ∑ r ∈ Finset.Icc 1 j, monoBeta b r • multiharmonicBasis b (j - r) 1) p *
        multiharmonicBasis b 0 0 p) = fun p ↦
        -(multiharmonicBasis b j 1 p * multiharmonicBasis b 0 0 p) +
        (∑ r ∈ Finset.Icc 1 j, monoBeta b r * multiharmonicBasis b (j - r) 1 p) *
          multiharmonicBasis b 0 0 p := by
      ext p
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfn, integral_add_bd hint1 hintS, integral_neg, hbasis_inner j 1 0]
    simp only [one_ne_zero, ↓reduceIte]
    congr 1
    have hsum_fn : (fun p ↦
        (∑ r ∈ Finset.Icc 1 j, monoBeta b r * multiharmonicBasis b (j - r) 1 p) *
          multiharmonicBasis b 0 0 p) = fun p ↦
        ∑ r ∈ Finset.Icc 1 j,
          monoBeta b r * (multiharmonicBasis b (j - r) 1 p * multiharmonicBasis b 0 0 p) := by
      ext p; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_fn, integral_finset_sum_bd]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, hbasis_inner (j - r) 1 0]
      simp
    · intro r _
      exact (((continuous_multiharmonicBasis hb (j - r) 1).mul
        (continuous_multiharmonicBasis hb 0 0)).const_mul
        (monoBeta b r)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · rw [hη_int, hexp0]
    have hmul1 : ∀ (m : ℕ) (k : Fin 2),
        ∫ p, multiharmonicBasis b m k p ∂(selfSimilarMeasure b) =
          polyInnerA b m + polyInnerB b m := by
      intro m k
      have hint_a : Integrable (fun p ↦ multiharmonicBasis b m k p * multiharmonicBasis b 0 0 p)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb m k).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_b : Integrable (fun p ↦ multiharmonicBasis b m k p * multiharmonicBasis b 0 1 p)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb m k).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn1 : (fun p ↦ multiharmonicBasis b m k p) = fun p ↦
          multiharmonicBasis b m k p * multiharmonicBasis b 0 0 p +
            multiharmonicBasis b m k p * multiharmonicBasis b 0 1 p := by
        ext p
        calc
          multiharmonicBasis b m k p = multiharmonicBasis b m k p * 1 := (mul_one _).symm
          _ = multiharmonicBasis b m k p *
                (multiharmonicBasis b 0 0 p + multiharmonicBasis b 0 1 p) := by
              rw [multiharmonicBasis_zero_sum_one hb p]
          _ = _ := by ring
      rw [hfn1, integral_add_bd hint_a hint_b, hbasis_inner m k 0, hbasis_inner m k 1]
      fin_cases k <;> simp [add_comm]
    have hint1 : Integrable (fun p ↦ multiharmonicBasis b j 0 p) (selfSimilarMeasure b) :=
      (continuous_multiharmonicBasis hb j 0).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p ↦ multiharmonicBasis b j 1 p) (selfSimilarMeasure b) :=
      (continuous_multiharmonicBasis hb j 1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintS : Integrable (fun p ↦
        ∑ r ∈ Finset.Icc 1 j, monoAlpha b r * multiharmonicBasis b (j - r) 1 p)
        (selfSimilarMeasure b) := by
      have heqS : (fun p ↦
          ∑ r ∈ Finset.Icc 1 j, monoAlpha b r * multiharmonicBasis b (j - r) 1 p) =
          (∑ r ∈ Finset.Icc 1 j, fun p ↦ monoAlpha b r * multiharmonicBasis b (j - r) 1 p) := by
        ext p; simp [Finset.sum_apply]
      rw [heqS]
      exact (continuous_finset_sum_bd _ _ fun r _ ↦
        (continuous_multiharmonicBasis hb (j - r) 1).const_mul
          (monoAlpha b r)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun p ↦
        (multiharmonicBasis b j 0 + multiharmonicBasis b j 1 +
          ∑ r ∈ Finset.Icc 1 j, monoAlpha b r • multiharmonicBasis b (j - r) 1) p) = fun p ↦
        (multiharmonicBasis b j 0 p + multiharmonicBasis b j 1 p) +
        ∑ r ∈ Finset.Icc 1 j, monoAlpha b r * multiharmonicBasis b (j - r) 1 p := by
      ext p; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfn, integral_add_bd (integrable_add_bd hint1 hint2) hintS, integral_add_bd hint1 hint2,
      hmul1 j 0, hmul1 j 1, integral_finset_sum_bd]
    · have hsum_eq : ∑ r ∈ Finset.Icc 1 j,
          ∫ p, monoAlpha b r * multiharmonicBasis b (j - r) 1 p ∂(selfSimilarMeasure b) =
          ∑ r ∈ Finset.Icc 1 j, monoAlpha b r * (polyInnerA b (j - r) + polyInnerB b (j - r)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, hmul1 (j - r) 1]
      rw [hsum_eq]
      ring
    · intro r _
      exact ((continuous_multiharmonicBasis hb (j - r) 1).const_mul
        (monoAlpha b r)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · rw [hγ_int, hexp1]
    have hmul1 : ∀ (m : ℕ) (k : Fin 2),
        ∫ p, multiharmonicBasis b m k p ∂(selfSimilarMeasure b) =
          polyInnerA b m + polyInnerB b m := by
      intro m k
      have hint_a : Integrable (fun p ↦ multiharmonicBasis b m k p * multiharmonicBasis b 0 0 p)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb m k).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_b : Integrable (fun p ↦ multiharmonicBasis b m k p * multiharmonicBasis b 0 1 p)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb m k).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn1 : (fun p ↦ multiharmonicBasis b m k p) = fun p ↦
          multiharmonicBasis b m k p * multiharmonicBasis b 0 0 p +
            multiharmonicBasis b m k p * multiharmonicBasis b 0 1 p := by
        ext p
        calc
          multiharmonicBasis b m k p = multiharmonicBasis b m k p * 1 := (mul_one _).symm
          _ = multiharmonicBasis b m k p *
                (multiharmonicBasis b 0 0 p + multiharmonicBasis b 0 1 p) := by
              rw [multiharmonicBasis_zero_sum_one hb p]
          _ = _ := by ring
      rw [hfn1, integral_add_bd hint_a hint_b, hbasis_inner m k 0, hbasis_inner m k 1]
      fin_cases k <;> simp [add_comm]
    have hint1 : Integrable (fun p ↦ -multiharmonicBasis b j 1 p) (selfSimilarMeasure b) :=
      (continuous_multiharmonicBasis hb j 1).neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintS : Integrable (fun p ↦
        ∑ r ∈ Finset.Icc 1 j, monoBeta b r * multiharmonicBasis b (j - r) 1 p)
        (selfSimilarMeasure b) := by
      have heqS : (fun p ↦
          ∑ r ∈ Finset.Icc 1 j, monoBeta b r * multiharmonicBasis b (j - r) 1 p) =
          (∑ r ∈ Finset.Icc 1 j, fun p ↦ monoBeta b r * multiharmonicBasis b (j - r) 1 p) := by
        ext p; simp [Finset.sum_apply]
      rw [heqS]
      exact (continuous_finset_sum_bd _ _ fun r _ ↦
        (continuous_multiharmonicBasis hb (j - r) 1).const_mul
          (monoBeta b r)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun p ↦
        (-multiharmonicBasis b j 1 +
          ∑ r ∈ Finset.Icc 1 j, monoBeta b r • multiharmonicBasis b (j - r) 1) p) = fun p ↦
        -multiharmonicBasis b j 1 p +
        ∑ r ∈ Finset.Icc 1 j, monoBeta b r * multiharmonicBasis b (j - r) 1 p := by
      ext p; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfn, integral_add_bd hint1 hintS, integral_neg, hmul1 j 1, integral_finset_sum_bd]
    · have hsum_eq : ∑ r ∈ Finset.Icc 1 j,
          ∫ p, monoBeta b r * multiharmonicBasis b (j - r) 1 p ∂(selfSimilarMeasure b) =
          ∑ r ∈ Finset.Icc 1 j, monoBeta b r * (polyInnerA b (j - r) + polyInnerB b (j - r)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, hmul1 (j - r) 1]
      rw [hsum_eq]
    · intro r _
      exact ((continuous_multiharmonicBasis hb (j - r) 1).const_mul
        (monoBeta b r)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

/-! ### Monomial Inner Products (`Theorem 4.4`, `Equation \eqref{innerforGS}`) -/

/-- General integration-by-parts recurrence for monomial $L^2(K_b, \mu)$ inner products:
for all $j, j' \ge 0$ and $k, k' \in \mathrm{Fin}\,2$,
$$\int_{K_b} P_{jk} P_{j'k'}\,d\mu = \sum_{\ell=0}^j
  \bigl(P_{(j-\ell)k}(q_2)\partial_n P_{(j'+\ell+1)k'}(q_2) -
    P_{(j'+\ell+1)k'}(q_2)\partial_n P_{(j-\ell)k}(q_2)\bigr).$$ -/
theorem monomialPoly_inner_general {b : ℕ} (hb : 1 ≤ b) :
    (j j' : ℕ) → (k k' : Fin 2) →
      ∫ p, monomialPoly b j k p * monomialPoly b j' k' p ∂(selfSimilarMeasure b) =
        ∑ ℓ ∈ Finset.range (j + 1),
          (monomialPoly b (j - ℓ) k (q2Fractal b) *
              normalDerivQ2 b (monomialPoly b (j' + ℓ + 1) k') -
            monomialPoly b (j' + ℓ + 1) k' (q2Fractal b) *
              normalDerivQ2 b (monomialPoly b (j - ℓ) k))
  | 0, j', k, k' => by
      have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
      have : IsProbabilityMeasure (selfSimilarMeasure b) :=
        isProbabilityMeasure_selfSimilarMeasure hb
      have hgg := gauss_green_symmetric hb
        (hasWeakLaplacian_monomialPoly_zero hb k)
        (hasWeakLaplacian_monomialPoly_succ hb j' k')
      simp only [Pi.zero_apply, mul_zero, sub_zero, monomialPoly_succ_q1 hb, zero_mul,
        normalDerivQ1_monomialPoly_succ hb, sub_self, zero_add] at hgg
      rw [Finset.sum_range_one, Nat.sub_zero, hgg]
  | j + 1, j', k, k' => by
      have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
      have : IsProbabilityMeasure (selfSimilarMeasure b) :=
        isProbabilityMeasure_selfSimilarMeasure hb
      have hgg := gauss_green_symmetric hb
        (hasWeakLaplacian_monomialPoly_succ hb j k)
        (hasWeakLaplacian_monomialPoly_succ hb j' k')
      simp only [monomialPoly_succ_q1 hb, zero_mul,
        normalDerivQ1_monomialPoly_succ hb, sub_self, zero_add] at hgg
      have hint1 : Integrable (fun p ↦ monomialPoly b (j + 1) k p * monomialPoly b j' k' p)
          (selfSimilarMeasure b) :=
        ((continuous_monomialPoly hb (j + 1) k).mul
          (continuous_monomialPoly hb j' k')).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun p ↦ monomialPoly b (j' + 1) k' p * monomialPoly b j k p)
          (selfSimilarMeasure b) :=
        ((continuous_monomialPoly hb (j' + 1) k').mul
          (continuous_monomialPoly hb j k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hint1 hint2] at hgg
      have ih := monomialPoly_inner_general hb j (j' + 1) k k'
      have hcomm :
          ∫ p, monomialPoly b (j' + 1) k' p * monomialPoly b j k p ∂(selfSimilarMeasure b) =
            ∫ p, monomialPoly b j k p * monomialPoly b (j' + 1) k' p ∂(selfSimilarMeasure b) := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ mul_comm _ _)
      rw [hcomm, ih] at hgg
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ]
      have hshift : ∑ x ∈ Finset.range (j + 1),
          (monomialPoly b (j - x) k (q2Fractal b) *
              normalDerivQ2 b (monomialPoly b (j' + (x + 1) + 1) k') -
            monomialPoly b (j' + (x + 1) + 1) k' (q2Fractal b) *
              normalDerivQ2 b (monomialPoly b (j - x) k)) =
          ∑ x ∈ Finset.range (j + 1),
            (monomialPoly b (j - x) k (q2Fractal b) *
                normalDerivQ2 b (monomialPoly b (j' + 1 + x + 1) k') -
              monomialPoly b (j' + 1 + x + 1) k' (q2Fractal b) *
                normalDerivQ2 b (monomialPoly b (j - x) k)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hidx : j' + (x + 1) + 1 = j' + 1 + x + 1 := by omega
        rw [hidx]
      rw [hshift]
      linarith

/-- **Theorem 4.4** (`Equation \eqref{innerforGS}`): for all $j, j' \ge 0$, the monomial inner
products are given in terms of $\alpha_m, \beta_m, \eta_m, \gamma_m$ by
$$\langle P_{j0}, P_{j'0}\rangle = \sum_{\ell=0}^j (\alpha_{j-\ell}\eta_{j'+\ell+1} -
  \alpha_{j'+\ell+1}\eta_{j-\ell}), \qquad
  \langle P_{j0}, P_{j'1}\rangle = \sum_{\ell=0}^j (\alpha_{j-\ell}\gamma_{j'+\ell+1} -
  \beta_{j'+\ell+1}\eta_{j-\ell}),$$
$$\langle P_{j1}, P_{j'1}\rangle = \sum_{\ell=0}^j (\beta_{j-\ell}\gamma_{j'+\ell+1} -
  \beta_{j'+\ell+1}\gamma_{j-\ell}), \qquad
  \langle P_{j1}, P_{j'0}\rangle = \sum_{\ell=0}^j (\beta_{j-\ell}\eta_{j'+\ell+1} -
  \alpha_{j'+\ell+1}\gamma_{j-\ell}).$$ -/
theorem monomialPoly_inner {b : ℕ} (hb : 1 ≤ b) (j j' : ℕ) :
    ∫ p, monomialPoly b j 0 p * monomialPoly b j' 0 p ∂(selfSimilarMeasure b) =
      ∑ ℓ ∈ Finset.range (j + 1),
        (monoAlpha b (j - ℓ) * monoEta b (j' + ℓ + 1) -
          monoAlpha b (j' + ℓ + 1) * monoEta b (j - ℓ)) ∧
    ∫ p, monomialPoly b j 0 p * monomialPoly b j' 1 p ∂(selfSimilarMeasure b) =
      ∑ ℓ ∈ Finset.range (j + 1),
        (monoAlpha b (j - ℓ) * monoGamma b (j' + ℓ + 1) -
          monoBeta b (j' + ℓ + 1) * monoEta b (j - ℓ)) ∧
    ∫ p, monomialPoly b j 1 p * monomialPoly b j' 1 p ∂(selfSimilarMeasure b) =
      ∑ ℓ ∈ Finset.range (j + 1),
        (monoBeta b (j - ℓ) * monoGamma b (j' + ℓ + 1) -
          monoBeta b (j' + ℓ + 1) * monoGamma b (j - ℓ)) ∧
    ∫ p, monomialPoly b j 1 p * monomialPoly b j' 0 p ∂(selfSimilarMeasure b) =
      ∑ ℓ ∈ Finset.range (j + 1),
        (monoBeta b (j - ℓ) * monoEta b (j' + ℓ + 1) -
          monoAlpha b (j' + ℓ + 1) * monoGamma b (j - ℓ)) :=
  ⟨monomialPoly_inner_general hb j j' 0 0,
   monomialPoly_inner_general hb j j' 0 1,
   monomialPoly_inner_general hb j j' 1 1,
   monomialPoly_inner_general hb j j' 1 0⟩

end Papers.arxiv_2411_16881
