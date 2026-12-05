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

public import Papers.arxiv_2411_16881.TentFunctions

/-!
# Weak Laplacian, Normal Derivatives, Gauss-Green Formula, and Green's Function on $K_b$

This module formalizes Section 2.2 of Axinn, Osborne, Okoudjou, Rigatti, and Shi
(`arXiv:2411.16881`), developing the differential calculus on the bubble-diamond fractal $K_b$:

- **Weak Laplacian** (`HasWeakLaplacian`, `weakLaplacian`, Definition `def:Lap`):
  $u \in \mathrm{dom}\,\mathcal{E}$ has $\Delta u = f$ ($f \in C(K_b)$) iff
  $\mathcal{E}(u, g) = -\int_{K_b} f g\,d\mu$ for all $g \in \mathrm{dom}\,\mathcal{E}$ with
  $g(q_1) = g(q_2) = 0$.
- **Pointwise Laplacian formula & self-similar scaling** (`weakLaplacian_pointwise`,
  `hasWeakLaplacian_cellMap`, Proposition `prop:laplacianscaling`, Equations `\eqref{eq:lappt}`
  and `\eqref{eq:scalingLap}`), establishing uniqueness of the weak Laplacian and the exact
  prefactor $2 \lim_{m \to \infty} (r/(b+2))^{-m} \Delta_m u(p)$ (see
  `README.md#formalization-notes`).
- **Normal derivatives and Gauss-Green formula** (`normalDerivQ1`, `normalDerivQ2`,
  `gauss_green`, Proposition 2.9).
- **Green's function and Dirichlet solver** (`greenFunction`, `greenOperator`, `dirichlet_solver`,
  Definition `def:greensfunction` and Proposition 2.11).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-- Restriction of a function on $K_b$ to the dense skeleton $V_*$. -/
def restrictStar {b : ℕ} (u : BubbleDiamondFractal b → ℝ) : BDVertexStar b → ℝ :=
  fun p ↦ u (p : BubbleDiamondFractal b)

theorem restrictStar_def {b : ℕ} (u : BubbleDiamondFractal b → ℝ) :
    restrictStar u = fun p : BDVertexStar b ↦ u (p : BubbleDiamondFractal b) := rfl

/-- The energy domain $\mathrm{dom}\,\mathcal{E}$ realized on continuous functions on $K_b$. -/
def InEnergyDom (b : ℕ) (u : BubbleDiamondFractal b → ℝ) : Prop :=
  Continuous u ∧ HasFiniteEnergy b (restrictStar u)

/-- Weak Laplacian on $K_b$ (Definition `def:Lap`): $u \in \mathrm{dom}\,\mathcal{E}$ satisfies
$\Delta u = f$ ($f \in C(K_b)$) iff $\mathcal{E}(u, g) = -\int_{K_b} f g\,d\mu$ for every
$g \in \mathrm{dom}\,\mathcal{E}$ vanishing at $q_1$ and $q_2$. -/
def HasWeakLaplacian (b : ℕ) (u f : BubbleDiamondFractal b → ℝ) : Prop :=
  InEnergyDom b u ∧ Continuous f ∧
    ∀ g : BubbleDiamondFractal b → ℝ, InEnergyDom b g →
      g (q1Fractal b) = 0 → g (q2Fractal b) = 0 →
        energyForm b (restrictStar u) (restrictStar g) =
          -∫ p, f p * g p ∂(selfSimilarMeasure b)

private theorem energyForm_comm (b : ℕ) (f g : BDVertexStar b → ℝ) :
    energyForm b f g = energyForm b g f := by
  rw [energyForm_def, energyForm_def]
  have hadd : f + g = g + f := add_comm f g
  have hsub : graphEnergy b (f - g) = graphEnergy b (g - f) := by
    rw [graphEnergy_def, graphEnergy_def]
    simp only [energySeq_def]
    congr 1
    ext ℓ
    rw [graphEnergyLevel_def, graphEnergyLevel_def]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Function.comp_apply, Pi.sub_apply]
    ring
  rw [hadd, hsub]

theorem restrictStar_tentFunction {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : BDVertex b m) :
    restrictStar (tentFunction b m x) =
      harmonicExtStar b m (fun y ↦ if y = x then 1 else 0) := by
  ext p
  rw [restrictStar_def, tentFunction_def]
  exact extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1 p

theorem tentFunction_inEnergyDom {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : BDVertex b m) :
    InEnergyDom b (tentFunction b m x) := by
  refine ⟨tentFunction_continuous b m x, ?_⟩
  rw [restrictStar_tentFunction hb]
  exact (graphEnergy_harmonicExtStar hb m _).1

theorem tentFunction_q1Fractal_eq_zero {b : ℕ} (hb : 1 ≤ b) (m : ℕ) {x : BDVertex b m}
    (hx : x ≠ q1Vertex b m) :
    tentFunction b m x (q1Fractal b) = 0 := by
  have hq : q1Fractal b = (toVertexStar b m (q1Vertex b m) : BubbleDiamondFractal b) := by
    rw [q1Fractal_def, toVertexStar_q1Vertex]
  rw [hq, tentFunction_toVertexStar hb]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h.symm)

theorem tentFunction_q2Fractal_eq_zero {b : ℕ} (hb : 1 ≤ b) (m : ℕ) {x : BDVertex b m}
    (hx : x ≠ q2Vertex b m) :
    tentFunction b m x (q2Fractal b) = 0 := by
  have hq : q2Fractal b = (toVertexStar b m (q2Vertex b m) : BubbleDiamondFractal b) := by
    rw [q2Fractal_def, toVertexStar_q2Vertex]
  rw [hq, tentFunction_toVertexStar hb]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h.symm)

/-- Nonnegativity of one-step harmonic extension when boundary values are nonnegative. -/
private theorem cellHarmonicExt_nonneg {b : ℕ} (hb : 1 ≤ b) :
    (ℓ : ℕ) → {f : BDVertex b ℓ → ℝ} → (∀ x, 0 ≤ f x) →
      ∀ v : BDVertex b (ℓ + 1), 0 ≤ cellHarmonicExt b ℓ f v
  | 0, f, hf, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change 0 ≤ (let w := if z = q1Vertex b 0 then cellLeftWeight b i else cellRightWeight b i
                  w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0))
      have hw : ∀ p : ℝ × ℝ, p = cellLeftWeight b i ∨ p = cellRightWeight b i →
          0 ≤ p.1 ∧ 0 ≤ p.2 := by
        rintro p (rfl | rfl)
        · rw [cellLeftWeight_def, renormConst_def]
          split_ifs <;> constructor <;> positivity
        · rw [cellRightWeight_def, renormConst_def]
          split_ifs <;> constructor <;> positivity
      split_ifs with hz
      · obtain ⟨h1, h2⟩ := hw _ (Or.inl rfl)
        exact add_nonneg (mul_nonneg h1 (hf _)) (mul_nonneg h2 (hf _))
      · obtain ⟨h1, h2⟩ := hw _ (Or.inr rfl)
        exact add_nonneg (mul_nonneg h1 (hf _)) (mul_nonneg h2 (hf _))
  | k + 1, f, hf, v => by
      refine Quotient.inductionOn v fun ⟨i, z⟩ ↦ ?_
      change 0 ≤ cellHarmonicExt b k (f ∘ cellMap b k i) z
      exact cellHarmonicExt_nonneg hb k (fun x ↦ hf _) z

private theorem harmonicExtLe_nonneg {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    (ℓ : ℕ) → (hm : m ≤ ℓ) → {f : BDVertex b m → ℝ} → (∀ x, 0 ≤ f x) →
      ∀ v : BDVertex b ℓ, 0 ≤ harmonicExtLe b m ℓ hm f v
  | 0, hm, f, hf, v => by
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      simpa using hf v
  | k + 1, hm, f, hf, v => by
      by_cases hk : m ≤ k
      · rw [harmonicExtLe_succ_right b m k hk hm]
        exact cellHarmonicExt_nonneg hb k (harmonicExtLe_nonneg hb m k hk hf) v
      · obtain rfl : m = k + 1 := by omega
        simpa using hf v

/-- Level-$m$ tent functions $\psi_x^{(m)}$ are everywhere nonnegative on $K_b$. -/
theorem tentFunction_nonneg {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : BDVertex b m)
    (p : BubbleDiamondFractal b) :
    0 ≤ tentFunction b m x p := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  have hclosed : IsClosed {z : BubbleDiamondFractal b | 0 ≤ tentFunction b m x z} :=
    isClosed_le continuous_const (tentFunction_continuous b m x)
  refine hdense.induction_on p hclosed fun q ↦ ?_
  rw [tentFunction_def, extendFractal_coe hb (graphEnergy_harmonicExtStar hb m _).1]
  refine Quotient.inductionOn q fun ⟨ℓ, v⟩ ↦ ?_
  change 0 ≤ harmonicExtStar b m (fun y ↦ if y = x then 1 else 0) (toVertexStar b ℓ v)
  by_cases hle : m ≤ ℓ
  · have hcomp := congrFun (harmonicExtStar_toVertexStar_ge b m ℓ hle
      (fun y ↦ if y = x then 1 else 0)) v
    dsimp only [Function.comp_apply] at hcomp
    rw [hcomp]
    refine harmonicExtLe_nonneg hb m ℓ hle (fun y ↦ ?_) v
    split_ifs <;> norm_num
  · have hlt : ℓ ≤ m := by omega
    rw [← toVertexStar_embedLe b ℓ m hlt v, harmonicExtStar_toVertexStar]
    split_ifs <;> norm_num

/-- Level-$m$ vertex-word map `(Fin m → Fin (b + 2)) → BDVertex b 0 → BDVertex b m`. -/
private def wordMapVertex (b : ℕ) : (m : ℕ) → (Fin m → Fin (b + 2)) → BDVertex b 0 → BDVertex b m
  | 0, _, v => v
  | k + 1, w, v => cellMap b k (w 0) (wordMapVertex b k (Fin.tail w) v)

private theorem toVertexStar_wordMapVertex (b : ℕ) :
    (m : ℕ) → (w : Fin m → Fin (b + 2)) → (v : BDVertex b 0) →
      toVertexStar b m (wordMapVertex b m w v) =
        wordMapStar b (List.ofFn w) (toVertexStar b 0 v)
  | 0, _, v => rfl
  | k + 1, w, v => by
      simp only [wordMapVertex, List.ofFn_succ, wordMapStar]
      rw [← cellMapStar_toVertexStar, toVertexStar_wordMapVertex b k (Fin.tail w) v]
      rfl

private theorem bdSrc_eq_wordMapVertex (b : ℕ) :
    (m : ℕ) → (e : BDEdge b m) →
      wordMapVertex b m (edgeFunEquiv b m e) (q1Vertex b 0) = bdSrc b m e
  | 0, _ => rfl
  | k + 1, (i, d) => congrArg (cellMap b k i) (bdSrc_eq_wordMapVertex b k d)

private theorem bdDst_eq_wordMapVertex (b : ℕ) :
    (m : ℕ) → (e : BDEdge b m) →
      wordMapVertex b m (edgeFunEquiv b m e) (q2Vertex b 0) = bdDst b m e
  | 0, _ => rfl
  | k + 1, (i, d) => congrArg (cellMap b k i) (bdDst_eq_wordMapVertex b k d)

/-- On any $m$-cell $F_w(K_b)$, the level-$m$ tent function $\psi_x^{(m)}$ vanishes identically
whenever $x$ is neither endpoint $F_w(q_1)$ nor $F_w(q_2)$ of the cell. -/
private theorem tentFunction_wordMap_eq_zero {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : BDVertex b m)
    (w : Fin m → Fin (b + 2))
    (hx1 : wordMapVertex b m w (q1Vertex b 0) ≠ x)
    (hx2 : wordMapVertex b m w (q2Vertex b 0) ≠ x)
    (z : BubbleDiamondFractal b) :
    tentFunction b m x (wordMap b (List.ofFn w) z) = 0 := by
  rw [← (edgeFunEquiv b m).apply_symm_apply w, ← edgeWord_eq_ofFn]
  rw [tentFunction_def, harmonicExtStar_wordMap hb]
  have hsrc : bdSrc b m ((edgeFunEquiv b m).symm w) ≠ x := by
    rw [← bdSrc_eq_wordMapVertex, Equiv.apply_symm_apply]
    exact hx1
  have hdst : bdDst b m ((edgeFunEquiv b m).symm w) ≠ x := by
    rw [← bdDst_eq_wordMapVertex, Equiv.apply_symm_apply]
    exact hx2
  simp [hsrc, hdst]

/-- Compactness diameter bound on $K_b$. -/
private theorem exists_dist_bound {b : ℕ} (hb : 1 ≤ b) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : BubbleDiamondFractal b, dist x y ≤ D := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_id.dist (continuous_const (y := q1Fractal b))).continuousOn
  refine ⟨2 * max C 1, by positivity, fun x y ↦ ?_⟩
  have hx : dist x (q1Fractal b) ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hC x (Set.mem_univ x)
  have hy : dist y (q1Fractal b) ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hC y (Set.mem_univ y)
  have htri : dist x y ≤ dist x (q1Fractal b) + dist (q1Fractal b) y := dist_triangle x _ y
  rw [dist_comm (q1Fractal b) y] at htri
  have hC1 : C ≤ max C 1 := le_max_left C 1
  linarith

private theorem wordMap_dist_le {b : ℕ} (hb : 1 ≤ b) (w : List (Fin (b + 2)))
    (x y : BubbleDiamondFractal b) :
    dist (wordMap b w x) (wordMap b w y) ≤ (renormConst b) ^ w.length * dist x y :=
  (wordMap_lipschitz hb w).dist_le_mul x y

/-- Normalized integral against interior tent functions converges to the pointwise value of any
continuous function $f \in C(K_b)$. -/
private theorem integral_mul_tentFunction_div_tendsto {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f)
    (m₀ : ℕ) (x₀ : BDVertex b m₀) (hx₁ : x₀ ≠ q1Vertex b m₀) (hx₂ : x₀ ≠ q2Vertex b m₀) :
    Tendsto
      (fun k ↦
        (∫ p, f p * tentFunction b (m₀ + k)
            (embedLe b m₀ (m₀ + k) (Nat.le_add_right m₀ k) x₀) p ∂(selfSimilarMeasure b)) /
          (∫ p, tentFunction b (m₀ + k)
            (embedLe b m₀ (m₀ + k) (Nat.le_add_right m₀ k) x₀) p ∂(selfSimilarMeasure b)))
      atTop (𝓝 (f (toVertexStar b m₀ x₀ : BubbleDiamondFractal b))) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  obtain ⟨D, hDpos, hD⟩ := exists_dist_bound hb
  let p₀ : BubbleDiamondFractal b := (toVertexStar b m₀ x₀ : BubbleDiamondFractal b)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  have hr_nonneg : 0 ≤ renormConst b := (renormConst_pos hb).le
  have hr_lt_one : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδpos hDpos) hr_lt_one
  refine ⟨N, fun k hk ↦ ?_⟩
  let m := m₀ + k
  let hm : m₀ ≤ m := Nat.le_add_right m₀ k
  let x := embedLe b m₀ m hm x₀
  have hx1 : x ≠ q1Vertex b m := by
    intro h
    apply hx₁
    apply embedLe_injective b m₀ m hm
    rw [← embedLe_q1Vertex b m₀ m hm] at h
    exact h
  have hx2 : x ≠ q2Vertex b m := by
    intro h
    apply hx₂
    apply embedLe_injective b m₀ m hm
    rw [← embedLe_q2Vertex b m₀ m hm] at h
    exact h
  have hp₀_eq : p₀ = (toVertexStar b m x : BubbleDiamondFractal b) := by
    dsimp only [p₀, x]
    rw [toVertexStar_embedLe]
  have hmass_eq : ∫ p, tentFunction b m x p ∂(selfSimilarMeasure b) =
      ((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m) :=
    integral_tentFunction_interior hb m x hx1 hx2
  have hmass_pos : 0 < ∫ p, tentFunction b m x p ∂(selfSimilarMeasure b) := by
    rw [hmass_eq]
    positivity
  let φdiff : C(BubbleDiamondFractal b, ℝ) :=
    ⟨fun y ↦ (f y - f p₀) * tentFunction b m x y,
      (hf.sub continuous_const).mul (tentFunction_continuous b m x)⟩
  let φabs : C(BubbleDiamondFractal b, ℝ) :=
    ⟨fun y ↦ (ε / 2) * tentFunction b m x y,
      continuous_const.mul (tentFunction_continuous b m x)⟩
  have hcell_bound : ∀ w : Fin m → Fin (b + 2),
      |∫ z, φdiff (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b)| ≤
        ∫ z, φabs (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b) := by
    intro w
    by_cases h1 : wordMapVertex b m w (q1Vertex b 0) = x
    · refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun z ↦ ?_)
      · exact (φdiff.continuous.comp
            (wordMap_lipschitz hb (List.ofFn w)).continuous).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (φabs.continuous.comp
            (wordMap_lipschitz hb (List.ofFn w)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · dsimp only [φdiff, φabs, ContinuousMap.coe_mk]
        rw [abs_mul, abs_of_nonneg (tentFunction_nonneg hb m x _)]
        refine mul_le_mul_of_nonneg_right ?_ (tentFunction_nonneg hb m x _)
        have hp_w : p₀ = wordMap b (List.ofFn w) (q1Fractal b) := by
          rw [hp₀_eq, ← h1, toVertexStar_wordMapVertex, toVertexStar_q1Vertex,
            q1Fractal_def, wordMap_coe hb]
        have hdist : dist (wordMap b (List.ofFn w) z) p₀ < δ := by
          rw [hp_w]
          calc
            dist (wordMap b (List.ofFn w) z) (wordMap b (List.ofFn w) (q1Fractal b)) ≤
                (renormConst b) ^ (List.ofFn w).length * dist z (q1Fractal b) :=
              wordMap_dist_le hb (List.ofFn w) z (q1Fractal b)
            _ = (renormConst b) ^ m * dist z (q1Fractal b) := by simp
            _ ≤ (renormConst b) ^ m * D :=
              mul_le_mul_of_nonneg_left (hD z (q1Fractal b)) (pow_nonneg hr_nonneg m)
            _ ≤ (renormConst b) ^ N * D := by
              refine mul_le_mul_of_nonneg_right ?_ hDpos.le
              exact pow_le_pow_of_le_one hr_nonneg hr_lt_one.le (by omega)
            _ < (δ / D) * D := mul_lt_mul_of_pos_right hN hDpos
            _ = δ := div_mul_cancel₀ δ hDpos.ne'
        exact (hδ hdist).le
    · by_cases h2 : wordMapVertex b m w (q2Vertex b 0) = x
      · refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun z ↦ ?_)
        · exact (φdiff.continuous.comp
              (wordMap_lipschitz hb (List.ofFn w)).continuous).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact (φabs.continuous.comp
              (wordMap_lipschitz hb (List.ofFn w)).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · dsimp only [φdiff, φabs, ContinuousMap.coe_mk]
          rw [abs_mul, abs_of_nonneg (tentFunction_nonneg hb m x _)]
          refine mul_le_mul_of_nonneg_right ?_ (tentFunction_nonneg hb m x _)
          have hp_w : p₀ = wordMap b (List.ofFn w) (q2Fractal b) := by
            rw [hp₀_eq, ← h2, toVertexStar_wordMapVertex, toVertexStar_q2Vertex,
              q2Fractal_def, wordMap_coe hb]
          have hdist : dist (wordMap b (List.ofFn w) z) p₀ < δ := by
            rw [hp_w]
            calc
              dist (wordMap b (List.ofFn w) z) (wordMap b (List.ofFn w) (q2Fractal b)) ≤
                  (renormConst b) ^ (List.ofFn w).length * dist z (q2Fractal b) :=
                wordMap_dist_le hb (List.ofFn w) z (q2Fractal b)
              _ = (renormConst b) ^ m * dist z (q2Fractal b) := by simp
              _ ≤ (renormConst b) ^ m * D :=
                mul_le_mul_of_nonneg_left (hD z (q2Fractal b)) (pow_nonneg hr_nonneg m)
              _ ≤ (renormConst b) ^ N * D := by
                refine mul_le_mul_of_nonneg_right ?_ hDpos.le
                exact pow_le_pow_of_le_one hr_nonneg hr_lt_one.le (by omega)
              _ < (δ / D) * D := mul_lt_mul_of_pos_right hN hDpos
              _ = δ := div_mul_cancel₀ δ hDpos.ne'
          exact (hδ hdist).le
      · have hzero : ∀ z, φdiff (wordMap b (List.ofFn w) z) = 0 := fun z ↦ by
          dsimp only [φdiff, ContinuousMap.coe_mk]
          rw [tentFunction_wordMap_eq_zero hb m x w h1 h2 z, mul_zero]
        simp_rw [hzero, integral_zero, abs_zero]
        refine integral_nonneg fun z ↦ ?_
        dsimp only [φabs, ContinuousMap.coe_mk]
        exact mul_nonneg (half_pos hε).le (tentFunction_nonneg hb m x _)
  have hint_diff_bound :
      |∫ y, (f y - f p₀) * tentFunction b m x y ∂(selfSimilarMeasure b)| ≤
        (ε / 2) * ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) := by
    have hw1 := selfSimilarMeasure_word_integral hb φdiff m
    have hw2 := selfSimilarMeasure_word_integral hb φabs m
    have hcoeff_nonneg : 0 ≤ (1 / ((b : ℝ) + 2)) ^ m := by positivity
    have hsum_le : |∑ w : Fin m → Fin (b + 2),
          ∫ z, φdiff (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b)| ≤
        ∑ w : Fin m → Fin (b + 2),
          ∫ z, φabs (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ hcell_bound w)
    calc
      |∫ y, (f y - f p₀) * tentFunction b m x y ∂(selfSimilarMeasure b)| =
          ((1 / ((b : ℝ) + 2)) ^ m) *
            |∑ w : Fin m → Fin (b + 2),
              ∫ z, φdiff (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b)| := by
        change |∫ y, φdiff y ∂(selfSimilarMeasure b)| = _
        rw [hw1, abs_mul, abs_of_nonneg hcoeff_nonneg]
      _ ≤ ((1 / ((b : ℝ) + 2)) ^ m) *
            ∑ w : Fin m → Fin (b + 2),
              ∫ z, φabs (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b) :=
        mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg
      _ = ∫ y, φabs y ∂(selfSimilarMeasure b) := hw2.symm
      _ = (ε / 2) * ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) := by
        dsimp only [φabs, ContinuousMap.coe_mk]
        exact integral_const_mul (ε / 2) _
  have hsplit : ∫ y, f y * tentFunction b m x y ∂(selfSimilarMeasure b) =
      (∫ y, (f y - f p₀) * tentFunction b m x y ∂(selfSimilarMeasure b)) +
        f p₀ * ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) := by
    have hint1 : Integrable (fun y ↦ (f y - f p₀) * tentFunction b m x y) (selfSimilarMeasure b) :=
      φdiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun y ↦ f p₀ * tentFunction b m x y) (selfSimilarMeasure b) :=
      (continuous_const.mul (tentFunction_continuous b m x)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfun : (fun y ↦ f y * tentFunction b m x y) =
        fun y ↦ (f y - f p₀) * tentFunction b m x y + f p₀ * tentFunction b m x y := by
      ext y; ring
    rw [hfun, integral_add hint1 hint2, integral_const_mul]
  rw [Real.dist_eq, hsplit, add_div, mul_div_cancel_right₀ _ hmass_pos.ne', add_sub_cancel_right,
    abs_div, abs_of_pos hmass_pos]
  calc
    |∫ y, (f y - f p₀) * tentFunction b m x y ∂(selfSimilarMeasure b)| /
        ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) ≤
      ((ε / 2) * ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b)) /
        ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) :=
      div_le_div_of_nonneg_right hint_diff_bound hmass_pos.le
    _ = ε / 2 := mul_div_cancel_right₀ _ hmass_pos.ne'
    _ < ε := half_lt_self hε

/-- Pointwise Laplacian formula on $V_* \setminus V_0$ (Proposition `prop:laplacianscaling`,
Equation `\eqref{eq:lappt}`): for any $u$ with $\Delta u = f$ and any interior vertex
$p = [m_0, x_0] \in V_* \setminus V_0$,
$$f(p) = 2 \lim_{k \to \infty} \left(\frac{r}{b+2}\right)^{-(m_0 + k)} \Delta_{m_0 + k} u(p).$$ -/
theorem weakLaplacian_pointwise {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f)
    (m₀ : ℕ) (x₀ : BDVertex b m₀) (hx₁ : x₀ ≠ q1Vertex b m₀) (hx₂ : x₀ ≠ q2Vertex b m₀) :
    Tendsto
      (fun k ↦
        2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-((m₀ + k : ℕ) : ℤ))) *
          graphLaplacian b (m₀ + k) (restrictStar u ∘ toVertexStar b (m₀ + k))
            (embedLe b m₀ (m₀ + k) (Nat.le_add_right m₀ k) x₀))
      atTop (𝓝 (f (toVertexStar b m₀ x₀ : BubbleDiamondFractal b))) := by
  refine (integral_mul_tentFunction_div_tendsto hb hu.2.1 m₀ x₀ hx₁ hx₂).congr fun k ↦ ?_
  let m := m₀ + k
  let hm : m₀ ≤ m := Nat.le_add_right m₀ k
  let x := embedLe b m₀ m hm x₀
  have hx1 : x ≠ q1Vertex b m := by
    intro h
    apply hx₁
    apply embedLe_injective b m₀ m hm
    rw [← embedLe_q1Vertex b m₀ m hm] at h
    exact h
  have hx2 : x ≠ q2Vertex b m := by
    intro h
    apply hx₂
    apply embedLe_injective b m₀ m hm
    rw [← embedLe_q2Vertex b m₀ m hm] at h
    exact h
  have hweak := hu.2.2 (tentFunction b m x) (tentFunction_inEnergyDom hb m x)
    (tentFunction_q1Fractal_eq_zero hb m hx1) (tentFunction_q2Fractal_eq_zero hb m hx2)
  have hpair := energyForm_tentFunction hb m x hu.1.2
  rw [← restrictStar_tentFunction hb m x, energyForm_comm] at hpair
  have hint_eq : ∫ p, f p * tentFunction b m x p ∂(selfSimilarMeasure b) =
      (renormConst b) ^ (-(m : ℤ)) * (bdDeg b m x : ℝ) *
        graphLaplacian b m (restrictStar u ∘ toVertexStar b m) x := by
    linarith [hweak, hpair]
  have hmass : ∫ p, tentFunction b m x p ∂(selfSimilarMeasure b) =
      ((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m) :=
    integral_tentFunction_interior hb m x hx1 hx2
  rw [hint_eq, hmass, bdDeg_interior b m x hx1 hx2]
  have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hb2 : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have hr : (0 : ℝ) < renormConst b := renormConst_pos hb
  rw [Nat.cast_add, div_zpow, zpow_neg, zpow_neg, div_inv_eq_mul]
  dsimp only [m, hm, x]
  field_simp [hb1.ne', hb2.ne', hr.ne']
  rw [← Nat.cast_add, zpow_natCast]
  push_cast
  ring

/-- Density of interior vertices $V_* \setminus V_0$ in $K_b$. -/
private theorem denseRange_interiorStar {b : ℕ} (hb : 1 ≤ b) :
    DenseRange (fun p : {q : BDVertexStar b // q ≠ q1Star b ∧ q ≠ q2Star b} ↦
      (p.1 : BubbleDiamondFractal b)) := by
  have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
  rw [denseRange_iff_closure_range] at hdense ⊢
  ext z
  simp only [Set.mem_univ, iff_true]
  have hz : z ∈ closure (Set.range UniformSpace.Completion.coe') := by
    rw [hdense]; trivial
  refine closure_minimal ?_ isClosed_closure hz
  rintro _ ⟨q, rfl⟩
  have hq12_ne : (q1Fractal b) ≠ (q2Fractal b) := by
    rw [q1Fractal_def, q2Fractal_def, ne_eq, UniformSpace.Completion.coe_inj,
      ← toVertexStar_q1Vertex b 0, ← toVertexStar_q2Vertex b 0]
    exact fun h ↦ q1Vertex_ne_q2Vertex b 0 (toVertexStar_injective b 0 h)
  have hdist12 : 0 < dist (q1Fractal b) (q2Fractal b) := dist_pos.mpr hq12_ne
  by_cases hq1 : q = q1Star b
  · subst hq1
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨D, hDpos, hD⟩ := exists_dist_bound hb
    have hr_pos : 0 < renormConst b := renormConst_pos hb
    have hr_lt_one : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hDpos) hr_lt_one
    let w : Fin (N + 1) → Fin (b + 2) := fun _ ↦ ⟨b, by omega⟩
    let v : BDVertexStar b := toVertexStar b (N + 1) (wordMapVertex b (N + 1) w (q2Vertex b 0))
    have hv_eq : (v : BubbleDiamondFractal b) =
        wordMap b (List.ofFn w) (q2Fractal b) := by
      dsimp only [v]
      rw [toVertexStar_wordMapVertex, toVertexStar_q2Vertex, q2Fractal_def, wordMap_coe hb]
    have hq1_word : ∀ k : ℕ,
        q1Star b = wordMapStar b (List.replicate k ⟨b, by omega⟩) (q1Star b) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          calc
            q1Star b = cellMapStar b ⟨b, by omega⟩ (q1Star b) := by
              conv_lhs => rw [← toVertexStar_q1Vertex b 1]
              conv_rhs => rw [← toVertexStar_q1Vertex b 0]
              change toVertexStar b 1 (cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0)) = _
              rw [← cellMapStar_toVertexStar]
            _ = cellMapStar b ⟨b, by omega⟩
                  (wordMapStar b (List.replicate k ⟨b, by omega⟩) (q1Star b)) := by
              conv_lhs => rw [ih]
            _ = wordMapStar b (List.replicate (k + 1) ⟨b, by omega⟩) (q1Star b) := rfl
    have hq1_eq : q1Fractal b =
        wordMap b (List.ofFn w) (q1Fractal b) := by
      have hrep : List.ofFn w = List.replicate (N + 1) ⟨b, by omega⟩ := by
        simp [w, List.replicate_succ]
      rw [q1Fractal_def, hrep]
      conv_lhs => rw [hq1_word (N + 1)]
      rw [wordMap_coe hb]
    have hdist_v : dist (q1Fractal b) (v : BubbleDiamondFractal b) ≤
        (renormConst b) ^ (N + 1) * dist (q1Fractal b) (q2Fractal b) := by
      conv_lhs => rw [hq1_eq, hv_eq]
      calc
        dist (wordMap b (List.ofFn w) (q1Fractal b)) (wordMap b (List.ofFn w) (q2Fractal b)) ≤
            (renormConst b) ^ (List.ofFn w).length * dist (q1Fractal b) (q2Fractal b) :=
          wordMap_dist_le hb _ _ _
        _ = (renormConst b) ^ (N + 1) * dist (q1Fractal b) (q2Fractal b) := by simp
    have hpow_lt : (renormConst b) ^ (N + 1) < 1 := pow_lt_one₀ hr_pos.le hr_lt_one (by omega)
    have hv1 : v ≠ q1Star b := by
      rw [← toVertexStar_q1Vertex b (N + 1)]
      intro h
      have hv_eq := toVertexStar_injective b (N + 1) h
      have hne : ∀ (k : ℕ) (wk : Fin k → Fin (b + 2)),
          (∀ j, wk j = ⟨b, by omega⟩) →
          wordMapVertex b k wk (q2Vertex b 0) ≠ q1Vertex b k := by
        intro k
        induction k with
        | zero => intro _ _; exact (q1Vertex_ne_q2Vertex b 0).symm
        | succ k ih =>
            intro wk hwk
            change cellMap b k (wk 0) (wordMapVertex b k (Fin.tail wk) (q2Vertex b 0)) ≠
              cellMap b k ⟨b, by omega⟩ (q1Vertex b k)
            rw [hwk 0]
            exact fun heq ↦
              ih (Fin.tail wk) (fun j ↦ hwk j.succ) (cellMap_injective b k ⟨b, by omega⟩ heq)
      exact hne (N + 1) w (fun _ ↦ rfl) hv_eq
    have hv2 : v ≠ q2Star b := by
      intro h
      have hdist_eq : dist (q1Fractal b) (v : BubbleDiamondFractal b) =
          dist (q1Fractal b) (q2Fractal b) := by
        rw [q2Fractal_def, h]
      have hlt : dist (q1Fractal b) (q2Fractal b) < dist (q1Fractal b) (q2Fractal b) := by
        calc
          dist (q1Fractal b) (q2Fractal b) = dist (q1Fractal b) (v : BubbleDiamondFractal b) :=
            hdist_eq.symm
          _ ≤ (renormConst b) ^ (N + 1) * dist (q1Fractal b) (q2Fractal b) := hdist_v
          _ < 1 * dist (q1Fractal b) (q2Fractal b) :=
            mul_lt_mul_of_pos_right hpow_lt hdist12
          _ = dist (q1Fractal b) (q2Fractal b) := one_mul _
      exact lt_irrefl _ hlt
    refine ⟨(v : BubbleDiamondFractal b), ⟨⟨v, hv1, hv2⟩, rfl⟩, ?_⟩
    calc
      dist (q1Fractal b) (v : BubbleDiamondFractal b) ≤
          (renormConst b) ^ (N + 1) * dist (q1Fractal b) (q2Fractal b) := hdist_v
      _ ≤ (renormConst b) ^ N * D := by
        refine mul_le_mul ?_ (hD _ _) dist_nonneg (pow_nonneg hr_pos.le N)
        exact pow_le_pow_of_le_one hr_pos.le hr_lt_one.le (Nat.le_succ N)
      _ < (ε / D) * D := mul_lt_mul_of_pos_right hN hDpos
      _ = ε := div_mul_cancel₀ ε hDpos.ne'
  · by_cases hq2 : q = q2Star b
    · subst hq2
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨D, hDpos, hD⟩ := exists_dist_bound hb
      have hr_pos : 0 < renormConst b := renormConst_pos hb
      have hr_lt_one : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hDpos) hr_lt_one
      let w : Fin (N + 1) → Fin (b + 2) := fun _ ↦ ⟨b + 1, by omega⟩
      let v : BDVertexStar b := toVertexStar b (N + 1) (wordMapVertex b (N + 1) w (q1Vertex b 0))
      have hv_eq : (v : BubbleDiamondFractal b) =
          wordMap b (List.ofFn w) (q1Fractal b) := by
        dsimp only [v]
        rw [toVertexStar_wordMapVertex, toVertexStar_q1Vertex, q1Fractal_def, wordMap_coe hb]
      have hq2_word : ∀ k : ℕ,
          q2Star b = wordMapStar b (List.replicate k ⟨b + 1, by omega⟩) (q2Star b) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
            calc
              q2Star b = cellMapStar b ⟨b + 1, by omega⟩ (q2Star b) := by
                conv_lhs => rw [← toVertexStar_q2Vertex b 1]
                conv_rhs => rw [← toVertexStar_q2Vertex b 0]
                change toVertexStar b 1 (cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0)) = _
                rw [← cellMapStar_toVertexStar]
              _ = cellMapStar b ⟨b + 1, by omega⟩
                    (wordMapStar b (List.replicate k ⟨b + 1, by omega⟩) (q2Star b)) := by
                conv_lhs => rw [ih]
              _ = wordMapStar b (List.replicate (k + 1) ⟨b + 1, by omega⟩) (q2Star b) := rfl
      have hq2_eq : q2Fractal b =
          wordMap b (List.ofFn w) (q2Fractal b) := by
        have hrep : List.ofFn w = List.replicate (N + 1) ⟨b + 1, by omega⟩ := by
          simp [w, List.replicate_succ]
        rw [q2Fractal_def, hrep]
        conv_lhs => rw [hq2_word (N + 1)]
        rw [wordMap_coe hb]
      have hdist_v : dist (q2Fractal b) (v : BubbleDiamondFractal b) ≤
          (renormConst b) ^ (N + 1) * dist (q2Fractal b) (q1Fractal b) := by
        conv_lhs => rw [hq2_eq, hv_eq]
        calc
          dist (wordMap b (List.ofFn w) (q2Fractal b)) (wordMap b (List.ofFn w) (q1Fractal b)) ≤
              (renormConst b) ^ (List.ofFn w).length * dist (q2Fractal b) (q1Fractal b) :=
            wordMap_dist_le hb _ _ _
          _ = (renormConst b) ^ (N + 1) * dist (q2Fractal b) (q1Fractal b) := by simp
      have hpow_lt : (renormConst b) ^ (N + 1) < 1 := pow_lt_one₀ hr_pos.le hr_lt_one (by omega)
      have hv2 : v ≠ q2Star b := by
        rw [← toVertexStar_q2Vertex b (N + 1)]
        intro h
        have hv_eq := toVertexStar_injective b (N + 1) h
        have hne : ∀ (k : ℕ) (wk : Fin k → Fin (b + 2)),
            (∀ j, wk j = ⟨b + 1, by omega⟩) →
            wordMapVertex b k wk (q1Vertex b 0) ≠ q2Vertex b k := by
          intro k
          induction k with
          | zero => intro _ _; exact q1Vertex_ne_q2Vertex b 0
          | succ k ih =>
              intro wk hwk
              change cellMap b k (wk 0) (wordMapVertex b k (Fin.tail wk) (q1Vertex b 0)) ≠
                cellMap b k ⟨b + 1, by omega⟩ (q2Vertex b k)
              rw [hwk 0]
              exact fun heq ↦
                ih (Fin.tail wk) (fun j ↦ hwk j.succ)
                  (cellMap_injective b k ⟨b + 1, by omega⟩ heq)
        exact hne (N + 1) w (fun _ ↦ rfl) hv_eq
      have hv1 : v ≠ q1Star b := by
        intro h
        have hdist_eq : dist (q2Fractal b) (v : BubbleDiamondFractal b) =
            dist (q2Fractal b) (q1Fractal b) := by
          rw [q1Fractal_def, h]
        have hdist21 : 0 < dist (q2Fractal b) (q1Fractal b) := dist_pos.mpr hq12_ne.symm
        have hlt : dist (q2Fractal b) (q1Fractal b) < dist (q2Fractal b) (q1Fractal b) := by
          calc
            dist (q2Fractal b) (q1Fractal b) = dist (q2Fractal b) (v : BubbleDiamondFractal b) :=
              hdist_eq.symm
            _ ≤ (renormConst b) ^ (N + 1) * dist (q2Fractal b) (q1Fractal b) := hdist_v
            _ < 1 * dist (q2Fractal b) (q1Fractal b) :=
              mul_lt_mul_of_pos_right hpow_lt hdist21
            _ = dist (q2Fractal b) (q1Fractal b) := one_mul _
        exact lt_irrefl _ hlt
      refine ⟨(v : BubbleDiamondFractal b), ⟨⟨v, hv1, hv2⟩, rfl⟩, ?_⟩
      calc
        dist (q2Fractal b) (v : BubbleDiamondFractal b) ≤
            (renormConst b) ^ (N + 1) * dist (q2Fractal b) (q1Fractal b) := hdist_v
        _ ≤ (renormConst b) ^ N * D := by
          refine mul_le_mul ?_ (hD _ _) dist_nonneg (pow_nonneg hr_pos.le N)
          exact pow_le_pow_of_le_one hr_pos.le hr_lt_one.le (Nat.le_succ N)
        _ < (ε / D) * D := mul_lt_mul_of_pos_right hN hDpos
        _ = ε := div_mul_cancel₀ ε hDpos.ne'
    · exact subset_closure ⟨⟨q, hq1, hq2⟩, rfl⟩

/-- Uniqueness of the weak Laplacian $\Delta u$ on $K_b$. -/
theorem HasWeakLaplacian.unique {b : ℕ} (hb : 1 ≤ b)
    {u f₁ f₂ : BubbleDiamondFractal b → ℝ}
    (hf₁ : HasWeakLaplacian b u f₁) (hf₂ : HasWeakLaplacian b u f₂) :
    f₁ = f₂ := by
  refine (denseRange_interiorStar hb).equalizer hf₁.2.1 hf₂.2.1 (funext fun x ↦ ?_)
  rcases x with ⟨q, hq1, hq2⟩
  dsimp only [Function.comp_apply]
  refine Quotient.inductionOn q (fun ⟨m₀, x₀⟩ hq1 hq2 ↦ ?_) hq1 hq2
  have hx1 : x₀ ≠ q1Vertex b m₀ := fun h ↦
    hq1 (by rw [← toVertexStar_q1Vertex b m₀, ← h]; rfl)
  have hx2 : x₀ ≠ q2Vertex b m₀ := fun h ↦
    hq2 (by rw [← toVertexStar_q2Vertex b m₀, ← h]; rfl)
  exact tendsto_nhds_unique
    (weakLaplacian_pointwise hb hf₁ m₀ x₀ hx1 hx2)
    (weakLaplacian_pointwise hb hf₂ m₀ x₀ hx1 hx2)

/-- Canonical weak Laplacian $\Delta u : K_b \to \mathbb{R}$, equal to the unique continuous
function $f$ satisfying `HasWeakLaplacian b u f` when $u \in \mathrm{dom}\,\Delta$, and
$0$ otherwise. -/
def weakLaplacian (b : ℕ) (u : BubbleDiamondFractal b → ℝ) :
    BubbleDiamondFractal b → ℝ :=
  by
    classical
    exact if h : ∃ f, HasWeakLaplacian b u f then Classical.choose h else 0

theorem HasWeakLaplacian.eq_weakLaplacian {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hf : HasWeakLaplacian b u f) :
    weakLaplacian b u = f := by
  classical
  have hex : ∃ f', HasWeakLaplacian b u f' := ⟨f, hf⟩
  unfold weakLaplacian
  split_ifs
  exact HasWeakLaplacian.unique hb (Classical.choose_spec hex) hf

theorem hasWeakLaplacian_weakLaplacian {b : ℕ}
    {u f : BubbleDiamondFractal b → ℝ} (hf : HasWeakLaplacian b u f) :
    HasWeakLaplacian b u (weakLaplacian b u) := by
  classical
  have hex : ∃ f', HasWeakLaplacian b u f' := ⟨f, hf⟩
  unfold weakLaplacian
  split_ifs
  exact Classical.choose_spec hex

theorem hasWeakLaplacian_zero {b : ℕ} (hb : 1 ≤ b) (c : ℝ) :
    HasWeakLaplacian b (fun _ ↦ c) 0 := by
  refine ⟨⟨continuous_const, ⟨0, ?_⟩⟩, continuous_const, fun g hg _ _ ↦ ?_⟩
  · rintro _ ⟨ℓ, rfl⟩
    rw [energySeq_def, graphEnergyLevel_def]
    simp [restrictStar]
  · have hE0 : energyForm b (restrictStar (fun _ ↦ c)) (restrictStar g) = 0 := by
      have hseq : ∀ ℓ, energyFormLevel b ℓ (restrictStar (fun _ ↦ c) ∘ toVertexStar b ℓ)
          (restrictStar g ∘ toVertexStar b ℓ) = 0 := fun ℓ ↦ by
        simp [energyFormLevel_eq_sum, restrictStar]
      have ht1 := tendsto_atTop_ciSup
        (energySeq_monotone hb (restrictStar (fun _ ↦ c) + restrictStar g))
        (by
          rcases hg.2 with ⟨M, hM⟩
          refine ⟨M, ?_⟩
          rintro _ ⟨ℓ, rfl⟩
          have h1 := hM (Set.mem_range_self ℓ)
          rw [energySeq_def, graphEnergyLevel_def] at h1 ⊢
          dsimp only [Function.comp_apply] at h1
          simp only [Function.comp_apply, Pi.add_apply, restrictStar]
          convert h1 using 2
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          dsimp only [restrictStar]
          ring)
      have ht2 := tendsto_atTop_ciSup
        (energySeq_monotone hb (restrictStar (fun _ ↦ c) - restrictStar g))
        (by
          rcases hg.2 with ⟨M, hM⟩
          refine ⟨M, ?_⟩
          rintro _ ⟨ℓ, rfl⟩
          have h1 := hM (Set.mem_range_self ℓ)
          rw [energySeq_def, graphEnergyLevel_def] at h1 ⊢
          dsimp only [Function.comp_apply] at h1
          simp only [Function.comp_apply, Pi.sub_apply, restrictStar]
          convert h1 using 2
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          dsimp only [restrictStar]
          ring)
      have hlim : Tendsto
          (fun ℓ ↦ energyFormLevel b ℓ (restrictStar (fun _ ↦ c) ∘ toVertexStar b ℓ)
            (restrictStar g ∘ toVertexStar b ℓ))
          atTop (𝓝 (energyForm b (restrictStar (fun _ ↦ c)) (restrictStar g))) := by
        have hcomb := (tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (ht1.sub ht2)
        refine hcomb.congr fun ℓ ↦ ?_
        rw [energyFormLevel_def, energySeq_def, energySeq_def]
        rfl
      simp_rw [hseq] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    simp [hE0]

theorem hasWeakLaplacian_harmonicBasis01 {b : ℕ} (hb : 1 ≤ b) :
    HasWeakLaplacian b (harmonicBasis01 b) 0 := by
  refine ⟨tentFunction_inEnergyDom hb 0 (q1Vertex b 0), continuous_const, fun g hg hq1 hq2 ↦ ?_⟩
  rw [harmonicBasis01_def, restrictStar_tentFunction hb 0 _, energyForm_harmonicExtStar hb 0 _ hg.2]
  have h0 : energyFormLevel b 0 (fun y ↦ if y = q1Vertex b 0 then 1 else 0)
      (restrictStar g ∘ toVertexStar b 0) = 0 := by
    rw [energyFormLevel_eq_sum]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun e _ ↦ ?_))
    have hsrc : (restrictStar g ∘ toVertexStar b 0) (bdSrc b 0 e) = 0 := by
      change g (toVertexStar b 0 (q1Vertex b 0) : BubbleDiamondFractal b) = 0
      rw [toVertexStar_q1Vertex]
      exact hq1
    have hdst : (restrictStar g ∘ toVertexStar b 0) (bdDst b 0 e) = 0 := by
      change g (toVertexStar b 0 (q2Vertex b 0) : BubbleDiamondFractal b) = 0
      rw [toVertexStar_q2Vertex]
      exact hq2
    rw [hsrc, hdst]
    ring
  simp [h0]

theorem hasWeakLaplacian_harmonicBasis02 {b : ℕ} (hb : 1 ≤ b) :
    HasWeakLaplacian b (harmonicBasis02 b) 0 := by
  refine ⟨tentFunction_inEnergyDom hb 0 (q2Vertex b 0), continuous_const, fun g hg hq1 hq2 ↦ ?_⟩
  rw [harmonicBasis02_def, restrictStar_tentFunction hb 0 _, energyForm_harmonicExtStar hb 0 _ hg.2]
  have h0 : energyFormLevel b 0 (fun y ↦ if y = q2Vertex b 0 then 1 else 0)
      (restrictStar g ∘ toVertexStar b 0) = 0 := by
    rw [energyFormLevel_eq_sum]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun e _ ↦ ?_))
    have hsrc : (restrictStar g ∘ toVertexStar b 0) (bdSrc b 0 e) = 0 := by
      change g (toVertexStar b 0 (q1Vertex b 0) : BubbleDiamondFractal b) = 0
      rw [toVertexStar_q1Vertex]
      exact hq1
    have hdst : (restrictStar g ∘ toVertexStar b 0) (bdDst b 0 e) = 0 := by
      change g (toVertexStar b 0 (q2Vertex b 0) : BubbleDiamondFractal b) = 0
      rw [toVertexStar_q2Vertex]
      exact hq2
    rw [hsrc, hdst]
    ring
  simp [h0]

end Papers.arxiv_2411_16881
