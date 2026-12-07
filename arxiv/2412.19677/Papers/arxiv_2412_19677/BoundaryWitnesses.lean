module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2412_19677.InjectivityAlgebra
public import Papers.arxiv_2412_19677.LagrangianDuality

/-!
# Source Discrepancy Witnesses and Sharp Boundary Counterexamples

Formalizes genuine-carrier witnesses documenting mathematical boundary conditions in Mihailo
Stojnic, *"Deep ReLU networks -- injectivity capacity upper bounds"*, `arXiv:2412.19677v1`
(see `README.md`, `## Formalization Notes`):

1. **Unconstrained random dual outer infimum (`(eq:ta16)`, `(eq:3layta16)`, `(eq:plta16)`)**:
   Without operator-norm ball constraints on `(z, t)`, on the positive-probability Gaussian event
   `unbddDualEvent2` (`h^{(2)}_0 < -2 √m₀ - 2 ‖g^{(2)}‖₂`), sending `z = c e₀` (`c → +∞`) with
   `t = 0` drives the inner spherical supremum of `phiRd2` to `-∞`, motivating the operator-norm
   ball regularizations `fRd2Ball`, `fRd3Ball`, and `fRdLifted2AtRBall`.
2. **Prefactor `1 / √n` on `max(z, 0)ᵀ h^{(2)}` in `(eq:plta16)` (Section 4, L2153–2160)**:
   At `(m₀, m₁, m₂) = (4, 1, 1)` with unit `x`, `z = ![1]`, `t = ![0]`, `y₁ = ![1]`, `y₂ = ![1/2]`,
   the literal unscaled expression `phiRd2Unscaled` has Gaussian variance `13 / 4`, whereas
   `phiRd2` (retaining `(√m₀)⁻¹` from `(eq:ta16)`) has variance `5 / 2 = 2 (1 + r² / m₀)`,
   matching the variance gap `1 + r² / n = 5 / 4` in `(eq:plta16)`.
3. **Finite-`n` weak injectivity at `(n, m₁, m₂) = (1, 2, 2)` (Section 3.1, Lemma 1, L1206–1224)**:
   On the open orthant cone `weakInjCounterexampleCone` of Gaussian measure `1 / 64 > 0`, Layer 1
   is globally injective and `0 < fRp2 .weak (W 0) (W 1)`, yet `xBar = ![1]` collides with a
   distinct negative input `x`, illustrating why weak injectivity holds asymptotically as `n → ∞`
   (proved in `isTypicallyInjectiveByMode_two_of_fRp2_pos`) rather than pointwise at fixed `n`.
4. **Shared first-layer active support `S₁ = S₂` in `(eq:ex1a4a0a2)`–`(eq:ex1a4a0a3)` (Section 2,
   L1098–1108)**: When two distinct inputs activate the same first-layer support (`S_{d₁} = S_{d₂}
   = ∅`), the paired block matrix `[M | -M]` has rank at most `n < 2 n` (`n ≥ 1`), unconditionally
   refuting `(eq:ex1a4a0a3)`. At `(n, m₁, m₂) = (2, 2, 3)` (using a rank-1 `3 × 2` matrix `A₂`
   with `|S₀| = 3 < 2 n = 4`), `|S₀|` can also exceed `min(|S₁|, |S₂|)`. `SubspaceInjectivity.lean`
   instead separates inputs directly on `V₁ ⊔ V₂` of dimension at most `2 n`.
5. **Inner minimization printed as `\max` in `(eq:hrd9)`, `(eq:hrd11)`, `(eq:plhrd9)`**:
   `fq1InnerObj 0 1 1 1` and `fq2InnerObj 0 1` are unbounded above on `ℝ`.
6. **Subscript `\gamma` vs. `\gamma_2` in `(eq:3layhrd16)`–`(eq:3layhrd17)`**: replacing
   `\gamma_2` by `\gamma` in `-\gamma r₂² / r` differs from `rdtKernel3` (`γ ≠ γ₂`, `r, r₂ ≠ 0`).
7. **Signs and omitted variance gap in `(eq:pl3layhrd19)`–`(eq:pl3layhrd20)`**: at `l = 2`, the
   literal printed multi-layer partially lifted kernel differs strictly from `plRdtKernel2`.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2412_19677

/-! ### 1. Gaussian interval helpers and unconstrained `phiRd2` unboundedness below -/

private lemma gaussianReal_zero_one_real_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1).real (Set.Ioo a b) := by
  have hac := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hne_zero : gaussianReal 0 1 (Set.Ioo a b) ≠ 0 :=
    fun h0 ↦ hvol_pos.ne' (hac h0)
  exact ENNReal.toReal_pos hne_zero (measure_ne_top _ _)

private lemma gaussianReal_zero_one_real_Iio_pos (c : ℝ) :
    0 < (gaussianReal 0 1).real (Set.Iio c) := by
  have hsub : Set.Ioo (c - 1) c ⊆ Set.Iio c := fun _ hx ↦ hx.2
  exact (gaussianReal_zero_one_real_Ioo_pos (by linarith)).trans_le (measureReal_mono hsub)

private lemma gaussianReal_zero_one_real_Iio_eq_Ioi :
    (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
  simpa [Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, hpre] using
    congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi (0 : ℝ))) hmap

private lemma gaussianReal_zero_one_real_Ioi_eq_half :
    (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
  have hzero : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
    have hac := gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    simp [Measure.real, hac Real.volume_singleton]
  have hunion : Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
      iff_true]
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
  have hd1 : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := Set.disjoint_singleton_right.mpr (by simp)
  have hd2 : Disjoint (Set.Iio (0 : ℝ) ∪ {0}) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h2 h1,
      Set.disjoint_singleton_left.mpr (by simp)⟩
  have htot : (gaussianReal 0 1).real (Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ)) = 1 := by
    rw [hunion]; simp [Measure.real]
  rw [measureReal_union hd2 measurableSet_Ioi,
    measureReal_union hd1 (measurableSet_singleton 0),
    gaussianReal_zero_one_real_Iio_eq_Ioi, hzero, add_zero] at htot
  linarith

private lemma gaussianReal_zero_one_real_Iio_eq_half :
    (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) = 1 / 2 := by
  rw [gaussianReal_zero_one_real_Iio_eq_Ioi, gaussianReal_zero_one_real_Ioi_eq_half]

private lemma euclNorm_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    euclNorm (fun i ↦ u i - v i) ≤ euclNorm u + euclNorm v := by
  have hcs := abs_sum_mul_le_euclNorm u v
  have hneg : -(euclNorm u * euclNorm v) ≤ ∑ i : Fin d, u i * v i := neg_le_of_abs_le hcs
  have hsq : euclNorm (fun i ↦ u i - v i) ^ 2 ≤ (euclNorm u + euclNorm v) ^ 2 := by
    rw [euclNorm_sq, add_sq, euclNorm_sq, euclNorm_sq]
    have hexp : (∑ i : Fin d, (u i - v i) ^ 2) =
        (∑ i : Fin d, u i ^ 2) - 2 * (∑ i : Fin d, u i * v i) + (∑ i : Fin d, v i ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hsum_nn : 0 ≤ euclNorm u + euclNorm v := add_nonneg (euclNorm_nonneg u) (euclNorm_nonneg v)
  nlinarith [euclNorm_nonneg (fun i ↦ u i - v i)]

private lemma euclNorm_single_one {d : ℕ} [NeZero d] :
    euclNorm (Pi.single (0 : Fin d) (1 : ℝ)) = 1 := by
  rw [euclNorm_def]
  simp [Pi.single_apply]

private lemma threshold_pos_of_neZero (mode : InjectivityMode) (m₀ : ℕ) [NeZero m₀] :
    0 < mode.threshold m₀ := by
  have hm₀ : 0 < m₀ := NeZero.pos m₀
  cases mode <;> simp <;> omega

public section

/-- Gaussian dual event `{G | h^{(2)}_0 < -2 √m₀ - 2 ‖g^{(2)}‖₂}` on which the unconstrained
outer infimum of `fRd2` (`(eq:ta16)`) is unbounded below. -/
def unbddDualEvent2 (m₀ m₁ m₂ : ℕ) [NeZero m₁] : Set (GaussianDual2 m₀ m₁ m₂) :=
  {G | G.2.2.2 0 < -2 * √(m₀ : ℝ) - 2 * euclNorm G.2.1}

theorem unbddDualEvent2_def (m₀ m₁ m₂ : ℕ) [NeZero m₁] :
    unbddDualEvent2 m₀ m₁ m₂ = {G | G.2.2.2 0 < -2 * √(m₀ : ℝ) - 2 * euclNorm G.2.1} := by
  unfold unbddDualEvent2; rfl

@[simp]
theorem mem_unbddDualEvent2_iff {m₀ m₁ m₂ : ℕ} [NeZero m₁] (G : GaussianDual2 m₀ m₁ m₂) :
    G ∈ unbddDualEvent2 m₀ m₁ m₂ ↔ G.2.2.2 0 < -2 * √(m₀ : ℝ) - 2 * euclNorm G.2.1 := by
  rw [unbddDualEvent2_def, Set.mem_ofPred_eq]

/-- `unbddDualEvent2 m₀ m₁ m₂` has strictly positive standard Gaussian probability for all
dimensions `m₀, m₁, m₂` with `m₁ > 0`. -/
theorem measureReal_unbddDualEvent2_pos (m₀ m₁ m₂ : ℕ) [NeZero m₁] :
    0 < (gaussianDual2Measure m₀ m₁ m₂).real (unbddDualEvent2 m₀ m₁ m₂) := by
  let S₂ : Set (Fin m₂ → ℝ) := Set.univ.pi fun _ : Fin m₂ ↦ Set.Ioo (-1 : ℝ) 1
  let c : ℝ := -2 * √(m₀ : ℝ) - 2 * √(m₂ : ℝ)
  let S₄ : Set (Fin m₁ → ℝ) :=
    Set.univ.pi fun i : Fin m₁ ↦ if i = 0 then Set.Iio c else Set.univ
  let C : Set (GaussianDual2 m₀ m₁ m₂) :=
    (Set.univ : Set (Fin m₁ → ℝ)) ×ˢ (S₂ ×ˢ ((Set.univ : Set (Fin m₀ → ℝ)) ×ˢ S₄))
  have hsub : C ⊆ unbddDualEvent2 m₀ m₁ m₂ := by
    rintro ⟨g₁, g₂, h₁, h₂⟩ ⟨_, hg₂, _, hh₂⟩
    rw [mem_unbddDualEvent2_iff]
    have hg₂_sq : euclNorm g₂ ^ 2 ≤ (m₂ : ℝ) := by
      rw [euclNorm_sq]
      calc ∑ j : Fin m₂, g₂ j ^ 2
        _ ≤ ∑ _ : Fin m₂, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := hg₂ j (Set.mem_univ j)
            nlinarith [hj.1, hj.2]
        _ = (m₂ : ℝ) := by simp
    have hg₂_le : euclNorm g₂ ≤ √(m₂ : ℝ) := by
      rw [← Real.sqrt_sq (euclNorm_nonneg g₂)]
      exact Real.sqrt_le_sqrt hg₂_sq
    have hh₂0 : h₂ 0 < c := by
      simpa [S₄] using hh₂ (0 : Fin m₁) (Set.mem_univ (0 : Fin m₁))
    linarith
  have hS₂_pos : 0 < (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1).real S₂ := by
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    have hp : 0 < (gaussianReal 0 1).real (Set.Ioo (-1 : ℝ) 1) :=
      gaussianReal_zero_one_real_Ioo_pos (by norm_num)
    exact Finset.prod_pos fun _ _ ↦ by simpa [Measure.real] using hp
  have hS₄_pos : 0 < (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).real S₄ := by
    rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi; simpa [Measure.real] using gaussianReal_zero_one_real_Iio_pos c
    · simp [hi]
  have hC_eq : (gaussianDual2Measure m₀ m₁ m₂).real C =
      (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1).real S₂ *
        (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).real S₄ := by
    rw [gaussianDual2Measure_def]
    simp [C, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  exact (mul_pos hS₂_pos hS₄_pos).trans_le (hC_eq ▸ measureReal_mono hsub)

/-- On `unbddDualEvent2 m₀ m₁ m₂`, the inner spherical supremum of `phiRd2` achieves arbitrarily
negative values under the unconstrained outer domain `(euclNorm x = 1, fInj mode m₀ t < 0)`. -/
theorem exists_sSup_phiRd2_lt_of_mem_unbddDualEvent2 (mode : InjectivityMode)
    {m₀ m₁ m₂ : ℕ} [NeZero m₀] [NeZero m₁] [NeZero m₂]
    {G : GaussianDual2 m₀ m₁ m₂} (hG : G ∈ unbddDualEvent2 m₀ m₁ m₂) (B : ℝ) :
    ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ fInj mode m₀ t < 0 ∧
      sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂} < B := by
  rw [mem_unbddDualEvent2_iff] at hG
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (NeZero.pos m₀)
  have hsm₀_pos : 0 < √(m₀ : ℝ) := Real.sqrt_pos.mpr hm₀_pos
  have hinv_pos : 0 < (√(m₀ : ℝ))⁻¹ := inv_pos.mpr hsm₀_pos
  let x : Fin m₀ → ℝ := Pi.single 0 1
  let t : Fin m₂ → ℝ := 0
  let c : ℝ := max 1 (euclNorm G.1 + G.2.2.1 0 - B + 1)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let z : Fin m₁ → ℝ := c • Pi.single 0 1
  have hx_norm : euclNorm x = 1 := euclNorm_single_one
  have ht_inj : fInj mode m₀ t < 0 := by
    rw [fInj_lt_zero_iff]
    have h0 : activeSupportCard (0 : Fin m₂ → ℝ) = 0 := by simp [activeSupportCard_def]
    rw [h0]
    exact threshold_pos_of_neZero mode m₀
  refine ⟨x, z, t, hx_norm, ht_inj, ?_⟩
  rw [sSup_phiRd2_eq]
  have hz_norm : euclNorm z = c := by
    rw [euclNorm_smul, abs_of_pos hc_pos, euclNorm_single_one, mul_one]
  have hrelu_z : reluVec z = z := by
    ext i
    rw [reluVec_apply]
    by_cases hi : i = 0
    · subst hi; simp [z, relu_of_nonneg hc_pos.le]
    · simp [z, hi, relu_of_nonneg]
  have ht1 : euclNorm (fun i ↦ G.1 i - z i) ≤ euclNorm G.1 + c :=
    (euclNorm_sub_le G.1 z).trans (by rw [hz_norm])
  have ht2 : (∑ a : Fin m₀, x a * G.2.2.1 a) = G.2.2.1 0 := by
    simp [x, Pi.single_apply]
  have ht3 : euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) = c * euclNorm G.2.1 := by
    rw [hrelu_z, hz_norm]
    have heq : (fun j : Fin m₂ ↦ c * G.2.1 j - t j) = c • G.2.1 := by
      ext j; simp [t]
    rw [heq, euclNorm_smul, abs_of_pos hc_pos]
  have ht4 : (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) = c * G.2.2.2 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [z, relu_of_nonneg hc_pos.le]
    · intro i _ hi; simp [z, hi, relu_of_nonneg]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hscaled : (√(m₀ : ℝ))⁻¹ * G.2.2.2 0 < -2 - 2 * ((√(m₀ : ℝ))⁻¹ * euclNorm G.2.1) := by
    have hmul := mul_lt_mul_of_pos_left hG hinv_pos
    have hcancel : (√(m₀ : ℝ))⁻¹ * (-2 * √(m₀ : ℝ) - 2 * euclNorm G.2.1) =
        -2 - 2 * ((√(m₀ : ℝ))⁻¹ * euclNorm G.2.1) := by
      field_simp [hsm₀_pos.ne']
    linarith
  have hgnn : 0 ≤ (√(m₀ : ℝ))⁻¹ * euclNorm G.2.1 := mul_nonneg hinv_pos.le (euclNorm_nonneg _)
  have hc_ge : euclNorm G.1 + G.2.2.1 0 - B + 1 ≤ c := le_max_right _ _
  rw [ht2, ht3, ht4]
  nlinarith

/-- Corollary: for every `G ∈ unbddDualEvent2 m₀ m₁ m₂`, the outer minimization set defining
`fRd2 mode G` is not bounded below in `ℝ`. -/
theorem not_bddBelow_phiRd2_innerSup_of_mem_unbddDualEvent2 (mode : InjectivityMode)
    {m₀ m₁ m₂ : ℕ} [NeZero m₀] [NeZero m₁] [NeZero m₂]
    {G : GaussianDual2 m₀ m₁ m₂} (hG : G ∈ unbddDualEvent2 m₀ m₁ m₂) :
    ¬ BddBelow {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ fInj mode m₀ t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂}} := by
  rintro ⟨L, hL⟩
  obtain ⟨x, z, t, hx, ht, hlt⟩ := exists_sSup_phiRd2_lt_of_mem_unbddDualEvent2 mode hG (L - 1)
  have hge := hL ⟨x, z, t, hx, ht, rfl⟩
  linarith

end

/-! ### 2. Variance mismatch for literal unscaled `phiRd2Unscaled` in `(eq:plta16)` -/

private lemma memLp_eval_zero_mul {m : ℕ} [NeZero m] (c : ℝ) :
    MemLp (fun g : Fin m → ℝ ↦ g 0 * c) 2 (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  have heval : MemLp (Function.eval (0 : Fin m)) 2
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) 0)
  exact heval.mul_const c

private lemma variance_eval_zero_mul {m : ℕ} [NeZero m] (c : ℝ) :
    Var[fun g : Fin m → ℝ ↦ g 0 * c; Measure.pi fun _ : Fin m ↦ gaussianReal 0 1] = c ^ 2 := by
  rw [variance_mul_const]
  have hmp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) (0 : Fin m)
  have hmap : Var[id; (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (Function.eval 0)] =
      Var[Function.eval (0 : Fin m); Measure.pi fun _ : Fin m ↦ gaussianReal 0 1] :=
    variance_map aemeasurable_id hmp.measurable.aemeasurable
  rw [hmp.map_eq, variance_id_gaussianReal] at hmap
  simp [← hmap]

private lemma variance_linear_gaussianDual2 {m₀ m₁ m₂ : ℕ}
    [NeZero m₀] [NeZero m₁] [NeZero m₂] (a b c d e : ℝ) :
    Var[fun G : GaussianDual2 m₀ m₁ m₂ ↦
      G.1 0 * a + (G.2.1 0 * b + (G.2.2.1 0 * c + G.2.2.2 0 * d)) + e;
      gaussianDual2Measure m₀ m₁ m₂] = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  let μ₁ := Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1
  let μ₂ := Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1
  let μ₃ := Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1
  let μ₄ := Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1
  have hmp_fst {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (ν₁ : Measure α) (ν₂ : Measure β) [IsProbabilityMeasure ν₂] :
      MeasurePreserving Prod.fst (ν₁.prod ν₂) ν₁ :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have hmp_snd {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (ν₁ : Measure α) (ν₂ : Measure β) [IsProbabilityMeasure ν₁] [SFinite ν₂] :
      MeasurePreserving Prod.snd (ν₁.prod ν₂) ν₂ :=
    ⟨measurable_snd, Measure.snd_prod⟩
  have hL₁ : MemLp (fun g : Fin m₁ → ℝ ↦ g 0 * a) 2 μ₁ := memLp_eval_zero_mul a
  have hL₂ : MemLp (fun g : Fin m₂ → ℝ ↦ g 0 * b) 2 μ₂ := memLp_eval_zero_mul b
  have hL₃ : MemLp (fun g : Fin m₀ → ℝ ↦ g 0 * c) 2 μ₃ := memLp_eval_zero_mul c
  have hL₄ : MemLp (fun g : Fin m₁ → ℝ ↦ g 0 * d) 2 μ₄ := memLp_eval_zero_mul d
  have hL₃₄ : MemLp (fun p : (Fin m₀ → ℝ) × (Fin m₁ → ℝ) ↦ p.1 0 * c + p.2 0 * d)
      2 (μ₃.prod μ₄) :=
    (hL₃.comp_measurePreserving (hmp_fst μ₃ μ₄)).add
      (hL₄.comp_measurePreserving (hmp_snd μ₃ μ₄))
  have hL₂₃₄ : MemLp (fun p : (Fin m₂ → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ) ↦
      p.1 0 * b + (p.2.1 0 * c + p.2.2 0 * d)) 2 (μ₂.prod (μ₃.prod μ₄)) :=
    (hL₂.comp_measurePreserving (hmp_fst μ₂ (μ₃.prod μ₄))).add
      (hL₃₄.comp_measurePreserving (hmp_snd μ₂ (μ₃.prod μ₄)))
  have hL₁₂₃₄ : MemLp (fun G : GaussianDual2 m₀ m₁ m₂ ↦
      G.1 0 * a + (G.2.1 0 * b + (G.2.2.1 0 * c + G.2.2.2 0 * d)))
      2 (μ₁.prod (μ₂.prod (μ₃.prod μ₄))) :=
    (hL₁.comp_measurePreserving (hmp_fst μ₁ (μ₂.prod (μ₃.prod μ₄)))).add
      (hL₂₃₄.comp_measurePreserving (hmp_snd μ₁ (μ₂.prod (μ₃.prod μ₄))))
  rw [gaussianDual2Measure_def, variance_add_const hL₁₂₃₄.aestronglyMeasurable e,
    variance_add_prod hL₁ hL₂₃₄, variance_add_prod hL₂ hL₃₄, variance_add_prod hL₃ hL₄]
  simp only [μ₁, μ₂, μ₃, μ₄, variance_eval_zero_mul]
  ring

private lemma euclNorm_reluVec_singleton_one :
    euclNorm (reluVec (![(1 : ℝ)] : Fin 1 → ℝ)) = 1 := by
  rw [euclNorm_def]
  simp [reluVec_apply, relu_def]

public section

/-- At `(m₀, m₁, m₂) = (4, 1, 1)` with `x = ![1, 0, 0, 0]`, `z = ![1]`, `t = ![0]`, `y₁ = ![1]`,
`y₂ = ![1 / 2]`, the literal unscaled expression `phiRd2Unscaled` from `(eq:plta16)` has variance
`13 / 4`. -/
theorem variance_phiRd2Unscaled_four_one_one :
    Var[fun G : GaussianDual2 4 1 1 ↦
      phiRd2Unscaled G ![1, 0, 0, 0] ![1] ![0] ![1] ![1 / 2];
      gaussianDual2Measure 4 1 1] = 13 / 4 := by
  have hfun : (fun G : GaussianDual2 4 1 1 ↦
      phiRd2Unscaled G ![1, 0, 0, 0] ![1] ![0] ![1] ![1 / 2]) =
      fun G ↦ G.1 0 * 1 + (G.2.1 0 * (1 / 2) + (G.2.2.1 0 * 1 + G.2.2.2 0 * 1)) + (-1) := by
    ext G
    rw [phiRd2Unscaled_def, euclNorm_reluVec_singleton_one, Fin.sum_univ_four]
    simp [relu_def]
    ring
  rw [hfun, variance_linear_gaussianDual2]
  norm_num

/-- At the same point `(m₀, m₁, m₂) = (4, 1, 1)`, the normalized objective `phiRd2` (retaining
`(√m₀)⁻¹` on `max(z, 0)ᵀ h^{(2)}` from `(eq:ta16)`) has variance `5 / 2 = 2 * (1 + r² / 4)`,
matching the variance gap `1 + r² / n = 5 / 4` in `(eq:plta16)` whereas `phiRd2Unscaled` does
not. -/
theorem variance_phiRd2_four_one_one :
    Var[fun G : GaussianDual2 4 1 1 ↦
      phiRd2 G ![1, 0, 0, 0] ![1] ![0] ![1] ![1 / 2];
      gaussianDual2Measure 4 1 1] = 5 / 2 := by
  have hsqrt4 : (√((4 : ℕ) : ℝ))⁻¹ = 1 / 2 := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hfun : (fun G : GaussianDual2 4 1 1 ↦
      phiRd2 G ![1, 0, 0, 0] ![1] ![0] ![1] ![1 / 2]) =
      fun G ↦ G.1 0 * 1 + (G.2.1 0 * (1 / 2) + (G.2.2.1 0 * 1 + G.2.2.2 0 * (1 / 2))) +
        (-1) := by
    ext G
    rw [phiRd2_def, euclNorm_reluVec_singleton_one, hsqrt4, Fin.sum_univ_four]
    simp [relu_def]
    ring
  rw [hfun, variance_linear_gaussianDual2]
  norm_num

/-- Combined comparison showing `Var[phiRd2Unscaled] = 13 / 4 ≠ 5 / 2 = 2 * (1 + r² / 4) =
Var[phiRd2]` at `(m₀, m₁, m₂) = (4, 1, 1)` and `r = ‖max(![1], 0)‖₂ = 1`. -/
theorem variance_phiRd2Unscaled_ne_two_mul_primalVar :
    let x : Fin 4 → ℝ := ![1, 0, 0, 0]
    let z : Fin 1 → ℝ := ![1]
    let t : Fin 1 → ℝ := ![0]
    let y₁ : Fin 1 → ℝ := ![1]
    let y₂ : Fin 1 → ℝ := ![1 / 2]
    let r : ℝ := euclNorm (reluVec z)
    Var[fun G ↦ phiRd2Unscaled G x z t y₁ y₂; gaussianDual2Measure 4 1 1] = 13 / 4 ∧
      Var[fun G ↦ phiRd2 G x z t y₁ y₂; gaussianDual2Measure 4 1 1] = 2 * (1 + r ^ 2 / 4) ∧
      Var[fun G ↦ phiRd2Unscaled G x z t y₁ y₂; gaussianDual2Measure 4 1 1] ≠
        2 * (1 + r ^ 2 / 4) := by
  dsimp only
  rw [euclNorm_reluVec_singleton_one, variance_phiRd2Unscaled_four_one_one,
    variance_phiRd2_four_one_one]
  norm_num

end

/-! ### 3. Finite-`n` weak-injectivity counterexample at `(n, m₁, m₂) = (1, 2, 2)` -/

private lemma coord_abs_le_euclNorm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ euclNorm v := by
  have hsq : v i ^ 2 ≤ euclNorm v ^ 2 := by
    rw [euclNorm_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (euclNorm_nonneg v)]
  exact Real.sqrt_le_sqrt hsq

public section

/-- Concrete 2-layer architecture dimensions `(1, 2, 2)` for the finite-`n` weak-injectivity
counterexample. -/
abbrev arch122 : Fin 3 → ℕ := fun j ↦ if j.val = 0 then 1 else 2

theorem arch122_eq_vec : arch122 = ![1, 2, 2] := by
  ext j; fin_cases j <;> rfl

/-- Open sign-orthant cone of 2-layer weight chains for `arch122 = ![1, 2, 2]` on which Layer 1 is
globally injective and `0 < fRp2 .weak (W 0) (W 1)`, yet `xBar = ![1]` is not uniquely recovered. -/
def weakInjCounterexampleCone :
    Set ((l : Fin 2) → Matrix (Fin (arch122 l.succ)) (Fin (arch122 l.castSucc)) ℝ) :=
  {W | 0 < W 0 0 0 ∧ W 0 1 0 < 0 ∧ 0 < W 1 0 0 ∧ 0 < W 1 0 1 ∧ W 1 1 0 < 0 ∧ W 1 1 1 < 0}

theorem weakInjCounterexampleCone_def :
    weakInjCounterexampleCone =
      {W | 0 < W 0 0 0 ∧ W 0 1 0 < 0 ∧ 0 < W 1 0 0 ∧ 0 < W 1 0 1 ∧
        W 1 1 0 < 0 ∧ W 1 1 1 < 0} := by
  unfold weakInjCounterexampleCone; rfl

@[simp]
theorem mem_weakInjCounterexampleCone_iff
    (W : (l : Fin 2) → Matrix (Fin (arch122 l.succ)) (Fin (arch122 l.castSucc)) ℝ) :
    W ∈ weakInjCounterexampleCone ↔
      0 < W 0 0 0 ∧ W 0 1 0 < 0 ∧ 0 < W 1 0 0 ∧ 0 < W 1 0 1 ∧
        W 1 1 0 < 0 ∧ W 1 1 1 < 0 := by
  rw [weakInjCounterexampleCone_def, Set.mem_ofPred_eq]

/-- Exact Gaussian probability `1 / 64` of `weakInjCounterexampleCone` under
`matrixChainMeasure arch122 (fun _ ↦ 1)`. -/
theorem measureReal_weakInjCounterexampleCone_eq :
    (matrixChainMeasure arch122 (fun _ ↦ 1)).real weakInjCounterexampleCone = 1 / 64 := by
  let S₀ : Set (Matrix (Fin 2) (Fin 1) ℝ) := {A | 0 < A 0 0 ∧ A 1 0 < 0}
  let S₁ : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {A | 0 < A 0 0 ∧ 0 < A 0 1 ∧ A 1 0 < 0 ∧ A 1 1 < 0}
  let F : (l : Fin 2) → Set (Matrix (Fin (arch122 l.succ)) (Fin (arch122 l.castSucc)) ℝ) :=
    Fin.cases S₀ (Fin.cases S₁ (fun i ↦ i.elim0))
  have hF0 : F 0 = S₀ := rfl
  have hF1 : F 1 = S₁ := rfl
  have hcone : weakInjCounterexampleCone = Set.univ.pi F := by
    ext W
    rw [mem_weakInjCounterexampleCone_iff, Set.mem_univ_pi, Fin.forall_fin_two, hF0, hF1]
    change _ ↔ (0 < W 0 0 0 ∧ W 0 1 0 < 0) ∧
      (0 < W 1 0 0 ∧ 0 < W 1 0 1 ∧ W 1 1 0 < 0 ∧ W 1 1 1 < 0)
    tauto
  have hS₀ : (stdGaussianMatrix 2 1).real S₀ = 1 / 4 := by
    let P₀ : Set (Fin 2 × Fin 1 → ℝ) :=
      Set.univ.pi fun p ↦ if p.1 = 0 then Set.Ioi (0 : ℝ) else Set.Iio (0 : ℝ)
    have hP₀_meas : MeasurableSet P₀ := MeasurableSet.univ_pi fun p ↦ by
      by_cases hp : p.1 = 0 <;> simp [hp, measurableSet_Ioi, measurableSet_Iio]
    have hmp₀ := measurePreserving_entry_stdGaussianMatrix 2 1
    have hpre₀ : S₀ = (fun G : Matrix (Fin 2) (Fin 1) ℝ ↦ fun p : Fin 2 × Fin 1 ↦ G p.1 p.2) ⁻¹'
        P₀ := by
      ext A
      simp [S₀, P₀, Prod.forall, Fin.forall_fin_two, Fin.forall_fin_one]
    rw [hpre₀, Measure.real, ← Measure.map_apply hmp₀.measurable hP₀_meas, hmp₀.map_eq,
      Measure.pi_pi, ENNReal.toReal_prod]
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_one]
    change (gaussianReal 0 1).real (Set.Ioi 0) * (gaussianReal 0 1).real (Set.Iio 0) = 1 / 4
    rw [gaussianReal_zero_one_real_Ioi_eq_half, gaussianReal_zero_one_real_Iio_eq_half]
    norm_num
  have hS₁ : (stdGaussianMatrix 2 2).real S₁ = 1 / 16 := by
    let P₁ : Set (Fin 2 × Fin 2 → ℝ) :=
      Set.univ.pi fun p ↦ if p.1 = 0 then Set.Ioi (0 : ℝ) else Set.Iio (0 : ℝ)
    have hP₁_meas : MeasurableSet P₁ := MeasurableSet.univ_pi fun p ↦ by
      by_cases hp : p.1 = 0 <;> simp [hp, measurableSet_Ioi, measurableSet_Iio]
    have hmp₁ := measurePreserving_entry_stdGaussianMatrix 2 2
    have hpre₁ : S₁ = (fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ fun p : Fin 2 × Fin 2 ↦ G p.1 p.2) ⁻¹'
        P₁ := by
      ext A
      simp [S₁, P₁, Prod.forall, Fin.forall_fin_two, and_assoc]
    rw [hpre₁, Measure.real, ← Measure.map_apply hmp₁.measurable hP₁_meas, hmp₁.map_eq,
      Measure.pi_pi, ENNReal.toReal_prod]
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two]
    change ((gaussianReal 0 1).real (Set.Ioi 0) * (gaussianReal 0 1).real (Set.Ioi 0)) *
      ((gaussianReal 0 1).real (Set.Iio 0) * (gaussianReal 0 1).real (Set.Iio 0)) = 1 / 16
    rw [gaussianReal_zero_one_real_Ioi_eq_half, gaussianReal_zero_one_real_Iio_eq_half]
    norm_num
  rw [hcone, matrixChainMeasure_def, Measure.real, Measure.pi_pi, ENNReal.toReal_prod,
    Fin.prod_univ_two, hF0, hF1]
  have h0 : (scaledGaussianMatrix (arch122 ((0 : Fin 2).succ))
      (arch122 ((0 : Fin 2).castSucc)) 1 S₀).toReal = 1 / 4 := by
    dsimp [arch122]; simpa [Measure.real, scaledGaussianMatrix_one] using hS₀
  have h1 : (scaledGaussianMatrix (arch122 ((1 : Fin 2).succ))
      (arch122 ((1 : Fin 2).castSucc)) 1 S₁).toReal = 1 / 16 := by
    dsimp [arch122]; simpa [Measure.real, scaledGaussianMatrix_one] using hS₁
  rw [h0, h1]
  norm_num

/-- `weakInjCounterexampleCone` has strictly positive Gaussian probability. -/
theorem measureReal_weakInjCounterexampleCone_pos :
    0 < (matrixChainMeasure arch122 (fun _ ↦ 1)).real weakInjCounterexampleCone := by
  rw [measureReal_weakInjCounterexampleCone_eq]
  norm_num

/-- Every `W ∈ weakInjCounterexampleCone` has a globally injective first-layer ReLU subnetwork. -/
theorem injective_layer1_of_mem_weakInjCounterexampleCone
    {W : (l : Fin 2) → Matrix (Fin (arch122 l.succ)) (Fin (arch122 l.castSucc)) ℝ}
    (hW : W ∈ weakInjCounterexampleCone) :
    Function.Injective
      (reluNet (fun j : Fin 2 ↦ arch122 j.castSucc) (fun l : Fin 1 ↦ W l.castSucc)) := by
  rw [mem_weakInjCounterexampleCone_iff] at hW
  rcases hW with ⟨ha, hb, _, _, _, _⟩
  intro x₁ x₂ heq
  have hnet (x : Fin 1 → ℝ) :
      reluNet (fun j : Fin 2 ↦ arch122 j.castSucc) (fun l : Fin 1 ↦ W l.castSucc) x =
        reluVec ((W 0).mulVec x) := by
    rw [reluNet_succ]
    simp [reluNet_zero]
  rw [hnet x₁, hnet x₂] at heq
  have hc0 : relu (W 0 0 0 * x₁ 0) = relu (W 0 0 0 * x₂ 0) := by
    have h := congrFun heq 0
    dsimp [arch122] at h
    simpa [reluVec_apply, Matrix.mulVec, dotProduct] using h
  have hc1 : relu (W 0 1 0 * x₁ 0) = relu (W 0 1 0 * x₂ 0) := by
    have h := congrFun heq 1
    dsimp [arch122] at h
    simpa [reluVec_apply, Matrix.mulVec, dotProduct] using h
  rw [relu_def, relu_def] at hc0 hc1
  ext i; fin_cases i
  by_cases h1 : 0 ≤ x₁ 0
  · have hp1 : 0 ≤ W 0 0 0 * x₁ 0 := mul_nonneg ha.le h1
    have hn1 : W 0 1 0 * x₁ 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le h1
    rw [max_eq_left hp1] at hc0
    rw [max_eq_right hn1] at hc1
    by_cases h2 : 0 ≤ x₂ 0
    · have hp2 : 0 ≤ W 0 0 0 * x₂ 0 := mul_nonneg ha.le h2
      rw [max_eq_left hp2] at hc0
      exact mul_left_cancel₀ ha.ne' hc0
    · push Not at h2
      have hn2 : 0 < W 0 1 0 * x₂ 0 := mul_pos_of_neg_of_neg hb h2
      rw [max_eq_left hn2.le] at hc1
      linarith
  · push Not at h1
    have hn1 : 0 < W 0 1 0 * x₁ 0 := mul_pos_of_neg_of_neg hb h1
    rw [max_eq_left hn1.le] at hc1
    by_cases h2 : 0 ≤ x₂ 0
    · have hn2 : W 0 1 0 * x₂ 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le h2
      rw [max_eq_right hn2] at hc1
      linarith
    · push Not at h2
      have hn2 : 0 < W 0 1 0 * x₂ 0 := mul_pos_of_neg_of_neg hb h2
      rw [max_eq_left hn2.le] at hc1
      exact mul_left_cancel₀ hb.ne hc1

/-- Every `W ∈ weakInjCounterexampleCone` satisfies `0 < fRp2 .weak (W 0) (W 1)`. -/
theorem fRp2_weak_pos_of_mem_weakInjCounterexampleCone
    {W : (l : Fin 2) → Matrix (Fin (arch122 l.succ)) (Fin (arch122 l.castSucc)) ℝ}
    (hW : W ∈ weakInjCounterexampleCone) :
    0 < fRp2 .weak (W 0) (W 1) := by
  rw [mem_weakInjCounterexampleCone_iff] at hW
  rcases hW with ⟨ha, hb, hc, hd, _, _⟩
  rw [fRp2_eq_sInf_norm]
  dsimp [arch122] at W ha hb hc hd ⊢
  simp only [Nat.cast_one, Real.sqrt_one, inv_one, one_mul]
  let δ : ℝ := min (min (W 0 0 0 / 2) (W 1 0 0 * (W 0 0 0 / 2)))
    (min ((-W 0 1 0) / 2) (W 1 0 1 * ((-W 0 1 0) / 2)))
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min (by linarith) (mul_pos hc (by linarith)))
      (lt_min (by linarith) (mul_pos hd (by linarith)))
  let S : Set ℝ := {v : ℝ | ∃ (x : Fin 1 → ℝ) (z : Fin 2 → ℝ) (t : Fin 2 → ℝ),
    euclNorm x = 1 ∧ fInj .weak 1 t < 0 ∧
    v = euclNorm ((W 0).mulVec x - z) + euclNorm ((W 1).mulVec (reluVec z) - t)}
  have hSne : S.Nonempty := by
    refine ⟨_, ![1], 0, 0, ?_, ?_, rfl⟩
    · rw [euclNorm_def]; simp
    · rw [fInj_lt_zero_iff]; simp [activeSupportCard_def]
  refine hδ_pos.trans_le (le_csInf hSne ?_)
  rintro v ⟨x, z, t, hx, ht, rfl⟩
  have hx_abs : |x 0| = 1 := by
    have hsq := euclNorm_sq x
    rw [hx, one_pow, Fin.sum_univ_one] at hsq
    simpa [Real.sqrt_sq_eq_abs] using (congrArg Real.sqrt hsq).symm
  have ht0 : t 0 ≤ 0 := by
    rw [fInj_lt_zero_iff, InjectivityMode.threshold_weak, Nat.lt_one_iff,
      activeSupportCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ht
    exact le_of_not_gt (ht (Finset.mem_univ 0))
  have hterm2_ge : W 1 0 0 * relu (z 0) + W 1 0 1 * relu (z 1) ≤
      euclNorm ((W 1).mulVec (reluVec z) - t) := by
    have hcoord := coord_abs_le_euclNorm ((W 1).mulVec (reluVec z) - t) 0
    have hexp : ((W 1).mulVec (reluVec z) - t) 0 =
        W 1 0 0 * relu (z 0) + W 1 0 1 * relu (z 1) - t 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, reluVec_apply]
    have hnn : 0 ≤ W 1 0 0 * relu (z 0) + W 1 0 1 * relu (z 1) :=
      add_nonneg (mul_nonneg hc.le (relu_nonneg _)) (mul_nonneg hd.le (relu_nonneg _))
    calc W 1 0 0 * relu (z 0) + W 1 0 1 * relu (z 1)
        ≤ ((W 1).mulVec (reluVec z) - t) 0 := by linarith
      _ ≤ |((W 1).mulVec (reluVec z) - t) 0| := le_abs_self _
      _ ≤ euclNorm ((W 1).mulVec (reluVec z) - t) := hcoord
  rcases eq_or_eq_neg_of_abs_eq hx_abs with hx1 | hxm1
  · have hmul0 : (W 0).mulVec x 0 = W 0 0 0 := by
      simp [Matrix.mulVec, dotProduct, hx1]
    by_cases hz0 : z 0 ≤ W 0 0 0 / 2
    · have hc0 := coord_abs_le_euclNorm ((W 0).mulVec x - z) 0
      have hge : W 0 0 0 / 2 ≤ euclNorm ((W 0).mulVec x - z) :=
        calc W 0 0 0 / 2 ≤ ((W 0).mulVec x - z) 0 := by simp [Pi.sub_apply]; linarith
          _ ≤ |((W 0).mulVec x - z) 0| := le_abs_self _
          _ ≤ euclNorm ((W 0).mulVec x - z) := hc0
      have hδ_le : δ ≤ W 0 0 0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [euclNorm_nonneg ((W 1).mulVec (reluVec z) - t)]
    · push Not at hz0
      have hrz0 : W 0 0 0 / 2 ≤ relu (z 0) := by
        rw [relu_of_nonneg (by linarith)]; exact hz0.le
      have hge : W 1 0 0 * (W 0 0 0 / 2) ≤ W 1 0 0 * relu (z 0) + W 1 0 1 * relu (z 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hrz0 hc.le, mul_nonneg hd.le (relu_nonneg (z 1))]
      have hδ_le : δ ≤ W 1 0 0 * (W 0 0 0 / 2) := (min_le_left _ _).trans (min_le_right _ _)
      linarith [euclNorm_nonneg ((W 0).mulVec x - z)]
  · have hmul1 : (W 0).mulVec x 1 = -W 0 1 0 := by
      simp [Matrix.mulVec, dotProduct, hxm1]
    by_cases hz1 : z 1 ≤ (-W 0 1 0) / 2
    · have hc1 := coord_abs_le_euclNorm ((W 0).mulVec x - z) 1
      have hge : (-W 0 1 0) / 2 ≤ euclNorm ((W 0).mulVec x - z) :=
        calc (-W 0 1 0) / 2 ≤ ((W 0).mulVec x - z) 1 := by simp [Pi.sub_apply]; linarith
          _ ≤ |((W 0).mulVec x - z) 1| := le_abs_self _
          _ ≤ euclNorm ((W 0).mulVec x - z) := hc1
      have hδ_le : δ ≤ (-W 0 1 0) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [euclNorm_nonneg ((W 1).mulVec (reluVec z) - t)]
    · push Not at hz1
      have hrz1 : (-W 0 1 0) / 2 ≤ relu (z 1) := by
        rw [relu_of_nonneg (by linarith)]; exact hz1.le
      have hge : W 1 0 1 * ((-W 0 1 0) / 2) ≤ W 1 0 0 * relu (z 0) + W 1 0 1 * relu (z 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hrz1 hd.le, mul_nonneg hc.le (relu_nonneg (z 0))]
      have hδ_le : δ ≤ W 1 0 1 * ((-W 0 1 0) / 2) := (min_le_right _ _).trans (min_le_right _ _)
      linarith [euclNorm_nonneg ((W 0).mulVec x - z)]

/-- Yet for every `W ∈ weakInjCounterexampleCone`, the fixed generative input `xBar = ![1]`
collides with a distinct negative input `x ≠ ![1]` under `reluNet arch122 W`. -/
theorem exists_ne_and_reluNet_eq_of_mem_weakInjCounterexampleCone
    {W : (l : Fin 2) → Matrix (Fin (arch122 l.succ)) (Fin (arch122 l.castSucc)) ℝ}
    (hW : W ∈ weakInjCounterexampleCone) :
    ∃ x : Fin 1 → ℝ, x ≠ ![1] ∧ reluNet arch122 W x = reluNet arch122 W ![1] := by
  rw [mem_weakInjCounterexampleCone_iff] at hW
  rcases hW with ⟨ha, hb, hc, hd, he, hf⟩
  let r : ℝ := -(W 1 0 0 * W 0 0 0) / (W 1 0 1 * (-W 0 1 0))
  have hden_pos : 0 < W 1 0 1 * (-W 0 1 0) := mul_pos hd (neg_pos.mpr hb)
  have hr_neg : r < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hc ha)) hden_pos
  refine ⟨![r], ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp only [Matrix.cons_val_zero] at h0
    linarith
  · have hnet (v : Fin 1 → ℝ) :
        reluNet arch122 W v = reluVec ((W 1).mulVec (reluVec ((W 0).mulVec v))) := by
      rw [reluNet_succ, reluNet_succ]
      simp [reluNet_zero]
    rw [hnet ![r], hnet ![1]]
    dsimp [arch122] at W ha hb hc hd he hf ⊢
    have hu_one : reluVec ((W 0).mulVec (![1] : Fin 1 → ℝ)) = ![W 0 0 0, 0] := by
      rw [funext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp [reluVec_apply, Matrix.mulVec, dotProduct, relu_of_nonneg ha.le]
      · simp [reluVec_apply, Matrix.mulVec, dotProduct, relu_of_nonpos hb.le]
    have hbr_pos : 0 < W 0 1 0 * r := mul_pos_of_neg_of_neg hb hr_neg
    have hbr_eq : W 0 1 0 * r = (W 1 0 0 * W 0 0 0) / W 1 0 1 := by
      dsimp [r]
      have hb_ne : W 0 1 0 ≠ 0 := hb.ne
      have hd_ne : W 1 0 1 ≠ 0 := hd.ne'
      field_simp
    have hu_r : reluVec ((W 0).mulVec (![r] : Fin 1 → ℝ)) =
        ![0, (W 1 0 0 * W 0 0 0) / W 1 0 1] := by
      rw [funext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · have har : W 0 0 0 * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hr_neg.le
        simp [reluVec_apply, Matrix.mulVec, dotProduct, relu_of_nonpos har]
      · rw [reluVec_apply]
        have hdot : (W 0).mulVec (![r] : Fin 1 → ℝ) 1 = W 0 1 0 * r := by
          simp [Matrix.mulVec, dotProduct]
        rw [hdot, relu_of_nonneg hbr_pos.le, hbr_eq]
        simp
    rw [hu_one, hu_r, funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have hcancel : W 1 0 1 * (W 1 0 0 * W 0 0 0 / W 1 0 1) = W 1 0 0 * W 0 0 0 :=
        mul_div_cancel₀ _ hd.ne'
      rw [reluVec_apply, reluVec_apply]
      have hd1 : (W 1).mulVec (![0, (W 1 0 0 * W 0 0 0) / W 1 0 1] : Fin 2 → ℝ) 0 =
          W 1 0 0 * W 0 0 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcancel]
      have hd2 : (W 1).mulVec (![W 0 0 0, 0] : Fin 2 → ℝ) 0 = W 1 0 0 * W 0 0 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hd1, hd2]
    · have hn_one : W 1 1 0 * W 0 0 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg he.le ha.le
      have hq_pos : 0 ≤ (W 1 0 0 * W 0 0 0) / W 1 0 1 := div_nonneg (mul_nonneg hc.le ha.le) hd.le
      have hn_r : W 1 1 1 * ((W 1 0 0 * W 0 0 0) / W 1 0 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hf.le hq_pos
      rw [reluVec_apply, reluVec_apply]
      have hd1 : (W 1).mulVec (![0, (W 1 0 0 * W 0 0 0) / W 1 0 1] : Fin 2 → ℝ) 1 =
          W 1 1 1 * ((W 1 0 0 * W 0 0 0) / W 1 0 1) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hd2 : (W 1).mulVec (![W 0 0 0, 0] : Fin 2 → ℝ) 1 = W 1 1 0 * W 0 0 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hd1, hd2, relu_of_nonpos hn_r, relu_of_nonpos hn_one]

end

/-! ### 4. Shared Layer-1 active support (`S₁ = S₂`) counterexamples to `(eq:ex1a4a0a2)`–`(a3)` -/

private lemma activeSupportCard_eq_of_forall_pos {d : ℕ} (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) :
    activeSupportCard v = d := by
  rw [activeSupportCard_def]
  have hf : (Finset.univ.filter fun i : Fin d ↦ 0 < v i) = Finset.univ := by
    ext i; simp [hv i]
  simp [hf]

public section

/-- Concrete 2-layer architecture dimensions `(2, 2, 3)` for the shared Layer-1 active-support
counterexample to `(eq:ex1a4a0a2)`. -/
abbrev arch223 : Fin 3 → ℕ := fun j ↦ if j.val = 2 then 3 else 2

theorem arch223_eq_vec : arch223 = ![2, 2, 3] := by
  ext j; fin_cases j <;> rfl

/-- When two inputs share the same Layer-1 active support (`S₁ = S₂`), the paired column-block
matrix `[M | -M]` in `(eq:ex1a4a0a3)` (`M = A^{(2)}_{S₀, S₁} A^{(1)}_{S₁, :} ∈ ℝ^{k × n}`) has
rank at most `n`. -/
theorem rank_fromCols_neg_le {k n : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) :
    (Matrix.fromCols M (-M)).rank ≤ n := by
  let P : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (-1 : Matrix (Fin n) (Fin n) ℝ)
  have hfac : Matrix.fromCols M (-M) = M * P := by
    simp [P, Matrix.mul_fromCols]
  rw [hfac]
  exact (Matrix.rank_mul_le_left M P).trans (Matrix.rank_le_width M)

/-- For `1 ≤ n`, `(Matrix.fromCols M (-M)).rank < 2 * n`, refuting `(eq:ex1a4a0a3)` (`rank ≥ 2 n`)
whenever two distinct inputs share the same Layer-1 active support `S₁ = S₂`. -/
theorem rank_fromCols_neg_lt_two_mul {k n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin k) (Fin n) ℝ) :
    (Matrix.fromCols M (-M)).rank < 2 * n := by
  have hle := rank_fromCols_neg_le M
  omega

/-- Explicit `(n, m₁, m₂) = (2, 2, 3)` witness (using a rank-1 `3 × 2` matrix `A₂` with
`|S₀| = 3 < 2 n = 4`) where two distinct inputs `x₁ ≠ x₂` share the same Layer-1 active support
`S₁ = S₂`: both Layer-1 post-activations have support size `2`,
`reluNet arch223 W x₁ = reluNet arch223 W x₂`, and the shared output has active support size
`3 > min 2 2`. -/
theorem exists_same_layer1_support_card_gt_min :
    ∃ (W : (l : Fin 2) → Matrix (Fin (arch223 l.succ)) (Fin (arch223 l.castSucc)) ℝ)
      (x₁ x₂ : Fin 2 → ℝ),
      x₁ ≠ x₂ ∧
      reluNet arch223 W x₁ = reluNet arch223 W x₂ ∧
      (∀ i : Fin 2, 0 < (W 0).mulVec x₁ i ↔ 0 < (W 0).mulVec x₂ i) ∧
      min (activeSupportCard (reluVec ((W 0).mulVec x₁)))
        (activeSupportCard (reluVec ((W 0).mulVec x₂))) <
        activeSupportCard (reluNet arch223 W x₁) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let W : (l : Fin 2) → Matrix (Fin (arch223 l.succ)) (Fin (arch223 l.castSucc)) ℝ :=
    Fin.cases A₁ (Fin.cases A₂ (fun i ↦ i.elim0))
  have hW0 : W 0 = A₁ := rfl
  have hW1 : W 1 = A₂ := rfl
  let x₁ : Fin 2 → ℝ := ![2, 1]
  let x₂ : Fin 2 → ℝ := ![1, 2]
  have hx_ne : x₁ ≠ x₂ := by
    intro h
    have h0 := congrFun h 0
    simp [x₁, x₂] at h0
  have hmul₁ : (W 0).mulVec x₁ = ![2, 1] := by rw [hW0]; simp [A₁, x₁]
  have hmul₂ : (W 0).mulVec x₂ = ![1, 2] := by rw [hW0]; simp [A₁, x₂]
  have hu₁ : reluVec ((W 0).mulVec x₁) = ![2, 1] := by
    rw [hmul₁, funext_iff]; dsimp [arch223]; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp [reluVec_apply, relu_def]
  have hu₂ : reluVec ((W 0).mulVec x₂) = ![1, 2] := by
    rw [hmul₂, funext_iff]; dsimp [arch223]; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp [reluVec_apply, relu_def]
  have hmulA₂ (u : Fin 2 → ℝ) (j : Fin 3) : A₂.mulVec u j = u 0 + u 1 := by
    simp [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hout₁ : reluNet arch223 W x₁ = ![3, 3, 3] := by
    rw [reluNet_succ, reluNet_succ]
    simp only [reluNet_zero]
    change reluVec ((W 1).mulVec (reluVec ((W 0).mulVec x₁))) = ![3, 3, 3]
    rw [hu₁, hW1, funext_iff]; dsimp [arch223]
    intro j
    rw [reluVec_apply, hmulA₂, relu_def]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp; norm_num
    · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> simp <;> norm_num
  have hout₂ : reluNet arch223 W x₂ = ![3, 3, 3] := by
    rw [reluNet_succ, reluNet_succ]
    simp only [reluNet_zero]
    change reluVec ((W 1).mulVec (reluVec ((W 0).mulVec x₂))) = ![3, 3, 3]
    rw [hu₂, hW1, funext_iff]; dsimp [arch223]
    intro j
    rw [reluVec_apply, hmulA₂, relu_def]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp; norm_num
    · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> simp <;> norm_num
  refine ⟨W, x₁, x₂, hx_ne, hout₁.trans hout₂.symm, ?_, ?_⟩
  · rw [hmul₁, hmul₂]; dsimp [arch223]; rw [Fin.forall_fin_two]; simp
  · rw [hu₁, hu₂, hout₁]
    have hc1 : activeSupportCard (![(2 : ℝ), 1] : Fin 2 → ℝ) = 2 :=
      activeSupportCard_eq_of_forall_pos _ fun i ↦ by fin_cases i <;> norm_num
    have hc2 : activeSupportCard (![(1 : ℝ), 2] : Fin 2 → ℝ) = 2 :=
      activeSupportCard_eq_of_forall_pos _ fun i ↦ by fin_cases i <;> norm_num
    have hc3 : activeSupportCard (![(3 : ℝ), 3, 3] : Fin 3 → ℝ) = 3 :=
      activeSupportCard_eq_of_forall_pos _ fun i ↦ by fin_cases i <;> norm_num
    rw [hc1, hc2, hc3]
    omega

end

/-! ### 5. Saddle-point sign, index, and optimization-sense discrepancies -/

public section

/-- Literal `\max_{z_i}` in `(eq:hrd9)`, `(eq:hrd11)`, and `(eq:plhrd9)` is unbounded above on
`ℝ` (at `g₁ = 0, h₂ = 1, gbar1 = 1, γ = 1`), whereas the infimum from `(eq:hrd8)` evaluates to
`fq1Bar`. -/
theorem not_bddAbove_fq1InnerObj_zero_one :
    ¬ BddAbove (Set.range (fq1InnerObj 0 1 1 1)) := by
  rintro ⟨M, hM⟩
  let z : ℝ := max 1 (|M| + 1)
  have hz : 0 ≤ z := by positivity
  have hge := hM ⟨z, rfl⟩
  rw [fq1InnerObj_def, relu_of_nonneg hz] at hge
  have hz_ge : |M| + 1 ≤ z := le_max_right _ _
  have h1 : 0 ≤ (0 - z) ^ 2 / (4 * 1) := div_nonneg (sq_nonneg _) (by positivity)
  have h2 : 0 ≤ 1 * z ^ 2 := by positivity
  linarith [le_abs_self M]

/-- Literal `\max_{t_i}` in `(eq:hrd9)` and `(eq:plhrd9)` is unbounded above on `ℝ` (at
`g₂ = 0, ν₁ = 1`), whereas the infimum from `(eq:hrd8)` evaluates to `g₂ ^ 2 + fq2Bar g₂ ν₁`. -/
theorem not_bddAbove_fq2InnerObj_zero_one :
    ¬ BddAbove (Set.range (fq2InnerObj 0 1)) := by
  rintro ⟨M, hM⟩
  let u : ℝ := √(max 1 (|M| + 2))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hge := hM ⟨u, rfl⟩
  rw [fq2InnerObj_def, realSign_of_pos hu_pos] at hge
  have hsq : u ^ 2 = max 1 (|M| + 2) := Real.sq_sqrt (by positivity)
  have h1 : |M| + 2 ≤ (0 - u) ^ 2 := by
    rw [zero_sub, neg_sq, hsq]; exact le_max_right _ _
  linarith [le_abs_self M]

/-- Replacing `\gamma_2` with `\gamma` in `-\gamma_2 r_2^2 / r` in `(eq:3layhrd16)` and
`(eq:3layhrd17)` disagrees with `rdtKernel3` (consistent with `(eq:3layhrd7)` and
`(eq:3layhrd19)`) whenever `r ≠ 0`, `r₂ ≠ 0`, and `γ ≠ γ₂`. -/
theorem rdtKernel3_literalGamma_ne_rdtKernel3 {mode : InjectivityMode}
    {α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ : ℝ}
    (hr : r ≠ 0) (hr₂ : r₂ ≠ 0) (hγ : γ ≠ γ₂) :
    (gbar1 + α₁ * fq1 gbar1 γ - γ * r ^ 2 +
        r * (gbar2 + α₂ * fq1 gbar2 γ₂ - γ * r₂ ^ 2 / r ^ 2) +
        gbar3 + α₃ * (r₂ ^ 2 * fq2 (4 * gbar3 * ν / r₂ ^ 2)) / (4 * gbar3) -
        ν * (2 * (mode.threshold 1 : ℝ) - α₃) - 1) ≠
      rdtKernel3 mode α₁ α₂ α₃ r r₂ gbar1 gbar2 gbar3 ν γ γ₂ := by
  intro heq
  rw [rdtKernel3_def] at heq
  have hdiff : r * (γ * r₂ ^ 2 / r ^ 2) = r * (γ₂ * r₂ ^ 2 / r ^ 2) := by linarith
  have hmul : (γ - γ₂) * (r₂ ^ 2 / r) = 0 := by
    have h1 : r * (γ * r₂ ^ 2 / r ^ 2) - r * (γ₂ * r₂ ^ 2 / r ^ 2) =
        (γ - γ₂) * (r₂ ^ 2 / r) := by
      field_simp [hr]
    linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact hγ (sub_eq_zero.mp h0)
  · exact hr₂ (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0).resolve_right hr))

/-- Literal printed expression of `(eq:pl3layhrd19)`–`(eq:pl3layhrd20)` specialized at `l = 2`
(`d = 0`), with `+` signs on the logarithmic MGF terms and omitting `(c₃ / 2) (1 + r²)`. -/
noncomputable def plRdtKernel2PaperMulti (mode : InjectivityMode)
    (α₁ α₂ c₃ r gbar1 gbar2 ν γ : ℝ) : ℝ :=
  gbar1 + (α₁ / c₃) * Real.log (fq1Lift c₃ gbar1 γ) - γ * r ^ 2 + gbar2 +
    (α₂ / c₃) * Real.log (fq2Lift c₃ r gbar2 (4 * gbar2 * ν / r ^ 2)) -
    ν * (2 * (mode.threshold 1 : ℝ) - α₂) + sphSaddleObj c₃ (gammaSphHat c₃)

theorem plRdtKernel2PaperMulti_def (mode : InjectivityMode)
    (α₁ α₂ c₃ r gbar1 gbar2 ν γ : ℝ) :
    plRdtKernel2PaperMulti mode α₁ α₂ c₃ r gbar1 gbar2 ν γ =
      gbar1 + (α₁ / c₃) * Real.log (fq1Lift c₃ gbar1 γ) - γ * r ^ 2 + gbar2 +
        (α₂ / c₃) * Real.log (fq2Lift c₃ r gbar2 (4 * gbar2 * ν / r ^ 2)) -
        ν * (2 * (mode.threshold 1 : ℝ) - α₂) + sphSaddleObj c₃ (gammaSphHat c₃) := by
  unfold plRdtKernel2PaperMulti; rfl

/-- At `α₁ = 1, α₂ = 1, c₃ = 2, r = 1, gbar1 = 1, gbar2 = 1, ν = 0, γ = 2` (which satisfies
`IsValidPlDual2`), the literal printed `(eq:pl3layhrd19)`–`(eq:pl3layhrd20)` formula at `l = 2`
is strictly smaller than `plRdtKernel2` from `(eq:plhrd16)` / `(eq:plhrd16a0)`. -/
theorem plRdtKernel2PaperMulti_lt_plRdtKernel2 (mode : InjectivityMode) :
    plRdtKernel2PaperMulti mode 1 1 2 1 1 1 0 2 <
      plRdtKernel2 mode 1 1 2 1 1 1 0 2 := by
  rw [plRdtKernel2PaperMulti_def, plRdtKernel2_def]
  have hfq2 : fq2Lift 2 1 1 (4 * 1 * 0 / 1 ^ 2) = 1 := by
    rw [show (4 * 1 * 0 / 1 ^ 2 : ℝ) = 0 by norm_num]
    exact fq2Lift_zero_eq_one (by norm_num)
  have hfq1_pos : 0 < fq1Lift 2 1 2 :=
    fq1Lift_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfq1_le : fq1Lift 2 1 2 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
    fq1Lift_self_le_sqrt_two (by norm_num) (by norm_num)
  have hlog_le : Real.log (fq1Lift 2 1 2) ≤ 1 / 2 := by
    have h1 : Real.log (fq1Lift 2 1 2) ≤ Real.log ((2 : ℝ) ^ (1 / 2 : ℝ)) :=
      Real.log_le_log hfq1_pos hfq1_le
    have h2 : Real.log ((2 : ℝ) ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log 2 :=
      Real.log_rpow (by norm_num) (1 / 2)
    have h3 : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  rw [hfq2, Real.log_one]
  linarith

end

end Papers.arxiv_2412_19677
