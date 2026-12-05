module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.GradientMapping
public import Papers.arxiv_2405_16126.OptimalityCriteria

/-!
# Formalization Note 3 Counterexamples (Appendix G Gradient Mapping)

Machine-checked counterexamples on canonical carriers for verified Appendix G gradient-mapping
discrepancies (`erratum3`) in `main.tex` (`arXiv:2405.16126`).

## Main declarations

- `Papers.arxiv_2405_16126.erratum3_appendixG_constrained_counterexample`,
  `Papers.arxiv_2405_16126.erratum3_appendixG_unconstrained_smoothness_counterexample`: refute
  Appendix G's $\hat{F}(\hat{z}^*) = 0$ and $L$-smoothness claims (`main.tex` L1831–1833).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`) and documented in
`Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`).

## Formalization notes

All statements verified on canonical carriers under standard Lean axioms.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

private noncomputable def quadDiagSaddleObj (b : ℝ) (z : SaddleSpace ℝ ℝ) : ℝ :=
  (b / 2) * z.fst ^ 2 - (b / 2) * z.snd ^ 2

private lemma quadDiagSaddleObj_hasGradientAt (b x y : ℝ) :
    HasGradientAt (quadDiagSaddleObj b) (mkZ (b * x) (-b * y)) (mkZ x y) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨c / (|b| + 1), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hrem : quadDiagSaddleObj b (mkZ x y + h) - quadDiagSaddleObj b (mkZ x y) -
      InnerProductSpace.toDual ℝ (SaddleSpace ℝ ℝ) (mkZ (b * x) (-b * y)) h =
      (b / 2) * (h.fst ^ 2 - h.snd ^ 2) := by
    simp only [InnerProductSpace.toDual_apply_apply, inner_eq, mkZ_fst, mkZ_snd,
      RCLike.inner_apply, conj_trivial, quadDiagSaddleObj]
    change ((b / 2) * (x + h.fst) ^ 2 - (b / 2) * (y + h.snd) ^ 2) -
        ((b / 2) * x ^ 2 - (b / 2) * y ^ 2) -
      (h.fst * (b * x) + h.snd * (-b * y)) = _
    ring
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm : ‖h‖ ^ 2 = h.fst ^ 2 + h.snd ^ 2 := by
    rw [norm_sq_eq h, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hdiff : |h.fst ^ 2 - h.snd ^ 2| ≤ ‖h‖ ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg h.fst], by nlinarith [sq_nonneg h.snd]⟩
  have hbound : (|b| + 1) * ‖h‖ ≤ c := ((lt_div_iff₀' (by positivity)).mp hh).le
  have h2 : |b| * ‖h‖ ^ 2 ≤ c * ‖h‖ := by nlinarith [norm_nonneg h]
  nlinarith [abs_nonneg b, sq_nonneg ‖h‖]

private lemma quadDiagSaddleObj_canonicalSaddleOp (b : ℝ) (z : SaddleSpace ℝ ℝ) :
    canonicalSaddleOp (quadDiagSaddleObj b) z = b • z := by
  have hg := (quadDiagSaddleObj_hasGradientAt b z.fst z.snd).gradient
  rw [mkZ_eta] at hg
  rw [canonicalSaddleOp_def, hg, signFlip_def]
  apply saddleSpace_ext <;> simp

/-- **Note 3a Counterexample (Constrained Appendix G, `main.tex` L1831–1833)**: on
$Z = [0, 1] \times \{0\}$, $F(x, y) = (10, 0)$ ($L = 1/10$), $z_0 = \hat{z}^* = (0, 0)$, $\lambda =
1/10$, $\tau = 1$, $\hat{z}^*$ solves $\mathrm{VI}(Z, \hat{F})$ with $\hat{F}(\hat{z}^*) \ne 0$,
and at $z = (1/2, 0) \in Z$,
$\|\mathscr{F}_1(z)\| = 1/2 > (1/10)\|z - \hat{z}^*\| + \lambda\|z - z_0\|$. -/
theorem erratum3_appendixG_constrained_counterexample :
    let Xset : Set ℝ := Set.Icc (0 : ℝ) 1
    let Yset : Set ℝ := {(0 : ℝ)}
    let Z : Set (SaddleSpace ℝ ℝ) := prodConstraint Xset Yset
    let F : SaddleSpace ℝ ℝ → SaddleSpace ℝ ℝ := fun _ ↦ mkZ 10 0
    let z₀ : SaddleSpace ℝ ℝ := mkZ 0 0
    let zHat : SaddleSpace ℝ ℝ := mkZ 0 0
    let z : SaddleSpace ℝ ℝ := mkZ (1 / 2) 0
    let lam : ℝ := 1 / 10
    let τ : ℝ := 1
    Z.Nonempty ∧ IsClosed Z ∧ Convex ℝ Z ∧ HasDiameterBound Z 1 ∧ IsSmoothOp F (1 / 10) ∧
    GameTheory.IsVariationalInequalitySol Z (regOp F z₀ lam) zHat ∧
    regOp F z₀ lam zHat ≠ 0 ∧ z ∈ Z ∧
    (1 / 10 : ℝ) * ‖z - zHat‖ + lam * ‖z - z₀‖ <
      ‖gradientMapping Z (prodConstraint_nonempty ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ⟨0, rfl⟩)
        (prodConstraint_isClosed isClosed_Icc isClosed_singleton).isComplete
        (prodConstraint_convex (convex_Icc 0 1) (convex_singleton 0)) F τ z‖ := by
  intro Xset Yset Z F z₀ zHat z lam τ
  have hne : Z.Nonempty := prodConstraint_nonempty ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ⟨0, rfl⟩
  have hcl : IsClosed Z := prodConstraint_isClosed isClosed_Icc isClosed_singleton
  have hcv : Convex ℝ Z := prodConstraint_convex (convex_Icc 0 1) (convex_singleton 0)
  have hdiam : HasDiameterBound Z 1 := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      change (z₁.fst - z₂.fst) ^ 2 + (z₁.snd - z₂.snd) ^ 2 ≤ 1 ^ 2
      have hs1 : z₁.snd = 0 := hz₁.2; have hs2 : z₂.snd = 0 := hz₂.2
      rw [hs1, hs2, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have habs : |z₁.fst - z₂.fst| ≤ 1 := abs_le.mpr
        ⟨by linarith [hz₁.1.1, hz₂.1.2], by linarith [hz₁.1.2, hz₂.1.1]⟩
      nlinarith [abs_le.mp habs]
    nlinarith [norm_nonneg (z₁ - z₂)]
  have hsm : IsSmoothOp F (1 / 10) := fun _ _ ↦ by
    simp only [F, sub_self, norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)
  have hvi : GameTheory.IsVariationalInequalitySol Z (regOp F z₀ lam) zHat :=
    ⟨⟨⟨by norm_num [zHat], by norm_num [zHat]⟩, rfl⟩, fun w hw ↦ by
      have hreg : regOp F z₀ lam zHat = mkZ 10 0 := by
        simp only [regOp_def, F, zHat, z₀, sub_self, smul_zero, add_zero]
      rw [hreg, inner_eq, mkZ_fst, mkZ_snd]
      simp only [RCLike.inner_apply, conj_trivial]
      change 0 ≤ (w.fst - 0) * 10 + (w.snd - 0) * 0; linarith [hw.1.1]⟩
  have hne0 : regOp F z₀ lam zHat ≠ 0 := fun h ↦ by
    have h1 := congrArg Prod.fst (congrArg WithLp.ofLp h)
    simp only [regOp_def, F, zHat, z₀, sub_self, smul_zero, add_zero] at h1; norm_num at h1
  have hproj : GameTheory.hilbertProjection Z hne hcl.isComplete hcv (z - τ • F z) = mkZ 0 0 := by
    symm; exact (GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hcv).mpr
      ⟨⟨⟨by norm_num, by norm_num⟩, rfl⟩, fun w hw ↦ by
        have hdiff : (z - τ • F z) - mkZ 0 0 = mkZ (-19 / 2) 0 := by
          apply saddleSpace_ext
          · simp [z, F, τ]; norm_num
          · simp [z, F, τ]
        rw [hdiff, inner_eq, mkZ_fst, mkZ_snd]
        simp only [RCLike.inner_apply, conj_trivial]
        change (w.fst - 0) * (-19 / 2) + (w.snd - 0) * 0 ≤ 0; linarith [hw.1.1]⟩
  have hhalf : ‖mkZ (1 / 2 : ℝ) (0 : ℝ)‖ = 1 / 2 := by
    have hsq : ‖mkZ (1 / 2 : ℝ) (0 : ℝ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [norm_mkZ_sq]; norm_num
    nlinarith [norm_nonneg (mkZ (1 / 2 : ℝ) (0 : ℝ))]
  have hgm : ‖gradientMapping Z hne hcl.isComplete hcv F τ z‖ = 1 / 2 := by
    rw [gradientMapping_def, hproj]
    have heq : τ⁻¹ • (z - mkZ 0 0) = mkZ (1 / 2) 0 := by apply saddleSpace_ext <;> simp [z, τ]
    rw [heq, hhalf]
  have hnorm_z : ‖z - zHat‖ = 1 / 2 := by
    have heq : z - zHat = mkZ (1 / 2) 0 := by apply saddleSpace_ext <;> simp [z, zHat]
    rw [heq, hhalf]
  refine ⟨hne, hcl, hcv, hdiam, hsm, hvi, hne0, ⟨⟨by norm_num [z], by norm_num [z]⟩, rfl⟩, ?_⟩
  rw [hgm, hnorm_z]; norm_num [lam]

/-- **Note 3b Counterexample (Appendix G Smoothness Modulus, `main.tex` L1831–1833)**: for
every $L > 0$ and $\lambda > 0$, on $Z = \mathrm{univ}$ with $f(x, y) = \frac{L}{2} x^2 -
\frac{L}{2} y^2$, $z_0 = \hat{z}^* = 0$, and $z = (1, 0)$, $\|\hat{F}(z) - \hat{F}(\hat{z}^*)\| =
(L + \lambda)\|z - \hat{z}^*\| > L \|z - \hat{z}^*\|$. -/
theorem erratum3_appendixG_unconstrained_smoothness_counterexample {L lam : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) :
    let f : SaddleSpace ℝ ℝ → ℝ := fun z ↦ (L / 2) * z.fst ^ 2 - (L / 2) * z.snd ^ 2
    let F : SaddleSpace ℝ ℝ → SaddleSpace ℝ ℝ := canonicalSaddleOp f
    let z₀ : SaddleSpace ℝ ℝ := 0
    let zHat : SaddleSpace ℝ ℝ := 0
    let z : SaddleSpace ℝ ℝ := mkZ 1 0
    IsSmoothOp F L ∧ IsConvexConcave f F ∧
    GameTheory.IsVariationalInequalitySol Set.univ (regOp F z₀ lam) zHat ∧
    ‖regOp F z₀ lam z - regOp F z₀ lam zHat‖ = (L + lam) * ‖z - zHat‖ ∧
    L * ‖z - zHat‖ < ‖regOp F z₀ lam z - regOp F z₀ lam zHat‖ := by
  intro f F z₀ zHat z
  have hf_eq : f = quadDiagSaddleObj L := rfl
  have hF_eq : ∀ w : SaddleSpace ℝ ℝ, F w = L • w := fun w ↦ by
    simp only [F, hf_eq, quadDiagSaddleObj_canonicalSaddleOp]
  have hsm : IsSmoothOp F L := fun z₁ z₂ ↦ by
    rw [hF_eq z₁, hF_eq z₂, ← smul_sub, norm_smul, Real.norm_of_nonneg hL.le]
  have hcc : IsConvexConcave f F := by
    refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
    · simp only [f, hF_eq, mkZ_smul, mkZ_fst, mkZ_snd, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      have hid : L / 2 * x ^ 2 - L / 2 * y ^ 2 =
          L / 2 * x' ^ 2 - L / 2 * y ^ 2 + (x - x') * (L * x') + L / 2 * (x - x') ^ 2 := by ring
      linarith [mul_nonneg (half_pos hL).le (sq_nonneg (x - x'))]
    · simp only [f, hF_eq, mkZ_smul, mkZ_fst, mkZ_snd, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      have hid : L / 2 * x ^ 2 - L / 2 * y ^ 2 =
          L / 2 * x ^ 2 - L / 2 * y' ^ 2 - (y - y') * (L * y') - L / 2 * (y - y') ^ 2 := by ring
      linarith [mul_nonneg (half_pos hL).le (sq_nonneg (y - y'))]
  have hvi : GameTheory.IsVariationalInequalitySol Set.univ (regOp F z₀ lam) zHat :=
    ⟨Set.mem_univ _, fun w _ ↦ by
      have h0 : regOp F z₀ lam zHat = 0 := by simp [regOp_def, hF_eq, zHat, z₀]
      rw [h0, inner_zero_left]⟩
  have hreg_eq : regOp F z₀ lam z - regOp F z₀ lam zHat = mkZ (L + lam) 0 := by
    simp only [regOp_def, hF_eq, z, z₀, zHat, smul_zero, sub_zero, add_zero]
    apply saddleSpace_ext <;> simp
  have hz_norm : ‖z - zHat‖ = 1 := by
    have hsq : ‖z - zHat‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp [z, zHat]
    nlinarith [norm_nonneg (z - zHat)]
  have hreg_norm : ‖regOp F z₀ lam z - regOp F z₀ lam zHat‖ = L + lam := by
    rw [hreg_eq]
    have hsq : ‖mkZ (L + lam) (0 : ℝ)‖ ^ 2 = (L + lam) ^ 2 := by rw [norm_mkZ_sq]; simp
    nlinarith [norm_nonneg (mkZ (L + lam) (0 : ℝ)), add_pos hL hlam]
  refine ⟨hsm, hcc, hvi, by rw [hreg_norm, hz_norm, mul_one], ?_⟩
  rw [hreg_norm, hz_norm, mul_one]; linarith

end Papers.arxiv_2405_16126
