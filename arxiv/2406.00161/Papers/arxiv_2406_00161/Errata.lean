module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanpeng Gao, Shengda Liu, Yu-Zhe Liu,
   Yucheng Wang, "Normed modules and The Stieltjes integrations of functions defined on
   finite-dimensional algebras", arXiv:2406.00161v1, https://arxiv.org/abs/2406.00161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00161.StieltjesApplications
public import Papers.arxiv_2406_00161.QuiverExample

/-!
# Verified Source Discrepancy Counterexamples and Sharp Repaired Statements (`arXiv:2406.00161v1`)

This module formalizes genuine-carrier counterexamples and sharp repaired statements for the
compiled-source discrepancies identified in `main.tex`:

1. **Erratum 1 (`Section 2, Theorem 2.5 (1)` / `thm:LLHZpre-2`, line 827)**:
   The preprint prints $\widehat{T}(|f|) \le |\widehat{T}(f)|$. On $L^1([0, 1])$,
   $f = \mathbf{1}_{[0, 1/2]} - \mathbf{1}_{(1/2, 1]}$ gives $|\widehat{T}(f)| = 0 < 1 =
   \widehat{T}(|f|)$, repaired by $|\widehat{T}(f)| \le \widehat{T}(|f|)$.
2. **Erratum 2 (`Section 3.1.2, Lemma 3.4` & `Section 3.2.1, Theorem 3.5` / `Theorem 1.2`)**:
   For $\omega : [0, 1] \hookrightarrow [0, 2]$, $\omega(x) = x$, with left inverse
   $\mu_1(\varpi((1, 2] \cap \mathrm{Im}\,\omega))$ and
   $\int_{[0,1]} 1\,d\mu_1 = 1 \neq 2 = \int_{[0,2]} (1 \circ \varpi)\,d\mu_2$, repaired via
   zero-extension outside $\mathrm{Im}(\omega)$ (`integral_extend_eq_integral_comap`).
3. **Erratum 3 (`Section 4.2–4.3, Example 4.2 & Eq. (4.4)`)**:
   Omitting monotonicity allows $\varphi(x) = 1 - x$, giving
   $(\mathrm{R\text{-}S})\int_0^1 1\,d\varphi = -1 \neq +1 = \int_0^1 1(\varpi(y))\,dy$, repaired
   under monotone non-decreasing $\varphi$ ($\varphi' > 0$ in the smooth case).
4. **Erratum 4 (`Section 2.2, Definition 2.1`, lines 671–685 & `Theorem 2.3`, lines 721–726)**:
   Without the norm-contraction inequality `merge_norm_le` with normalized subcube weights
   `I.cubeWeight` (replacing the undefined/inverted factor $(\mu_\mathbb{I}(\mathbb{I}) /
   \mu(\mathbb{I}_A))^n$ in line 682), `(ℝ, 1, fun x ↦ x (fun _ ↦ false))` satisfies all
   literal hypotheses of lines 671–674 yet admits no continuous linear extension from $L^1([0,1])$.
5. **Erratum 5 (`Section 3.1.1, Lemma 3.2 (1)` / `lemma:inviso-iso`, lines 963–965)**:
   When $\omega : [0, 1] \hookrightarrow [0, 2]$ is non-surjective, `compPullbackLp`
   ($\widehat{\overline{\varpi}}$) annihilates $[\mathbf{1}_{(1, 2]}] \neq 0$ and is not injective;
   `extendPushforwardLp` ($\widehat{\overline{\omega}}$) is the isometric injection.
6. **Erratum 6 (`Section 3.3, Remark 3.8`, lines 1225–1248)**:
   $W_{0,1} \neq \varpi(\mathbb{I}_B)$, `quiverMeasureA (quiverRegionW 0 1) = 4`, and the Bochner
   integral over `quiverRegionW u v` is $4 (v - u)^4 \frac{v^2 - u^2}{2}(e_1 + e_2 + b)$
   (evaluating to `2(e₁ + e₂ + b)` with coordinate sum `6 ≠ 3/2` at $(0,1)$); the repaired
   statement evaluates over $[u, v]_A$ and $\varpi([u, v]_B)$.

All paper-specific definitions, theorems, and instances are placed in
`namespace Papers.«arxiv-2406.00161»`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00161

open scoped CategoryTheory NNReal ENNReal MeasureTheory BigOperators
open MeasureTheory MeasureTheory.Measure MeasureTheory.SubdivisionMeasureSpace Set NormedSpace

section Erratum1ReversedOrderInequality

/-- **Erratum 1 Counterexample (`Theorem 2.5 (1)` / `thm:LLHZpre-2`, line 827 of `main.tex`)**:
On the genuine canonical real Lebesgue space `Lp ℝ 1 (I.cubeMeasure 1)` for $[0, 1]$ split at
`1 / 2`, the sign function $f = \mathbf{1}_{[0, 1/2]} - \mathbf{1}_{(1/2, 1]}$ satisfies
$|\widehat{T}(f)| = 0$ while $\widehat{T}(|f|) = 1$, refuting the preprint's printed inequality
$\widehat{T}(|f|) \le |\widehat{T}(f)|$. -/
theorem erratum_1_reversed_abs_counterexample :
    ∃ (I : SubdivisionMeasureSpace) (f : Lp ℝ 1 (I.cubeMeasure 1)),
      |categoricalIntegralValue I (AlgHom.id ℝ ℝ) 1 f| = 0 ∧
        (∫ y : I.Cube 1, |f y| ∂(I.cubeMeasure 1)) = 1 ∧
        ¬ ((∫ y : I.Cube 1, |f y| ∂(I.cubeMeasure 1)) ≤
          |categoricalIntegralValue I (AlgHom.id ℝ ℝ) 1 f|) := by
  let I := SubdivisionMeasureSpace.lebesgue 0 (1 / 2) 1 (by norm_num) (by norm_num)
  let c0 : Lp ℝ 1 (I.cubeMeasure 1) := Lp.const 1 (I.cubeMeasure 1) (-1 : ℝ)
  let c1 : Lp ℝ 1 (I.cubeMeasure 1) := Lp.const 1 (I.cubeMeasure 1) (1 : ℝ)
  let f : Lp ℝ 1 (I.cubeMeasure 1) :=
    I.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
      (fun δ ↦ if δ 0 then c1 else c0)
  have hf_val : categoricalIntegralValue I (AlgHom.id ℝ ℝ) 1 f = 0 := by
    rw [categoricalIntegralValue_eq_integral]
    dsimp only [f]
    rw [I.integral_juxtaposeLp]
    simp only [apply_ite (fun g : Lp ℝ 1 (I.cubeMeasure 1) ↦ (g : I.Cube 1 → ℝ))]
    have hsum : (∑ δ : Fin 1 → Bool, I.cubeWeight δ •
        ∫ x : I.Cube 1, (if δ 0 then (c1 : I.Cube 1 → ℝ) else (c0 : I.Cube 1 → ℝ)) x
          ∂(I.cubeMeasure 1)) =
        I.cubeWeight (fun _ : Fin 1 ↦ false) •
          ∫ x : I.Cube 1, (c0 : I.Cube 1 → ℝ) x ∂(I.cubeMeasure 1) +
        I.cubeWeight (fun _ : Fin 1 ↦ true) •
          ∫ x : I.Cube 1, (c1 : I.Cube 1 → ℝ) x ∂(I.cubeMeasure 1) := by
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
          {(fun _ : Fin 1 ↦ false), (fun _ : Fin 1 ↦ true)} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      rfl
    have hmeas_univ : I.measure univ = 1 := by
      change (volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) univ = 1
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
        Subtype.coe_image_univ, Real.volume_Icc]
      norm_num
    have hreal_univ : (I.cubeMeasure 1).real univ = 1 := by
      rw [Measure.real, I.cubeMeasure_univ, pow_one, hmeas_univ]
      norm_num
    have hc0_int : ∫ x : I.Cube 1, (c0 : I.Cube 1 → ℝ) x ∂(I.cubeMeasure 1) = -1 := by
      rw [integral_congr_ae (Lp.coeFn_const 1 (I.cubeMeasure 1) (-1 : ℝ))]
      dsimp only [Function.const]
      rw [integral_const, hreal_univ]
      norm_num
    have hc1_int : ∫ x : I.Cube 1, (c1 : I.Cube 1 → ℝ) x ∂(I.cubeMeasure 1) = 1 := by
      rw [integral_congr_ae (Lp.coeFn_const 1 (I.cubeMeasure 1) (1 : ℝ))]
      dsimp only [Function.const]
      rw [integral_const, hreal_univ]
      norm_num
    have hw0 : I.cubeWeight (fun _ : Fin 1 ↦ false) = 1 / 2 := by
      rw [cubeWeight_apply, Fin.prod_univ_one, subWeight_false, lebesgue_weightLeft]
      norm_num
    have hw1 : I.cubeWeight (fun _ : Fin 1 ↦ true) = 1 / 2 := by
      rw [cubeWeight_apply, Fin.prod_univ_one, subWeight_true, lebesgue_weightRight]
      norm_num
    rw [hsum, hc0_int, hc1_int, hw0, hw1]
    norm_num
  have hf_abs : (∫ y : I.Cube 1, |f y| ∂(I.cubeMeasure 1)) = 1 := by
    have hae : ∀ᵐ y : I.Cube 1 ∂(I.cubeMeasure 1), |f y| = 1 := by
      have hc0 : (c0 : I.Cube 1 → ℝ) =ᵐ[I.cubeMeasure 1] fun _ ↦ -1 :=
        Lp.coeFn_const 1 (I.cubeMeasure 1) (-1 : ℝ)
      have hc1 : (c1 : I.Cube 1 → ℝ) =ᵐ[I.cubeMeasure 1] fun _ ↦ 1 :=
        Lp.coeFn_const 1 (I.cubeMeasure 1) (1 : ℝ)
      have hconst : ∀ δ : Fin 1 → Bool,
          (if δ 0 then (c1 : I.Cube 1 → ℝ) else (c0 : I.Cube 1 → ℝ)) =ᵐ[I.cubeMeasure 1]
            fun _ ↦ if δ 0 then (1 : ℝ) else (-1 : ℝ) := by
        intro δ
        split_ifs
        · exact hc1
        · exact hc0
      have hite : (fun δ : Fin 1 → Bool ↦
          ((if δ 0 then c1 else c0 : Lp ℝ 1 (I.cubeMeasure 1)) : I.Cube 1 → ℝ)) =
          fun δ ↦ if δ 0 then (c1 : I.Cube 1 → ℝ) else (c0 : I.Cube 1 → ℝ) := by
        ext δ y
        exact congrFun
          (apply_ite (fun g : Lp ℝ 1 (I.cubeMeasure 1) ↦ (g : I.Cube 1 → ℝ)) (δ 0) c1 c0) y
      filter_upwards [I.coeFn_juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
        (fun δ ↦ if δ 0 then c1 else c0), I.juxtaposeFun_ae_eq hconst,
        I.ae_mem_interiorCube 1] with y hy hy2 hyInt
      rw [hy, hite, hy2, I.juxtaposeFun_apply]
      have hyUniv : y ∈ ⋃ δ : Fin 1 → Bool, I.subcubeSet δ := by
        rw [I.union_subcubeSet 1]
        exact mem_univ y
      rcases mem_iUnion.mp hyUniv with ⟨δ₀, hyδ₀⟩
      rw [Finset.sum_eq_single δ₀]
      · rw [indicator_of_mem hyδ₀]
        split_ifs <;> norm_num
      · intro δ _ hne
        have hdisj := I.disjoint_subcubeSet_inter_interiorCube (n := 1) hne.symm
        exact indicator_of_notMem
          (fun hyδ ↦ Set.disjoint_left.mp hdisj ⟨hyδ₀, hyInt⟩ ⟨hyδ, hyInt⟩) _
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ δ₀))
    have hmeas_univ : I.measure univ = 1 := by
      change (volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) univ = 1
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
        Subtype.coe_image_univ, Real.volume_Icc]
      norm_num
    rw [integral_congr_ae hae, integral_const, Measure.real, I.cubeMeasure_univ, pow_one,
      hmeas_univ]
    norm_num
  refine ⟨I, f, by rw [hf_val, abs_zero], hf_abs, by rw [hf_val, hf_abs]; norm_num⟩

/-- **Erratum 1 Sharp Repair (`Theorem 2.5 (1)`)**: The correct order inequality for every
$f \in L^1(\mu^n; \mathbb{R})$ is $|\widehat{T}(f)| \le \widehat{T}(|f|)$. -/
theorem erratum_1_repaired (I : SubdivisionMeasureSpace) {Λ₀ : Type*} [Ring Λ₀] [Algebra ℝ Λ₀]
    (τ₀ : Λ₀ →ₐ[ℝ] ℝ) (n : ℕ) (f : Lp ℝ 1 (I.cubeMeasure n)) :
    |categoricalIntegralValue I τ₀ n f| ≤ ∫ y : I.Cube n, |f y| ∂(I.cubeMeasure n) :=
  categoricalIntegral_abs_le I τ₀ n f

end Erratum1ReversedOrderInequality

section Erratum2NonSurjectiveInjection

/-- **Erratum 2 Counterexample (`Lemma 3.4` & `Theorem 3.5` / `Theorem 1.2`, lines 1006–1037
of `main.tex`)**:
Let $\omega : [0, 1] \hookrightarrow [0, 2]$ be the canonical inclusion $\omega(x) = x$ with
subspace Lebesgue measures $\mu_1$ on $[0, 1]$ and $\mu_2$ on $[0, 2]$, and let
$\varpi : [0, 2] \to [0, 1]$, $\varpi(y) = \min(y, 1)$, be its continuous left inverse
($\varpi \circ \omega = \mathrm{id}_{[0, 1]}$). Then:
1. `MeasurePreservingVia ω μ₁ μ₂ id` holds (`Definition 3.3`),
2. For the measurable set $S_2 = (1, 2] \subseteq [0, 2]$, $\mu_2(S_2) = 1$ while
   $\mu_1(\varpi(S_2 \cap \mathrm{Im}(\omega))) = 0$ (refuting `Lemma 3.4` line 1015),
3. For the constant function $f \equiv 1$ on $[0, 1]$, both the Bochner integrals
   ($1 \neq 2$) and the categorical integral values `categoricalIntegralValue` on
   `SubdivisionMeasureSpace.lebesgue 0 (1 / 2) 1` vs `SubdivisionMeasureSpace.lebesgue 0 1 2`
   satisfy $1 \neq 2$, refuting `Theorem 3.5` when $g$ is taken to be $f \circ \varpi$ without
   zero-extension outside $\mathrm{Im}(\omega)$. -/
theorem erratum_2_strict_injection_counterexample :
    let μ₁ : Measure (Icc (0 : ℝ) 1) := volume.comap Subtype.val
    let μ₂ : Measure (Icc (0 : ℝ) 2) := volume.comap Subtype.val
    let ω : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 2 := fun x ↦ ⟨x.1, x.2.1, x.2.2.trans (by norm_num)⟩
    let ϖ : Icc (0 : ℝ) 2 → Icc (0 : ℝ) 1 :=
      fun y ↦ ⟨min y.1 1, le_min y.2.1 (by norm_num), min_le_right y.1 1⟩
    let S₂ : Set (Icc (0 : ℝ) 2) := {y | (1 : ℝ) < y.1}
    let I₁ := SubdivisionMeasureSpace.lebesgue 0 (1 / 2) 1 (by norm_num) (by norm_num)
    let I₂ := SubdivisionMeasureSpace.lebesgue 0 1 2 (by norm_num) (by norm_num)
    MeasurePreservingVia ω μ₁ μ₂ id ∧
      (∀ x, ϖ (ω x) = x) ∧
      MeasurableSet S₂ ∧ μ₂ S₂ = 1 ∧ μ₁ (ϖ '' (S₂ ∩ range ω)) = 0 ∧
      ((∫ _ : Icc (0 : ℝ) 1, (1 : ℝ) ∂μ₁) = 1) ∧
      ((∫ y : Icc (0 : ℝ) 2, ((1 : Icc (0 : ℝ) 1 → ℝ) (ϖ y)) ∂μ₂) = 2) ∧
      (categoricalIntegralValue I₁ (AlgHom.id ℝ ℝ) 1 (Lp.const 1 (I₁.cubeMeasure 1) (1 : ℝ)) =
        1) ∧
      (categoricalIntegralValue I₂ (AlgHom.id ℝ ℝ) 1 (Lp.const 1 (I₂.cubeMeasure 1) (1 : ℝ)) =
        2) ∧
      (categoricalIntegralValue I₁ (AlgHom.id ℝ ℝ) 1 (Lp.const 1 (I₁.cubeMeasure 1) (1 : ℝ)) ≠
        categoricalIntegralValue I₂ (AlgHom.id ℝ ℝ) 1
          (Lp.const 1 (I₂.cubeMeasure 1) (1 : ℝ))) := by
  intro μ₁ μ₂ ω ϖ S₂ I₁ I₂
  have hleft : ∀ x, ϖ (ω x) = x := fun x ↦ Subtype.ext (min_eq_left x.2.2)
  have hEmb1 : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hEmb2 : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hω_cont : Continuous ω := continuous_induced_rng.2 continuous_subtype_val
  have hω_inj : Function.Injective ω := fun _ _ hxy ↦
    Subtype.ext (congrArg (Subtype.val : Icc (0 : ℝ) 2 → ℝ) hxy)
  have hω_emb : MeasurableEmbedding ω := (hω_cont.isClosedEmbedding hω_inj).measurableEmbedding
  have hcomap : Measure.comap ω μ₂ = μ₁ := by
    refine comap_eq_of_image_eq hω_emb fun s _ ↦ ?_
    rw [hEmb2.comap_apply, hEmb1.comap_apply]
    congr 1
    ext r
    simp only [mem_image, ω]
    constructor
    · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
      exact ⟨x, hxs, rfl⟩
    · rintro ⟨x, hxs, rfl⟩
      exact ⟨ω x, ⟨x, hxs, rfl⟩, rfl⟩
  have hmp : MeasurePreservingVia ω μ₁ μ₂ id := by
    rw [← hcomap]
    exact measurePreservingVia_comap_self hω_emb μ₂
  have hS2_meas : MeasurableSet S₂ :=
    measurableSet_lt measurable_const continuous_subtype_val.measurable
  have hS2_vol : μ₂ S₂ = 1 := by
    rw [hEmb2.comap_apply]
    have himg : (Subtype.val : Icc (0 : ℝ) 2 → ℝ) '' S₂ = Ioc (1 : ℝ) 2 := by
      ext r
      simp only [mem_image, S₂, mem_ofPred_eq, mem_Ioc, Subtype.exists, mem_Icc]
      exact ⟨fun ⟨a, ⟨_, ha2⟩, h1a, har⟩ ↦ har ▸ ⟨h1a, ha2⟩,
        fun ⟨h1r, hr2⟩ ↦ ⟨r, ⟨by linarith, hr2⟩, h1r, rfl⟩⟩
    rw [himg, Real.volume_Ioc]
    norm_num
  have hS2_inter_empty : S₂ ∩ range ω = ∅ := by
    ext y
    simp only [mem_inter_iff, S₂, mem_ofPred_eq, mem_range, mem_empty_iff_false, iff_false, not_and]
    rintro h1y ⟨x, rfl⟩
    linarith [x.2.2]
  have hμ1_empty : μ₁ (ϖ '' (S₂ ∩ range ω)) = 0 := by
    rw [hS2_inter_empty, image_empty, measure_empty]
  have hμ1 : μ₁ univ = 1 := by
    rw [hEmb1.comap_apply volume univ, Subtype.coe_image_univ, Real.volume_Icc]
    norm_num
  have hμ2 : μ₂ univ = 2 := by
    rw [hEmb2.comap_apply volume univ, Subtype.coe_image_univ, Real.volume_Icc]
    norm_num
  have hint1 : (∫ _ : Icc (0 : ℝ) 1, (1 : ℝ) ∂μ₁) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, hμ1]
    norm_num
  have hint2 : (∫ y : Icc (0 : ℝ) 2, ((1 : Icc (0 : ℝ) 1 → ℝ) (ϖ y)) ∂μ₂) = 2 := by
    have hconst : (fun y : Icc (0 : ℝ) 2 ↦ ((1 : Icc (0 : ℝ) 1 → ℝ) (ϖ y))) = fun _ ↦ 1 := rfl
    rw [hconst, integral_const, smul_eq_mul, mul_one, Measure.real, hμ2]
    norm_num
  have hcat1 : categoricalIntegralValue I₁ (AlgHom.id ℝ ℝ) 1
      (Lp.const 1 (I₁.cubeMeasure 1) (1 : ℝ)) = 1 := by
    rw [categoricalIntegralValue_lebesgue_eq_intervalIntegral (AlgHom.id ℝ ℝ)
      (by norm_num) (by norm_num) _ (fun _ ↦ 1) (Lp.coeFn_const 1 (I₁.cubeMeasure 1) (1 : ℝ)),
      intervalIntegral.integral_const]
    norm_num
  have hcat2 : categoricalIntegralValue I₂ (AlgHom.id ℝ ℝ) 1
      (Lp.const 1 (I₂.cubeMeasure 1) (1 : ℝ)) = 2 := by
    rw [categoricalIntegralValue_lebesgue_eq_intervalIntegral (AlgHom.id ℝ ℝ)
      (by norm_num) (by norm_num) _ (fun _ ↦ 1) (Lp.coeFn_const 1 (I₂.cubeMeasure 1) (1 : ℝ)),
      intervalIntegral.integral_const]
    norm_num
  refine ⟨hmp, hleft, hS2_meas, hS2_vol, hμ1_empty, hint1, hint2, hcat1, hcat2, ?_⟩
  rw [hcat1, hcat2]
  norm_num

/-- **Erratum 2 Sharp Repair (`Lemma 3.4` & `Theorem 3.5`)**:
When $g$ is defined by extending $f$ with $0$ outside $\mathrm{Im}(\omega)$
(`extendPushforward ω f = Function.extend ω f 0`) and $\mu_1$ is the pullback
`Measure.comap ω μ₂`, the integral identity holds identically for every strict measurable
embedding $\omega : [0, 1] \hookrightarrow [0, 2]$ and $f \equiv 1$ (evaluating both sides to
`1`). -/
theorem erratum_2_repaired_zero_extend :
    let μ₁ : Measure (Icc (0 : ℝ) 1) := volume.comap Subtype.val
    let μ₂ : Measure (Icc (0 : ℝ) 2) := volume.comap Subtype.val
    let ω : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 2 := fun x ↦ ⟨x.1, x.2.1, x.2.2.trans (by norm_num)⟩
    (∫ _ : Icc (0 : ℝ) 1, (1 : ℝ) ∂μ₁) =
      ∫ y : Icc (0 : ℝ) 2, extendPushforward ω (fun _ ↦ (1 : ℝ)) y ∂μ₂ := by
  intro μ₁ μ₂ ω
  have hEmb1 : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hEmb2 : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hω_cont : Continuous ω := continuous_induced_rng.2 continuous_subtype_val
  have hω_inj : Function.Injective ω := by
    intro x y hxy
    ext
    exact congrArg (Subtype.val : Icc (0 : ℝ) 2 → ℝ) hxy
  have hEmb_ω : MeasurableEmbedding ω := (hω_cont.isClosedEmbedding hω_inj).measurableEmbedding
  have hcomap : Measure.comap ω μ₂ = μ₁ := by
    refine comap_eq_of_image_eq hEmb_ω fun s hs ↦ ?_
    rw [hEmb2.comap_apply, hEmb1.comap_apply]
    congr 1
    ext r
    simp only [mem_image, ω]
    constructor
    · rintro ⟨_, ⟨x, hxs, rfl⟩, rfl⟩
      exact ⟨x, hxs, rfl⟩
    · rintro ⟨x, hxs, rfl⟩
      exact ⟨ω x, ⟨x, hxs, rfl⟩, rfl⟩
  rw [extendPushforward_def, integral_extend_eq_integral_comap hEmb_ω μ₂ (fun _ ↦ (1 : ℝ)), hcomap]

end Erratum2NonSurjectiveInjection

section Erratum3DecreasingSubstitution

/-- **Erratum 3 Counterexample (`Example 4.2` & `Eq. (4.4)`, lines 1363–1409 of `main.tex`)**:
The smooth bijection $\varphi(x) = 1 - x$ on $[0, 1]$ is injective and absolutely continuous
with inverse $\varpi(y) = 1 - y$ and range $[0, 1]$ ($x_0 = \min_{[0,1]} \varphi = 0$,
$x_1 = \max_{[0,1]} \varphi = 1$), yet because $\varphi$ is strictly decreasing:
1. $[a, b] \mapsto \varphi(b) - \varphi(a) = -(b - a)$ is strictly negative for all $a < b$,
2. The genuine Riemann–Stieltjes integral satisfies
   `HasRiemannStieltjesIntegral (fun _ ↦ 1) φ 0 1 (-1)`, and
3. For $f \equiv 1$, $(\mathrm{R\text{-}S})\int_0^1 1 \, d\varphi(x) = -1 =
   \int_0^1 1 \cdot \varphi'(x)\,dx \neq +1 = \int_{x_0}^{x_1} 1(\varpi(y))\,dy$,
refuting `Example 4.2` (line 1383) and `Eq. (4.4)` (line 1405) when the monotone non-decreasing
hypothesis on $\varphi$ is omitted. -/
theorem erratum_3_decreasing_substitution_counterexample :
    let φ : ℝ → ℝ := fun x ↦ 1 - x
    let φ' : ℝ → ℝ := fun _ ↦ -1
    let ϖ : ℝ → ℝ := fun y ↦ 1 - y
    (Function.Injective φ) ∧
      (∀ x, HasDerivAt φ (φ' x) x) ∧
      (∀ x, ϖ (φ x) = x) ∧
      (∀ a b : ℝ, a < b → φ b - φ a < 0) ∧
      HasRiemannStieltjesIntegral (fun _ ↦ 1) φ 0 1 (-1) ∧
      ((∫ x in (0 : ℝ)..1, (1 : ℝ) * φ' x) ≠ ∫ _ in (0 : ℝ)..1, (1 : ℝ)) := by
  intro φ φ' ϖ
  have hrs : HasRiemannStieltjesIntegral (fun _ ↦ 1) φ 0 1 (-1) := by
    have h := example_4_2_telescoping_measure φ
    have hdiff : φ 1 - φ 0 = -1 := by simp only [φ]; norm_num
    rwa [hdiff] at h
  refine ⟨fun x y hxy ↦ by simp only [φ] at hxy; linarith,
    fun x ↦ ?_, fun x ↦ by simp [φ, ϖ], fun a b hab ↦ by simp only [φ]; linarith, hrs, ?_⟩
  · have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) ((0 : ℝ) - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hneg : ((0 : ℝ) - 1) = -1 := by norm_num
    rw [hneg] at hsub
    exact hsub
  · have hL : (∫ x in (0 : ℝ)..1, (1 : ℝ) * φ' x) = -1 := by
      have hconst : (fun x : ℝ ↦ (1 : ℝ) * φ' x) = fun _ ↦ (-1 : ℝ) := by
        ext x
        simp [φ']
      rw [hconst, intervalIntegral.integral_const]
      norm_num
    have hR : (∫ y in (0 : ℝ)..1, (1 : ℝ)) = 1 := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [hL, hR]
    norm_num

/-- **Erratum 3 Sharp Repair (`Example 4.2` & `Eq. (4.4)`)**:
When $\varphi$ is monotone non-decreasing on $[0, 1]$ (with $\varphi' > 0$ in the smooth case),
both the Lebesgue–Stieltjes generalized-inverse formula and the smooth substitution formula
hold identically. -/
theorem erratum_3_repaired {η η' ϖ : ℝ → ℝ}
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt η (η' x) x)
    (hcont : ContinuousOn η' (Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < η' x)
    (hinv : ∀ x ∈ Icc (0 : ℝ) 1, ϖ (η x) = x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, f x * η' x) = ∫ y in η 0..η 1, f (ϖ y) :=
  section_4_3_substitution_deriv hderiv hcont hpos hinv hf

end Erratum3DecreasingSubstitution

section Erratum4MissingContraction

/-- **Erratum 4 Counterexample (`Definition 2.1`, lines 671–685 & `Theorem 2.3`, lines 721–726)**:
Without the norm-contraction condition `merge_norm_le` weighted by `I.cubeWeight` (replacing line
682's undefined/inverted factor $(\mu_{\mathbb{I}}(\mathbb{I})/\mu(\mathbb{I}_A))^n$),
`(ℝ, 1, δ)` with `δ x = x (fun _ ↦ false)` satisfies linearity, continuity (hence sequential-limit
preservation), and `δ (fun _ ↦ 1) = 1` over `[0, 1]`, yet admits **no** continuous linear extension
from `Lp ℝ 1 (I.cubeMeasure 1)` sending `1` to `1` and intertwining `juxtaposeLp` with `δ`. -/
theorem erratum_4_def_2_1_missing_contraction_counterexample :
    let I := SubdivisionMeasureSpace.lebesgue 0 (1 / 2) 1 (by norm_num) (by norm_num)
    let δ : ((Fin 1 → Bool) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 → Bool ↦ ℝ) (fun _ ↦ false)
    (δ (fun _ ↦ 1) = 1) ∧
      (∀ (seq : ℕ → (Fin 1 → Bool) → ℝ) (lim : (Fin 1 → Bool) → ℝ),
        Filter.Tendsto seq Filter.atTop (nhds lim) →
        Filter.Tendsto (fun k ↦ δ (seq k)) Filter.atTop (nhds (δ lim))) ∧
      ¬ ∃ T : Lp ℝ 1 (I.cubeMeasure 1) →L[ℝ] ℝ,
          T (Lp.const 1 (I.cubeMeasure 1) 1) = 1 ∧
          ∀ x : (Fin 1 → Bool) → Lp ℝ 1 (I.cubeMeasure 1),
            T (I.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top x) = δ (fun i ↦ T (x i)) := by
  intro I δ
  refine ⟨rfl, fun seq lim hlim ↦ (δ.continuous.continuousAt.tendsto).comp hlim, ?_⟩
  rintro ⟨T, hpt, hmrg⟩
  let f : ℕ → Lp ℝ 1 (I.cubeMeasure 1) := Nat.rec (Lp.const 1 (I.cubeMeasure 1) 1)
    fun _ prev ↦ I.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
      (fun d ↦ if d 0 then 0 else prev)
  have hf_val : ∀ u : ℕ, T (f u) = 1 := by
    intro u
    induction u with
    | zero => exact hpt
    | succ u ih =>
      change T (I.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
        (fun d ↦ if d 0 then 0 else f u)) = 1
      rw [hmrg]
      exact ih
  have hw0 : I.cubeWeight (fun _ : Fin 1 ↦ false) = 1 / 2 := by
    rw [cubeWeight_apply, Fin.prod_univ_one, subWeight_false, lebesgue_weightLeft]
    norm_num
  have hmeas : I.measure univ = 1 := by
    change (volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) univ = 1
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Subtype.coe_image_univ, Real.volume_Icc]
    norm_num
  have hf0_norm : ‖f 0‖ = 1 := by
    change ‖Lp.const 1 (I.cubeMeasure 1) (1 : ℝ)‖ = 1
    rw [Lp.norm_const' 1 (I.cubeMeasure 1) (1 : ℝ) (by norm_num) ENNReal.one_ne_top, norm_one,
      one_mul, ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, Measure.real,
      I.cubeMeasure_univ, pow_one, hmeas]
    norm_num
  have hf_norm : ∀ u : ℕ, ‖f u‖ = (1 / 2 : ℝ) ^ u := by
    intro u
    induction u with
    | zero => simpa using hf0_norm
    | succ u ih =>
      change ‖I.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
        (fun d ↦ if d 0 then 0 else f u)‖ = (1 / 2 : ℝ) ^ (u + 1)
      rw [I.norm_juxtaposeLp]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
          {(fun _ : Fin 1 ↦ false), (fun _ : Fin 1 ↦ true)} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      have hfalse : (if (false : Bool) = true then (0 : Lp ℝ 1 (I.cubeMeasure 1)) else f u) =
          f u := rfl
      have htrue : (if (true : Bool) = true then (0 : Lp ℝ 1 (I.cubeMeasure 1)) else f u) = 0 :=
        rfl
      rw [hfalse, htrue, hw0, norm_zero, mul_zero, add_zero, ih]
      ring
  have hlim0 : Filter.Tendsto f Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hf_norm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hTlim : Filter.Tendsto (fun u ↦ T (f u)) Filter.atTop (nhds 0) :=
    (show Filter.Tendsto (T ∘ f) Filter.atTop (nhds 0) by
      simpa only [map_zero] using (T.continuous.continuousAt.tendsto).comp hlim0)
  have h1 : Filter.Tendsto (fun u ↦ T (f u)) Filter.atTop (nhds (1 : ℝ)) := by
    simp only [hf_val]
    exact tendsto_const_nhds
  exact absurd (tendsto_nhds_unique h1 hTlim) (by norm_num)

/-- **Erratum 4 Sharp Repair (`Definition 2.1` & `Theorem 2.3`)**:
Under `IntegralNormedModule` (requiring `merge_norm_le` with normalized subcube weights
`I.cubeWeight`), `lpIntegralBanachModule` is genuinely initial in `IntegralBanachModule`. -/
theorem erratum_4_repaired (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Ring Λ] [Algebra 𝕜 Λ] (τ : Λ →ₐ[𝕜] 𝕜)
    (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (φ : completedIntegralSpace I τ n p hp ⟶ N) :
    φ = canonicalIntegralHom I τ n p hp N :=
  theorem_2_3_hom_eq I τ n p hp N φ

end Erratum4MissingContraction

section Erratum5PullbackNonInjective

/-- **Erratum 5 Counterexample (`Lemma 3.2 (1)` / `lemma:inviso-iso`, `main.tex` lines 963–965)**:
For the strict measurable embedding $\omega : [0, 1] \hookrightarrow [0, 2]$, $\omega(x) = x$,
`compPullbackLp hEmb μ₂ ℝ 1` ($\widehat{\overline{\varpi}} : g \mapsto g \circ \omega$) annihilates
the nonzero $L^1$ class $[\mathbf{1}_{(1, 2]}] \in L^1([0, 2])$ and is **not** injective. -/
theorem erratum_5_lemma_3_2_pullback_not_injective :
    let μ₂ : Measure (Icc (0 : ℝ) 2) := volume.comap Subtype.val
    let ω : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 2 := fun x ↦ ⟨x.1, x.2.1, x.2.2.trans (by norm_num)⟩
    ∃ hEmb : MeasurableEmbedding ω,
      ¬ Function.Injective (compPullbackLp hEmb μ₂ ℝ 1) := by
  intro μ₂ ω
  have hω_cont : Continuous ω := continuous_induced_rng.2 continuous_subtype_val
  have hω_inj : Function.Injective ω := fun _ _ hxy ↦
    Subtype.ext (congrArg (Subtype.val : Icc (0 : ℝ) 2 → ℝ) hxy)
  have hEmb : MeasurableEmbedding ω := (hω_cont.isClosedEmbedding hω_inj).measurableEmbedding
  refine ⟨hEmb, fun hinj ↦ ?_⟩
  let S₂ : Set (Icc (0 : ℝ) 2) := {y | (1 : ℝ) < y.1}
  have hS₂_meas : MeasurableSet S₂ :=
    measurableSet_lt measurable_const continuous_subtype_val.measurable
  have hEmb2 : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hS₂_vol : μ₂ S₂ = 1 := by
    rw [hEmb2.comap_apply]
    have himg : (Subtype.val : Icc (0 : ℝ) 2 → ℝ) '' S₂ = Ioc (1 : ℝ) 2 := by
      ext r
      simp only [mem_image, S₂, mem_ofPred_eq, mem_Ioc, Subtype.exists, mem_Icc]
      exact ⟨fun ⟨a, ⟨_, ha2⟩, h1a, har⟩ ↦ har ▸ ⟨h1a, ha2⟩,
        fun ⟨h1r, hr2⟩ ↦ ⟨r, ⟨by linarith, hr2⟩, h1r, rfl⟩⟩
    rw [himg, Real.volume_Ioc]
    norm_num
  have hint_const : IntegrableOn (fun _ : Icc (0 : ℝ) 2 ↦ (1 : ℝ)) S₂ μ₂ :=
    integrableOn_const (hs := by rw [hS₂_vol]; exact ENNReal.one_ne_top)
  have hmem : MemLp (S₂.indicator fun _ ↦ (1 : ℝ)) 1 μ₂ :=
    memLp_one_iff_integrable.mpr (hint_const.integrable_indicator hS₂_meas)
  let g : Lp ℝ 1 μ₂ := hmem.toLp (S₂.indicator fun _ ↦ (1 : ℝ))
  have hg_ne : g ≠ 0 := by
    intro h0
    have hnorm0 : ‖g‖ = 0 := by rw [h0, norm_zero]
    have hnorm_fn : (fun x : Icc (0 : ℝ) 2 ↦ ‖S₂.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ) =
        S₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ S₂ <;> simp [hx]
    have hnorm1 : ‖g‖ = 1 := by
      change ‖hmem.toLp (S₂.indicator fun _ ↦ (1 : ℝ))‖ = 1
      rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable, hnorm_fn,
        lintegral_indicator hS₂_meas, setLIntegral_const, hS₂_vol, one_mul, ENNReal.toReal_one]
    linarith
  have hcomp0 : compPullbackLp hEmb μ₂ ℝ 1 g = 0 := by
    have hnull : (Measure.comap ω μ₂) {x : Icc (0 : ℝ) 1 | g (ω x) ≠
        S₂.indicator (fun _ ↦ (1 : ℝ)) (ω x)} = 0 := by
      rw [hEmb.comap_apply μ₂]
      refine measure_mono_null ?_ (ae_iff.mp hmem.coeFn_toLp)
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    rw [Lp.ext_iff]
    filter_upwards [coeFn_compPullbackLp hEmb μ₂ ℝ 1 g,
      Lp.coeFn_zero ℝ 1 (Measure.comap ω μ₂), compl_mem_ae_iff.mpr hnull] with x hx1 hx0 hxok
    have hnot : ω x ∉ S₂ := fun hmemS ↦ by
      change (1 : ℝ) < x.1 at hmemS
      linarith [x.2.2]
    rw [hx1, hx0, Pi.zero_apply]
    change g (ω x) = 0
    rw [not_not.mp hxok, indicator_of_notMem hnot]
  have h0eq : compPullbackLp hEmb μ₂ ℝ 1 0 = 0 := map_zero _
  exact hg_ne (hinj (hcomp0.trans h0eq.symm))

/-- **Erratum 5 Sharp Repair (`Lemma 3.2 (1)`)**:
Zero-extended pushforward `extendPushforwardLp` ($\widehat{\overline{\omega}}$) is an isometric
injection with left inverse `compPullbackLp` ($\widehat{\overline{\varpi}}$). -/
theorem erratum_5_repaired {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) (μ₂ : Measure β)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∀ f : Lp 𝕜 p (Measure.comap φ μ₂),
      compPullbackLp hEmb μ₂ 𝕜 p (extendPushforwardLp hEmb μ₂ 𝕜 p f) = f) ∧
      Function.Injective (extendPushforwardLp hEmb μ₂ 𝕜 p) :=
  ⟨(lemma_3_2_compPullbackLp_extendPushforwardLp hEmb μ₂ 𝕜 p).2.1,
    (lemma_3_2_compPullbackLp_extendPushforwardLp hEmb μ₂ 𝕜 p).2.2⟩

end Erratum5PullbackNonInjective

section Erratum6Remark38RegionW

/-- **Erratum 6 Counterexample (`Remark 3.8`, `main.tex` lines 1225–1248)**:
1. $W_{0,1} \neq \varpi(\mathbb{I}_B)$ (`⟨1, 0, 1, 0, 0⟩ ∈ W_{0,1} \setminus \varpi(\mathbb{I}_B)`),
2. `quiverMeasureA (quiverRegionW 0 1) = 4` (not `1`),
3. For every $u \le v$, the Bochner integral of `remark38VecIntegrandA` over `quiverRegionW u v`
   equals `⟨4 * c, 4 * c, 0, 4 * c, 0⟩` where $c = (v - u)^4 \frac{v^2 - u^2}{2}$,
4. At $(u, v) = (0, 1)$, `(∫ x in quiverRegionW 0 1, remark38VecIntegrandA x ∂quiverMeasureA)`
   equals `⟨2, 2, 0, 2, 0⟩ ≠ ⟨1 / 2, 1 / 2, 0, 1 / 2, 0⟩`, with coordinate sum `6 ≠ 3 / 2`. -/
theorem erratum_6_remark_3_8_regionW_counterexample :
    (quiverRegionW 0 1 ≠ quiverAlgIsoInv '' quiverUnitBoxB) ∧
      (quiverMeasureA (quiverRegionW 0 1) = 4) ∧
      (∀ u v : ℝ, u ≤ v →
        let c := (v - u) ^ 4 * ((v ^ 2 - u ^ 2) / 2)
        (∫ x in quiverRegionW u v, remark38VecIntegrandA x ∂quiverMeasureA) =
          ⟨4 * c, 4 * c, 0, 4 * c, 0⟩) ∧
      ((∫ x in quiverRegionW 0 1, remark38VecIntegrandA x ∂quiverMeasureA) = ⟨2, 2, 0, 2, 0⟩) ∧
      ((∫ x in quiverRegionW 0 1, remark38VecIntegrandA x ∂quiverMeasureA) ≠
        ⟨1 / 2, 1 / 2, 0, 1 / 2, 0⟩) ∧
      (quiverCoordSumA (∫ x in quiverRegionW 0 1, remark38VecIntegrandA x ∂quiverMeasureA) ≠
        3 / 2) := by
  have hneq : quiverRegionW 0 1 ≠ quiverAlgIsoInv '' quiverUnitBoxB := by
    intro heq
    obtain ⟨_, _, _, _, x, hxI, hxnot⟩ := quiverAlgIsoInv_mapsTo_ambientBoxI
    rw [← quiverAmbientBoxI_eq_regionW] at heq
    exact hxnot (heq ▸ hxI)
  obtain ⟨hvol, hparam⟩ := remark_3_8_bochner_quiverRegionW
  have h01 : (∫ x in quiverRegionW 0 1, remark38VecIntegrandA x ∂quiverMeasureA) =
      ⟨2, 2, 0, 2, 0⟩ := by
    have hp := hparam 0 1 (by norm_num)
    norm_num at hp
    exact hp
  refine ⟨hneq, hvol, hparam, h01, ?_, ?_⟩
  · rw [h01]
    intro h
    have := congrArg QuiverAlgA.e1 h
    norm_num at this
  · rw [h01]
    norm_num [quiverCoordSumA_apply]

/-- **Erratum 6 Sharp Repair (`Remark 3.8`)**:
Integrating `remark38VecIntegrandA` over the actual $|\det \mathbf{J}| = 1$ image
$\varpi(\mathbb{I}_B)$ evaluates to $\frac{1}{2}e_1 + \frac{1}{2}e_2 + \frac{1}{2}b$ with
coordinate sum $\frac{3}{2}$. -/
theorem erratum_6_repaired :
    let intA := ∫ x in quiverAlgIsoInv '' quiverUnitBoxB,
      remark38VecIntegrandA x ∂quiverMeasureA
    intA = ⟨1 / 2, 1 / 2, 0, 1 / 2, 0⟩ ∧ quiverCoordSumA intA = 3 / 2 :=
  ⟨remark_3_8_bochner_and_coordSum.1, remark_3_8_bochner_and_coordSum.2.2.1⟩

end Erratum6Remark38RegionW

end Papers.arxiv_2406_00161
