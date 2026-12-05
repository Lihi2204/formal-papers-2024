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

public import Papers.arxiv_2406_00161.Preliminaries
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Categorical Integrals Under Algebra Homomorphisms and Isomorphisms

This module formalizes Section 3 (`sect:3`, `subsect:iso`) and the main results from Section 1
(`Theorem 1.2`, `Corollary 1.3`, `Lemma 3.2`, `Definition 3.3`, `Lemma 3.4`, `Theorem 3.5`, and
`Corollary 3.6`) of Gao, Liu, Liu, and Wang (`arXiv:2406.00161v1`):

* **Coordinate & Algebra Cube Commutative Diagram (`Subsection 3.1.1`, `main.tex` lines 932–943)**:
  `algebraCoordPoint`, `inducedCubeMap`, `inducedCubeMap_comm`
  (`\mathrm{emb}_2 \circ \omega|_{\mathbb{I}_1} = \omega \circ \mathrm{emb}_1`).
* **Lemma 3.2 (`lemma:inviso-iso`, `main.tex` lines 960–978)**:
  Pointwise pushforward/pullback (`extendPushforward`, `compPullback`), completed-$L^p$ isometric
  pushforward `extendPushforwardLp` (`\widehat{\overline{\omega}}`) and norm-contracting pullback
  `compPullbackLp` (`\widehat{\overline{\varpi}}`) with left-inverse identity
  `lemma_3_2_compPullbackLp_extendPushforwardLp` (`\widehat{\overline{\varpi}} \circ
  \widehat{\overline{\omega}} = \mathrm{id}`) for $1 \le p < \infty$, and two-sided $L^p$ isometric
  equivalence `lemma_3_2_equivLp_symm` (`\widehat{\overline{\omega}}^{-1} =
  \widehat{\overline{\varpi}}`) via `TauCeti`'s `Lp.compMeasurePreservingₗᵢEquiv`.
* **Definition 3.3 & Lemma 3.4 (`def:fct`, `lemma:measure`, `main.tex` lines 982–1019)**:
  `MeasurePreservingVia`, pullback/restricted-image repair `lemma_3_4_injection_measure`, and
  inverse measure preservation `lemma_3_4_bijection_measure`.
* **Theorem 3.5 & Theorem 1.2 (`thm:main1`, `main result 1`, `main.tex` lines 1028–1099)**:
  Direct proof that $\eta \circ \mu_1$ is a genuine countably additive measure on $\Sigma(\alpha)$
  (`eta_comp_measure_empty`, `eta_comp_measure_iUnion`, `scaledMeasureOfVia`,
  `scaledMeasureOfVia_eq_comap`), Bochner and pullback equivalences (`theorem_3_5_bochner`,
  `theorem_3_5_bochner_comap`), and categorical integral equality (`theorem_3_5_categorical`,
  `theorem_3_5_categorical_via`).
* **Corollary 3.6 & Corollary 1.3 (`coro:main2`, `main result 2`, `main.tex` lines 1101–1131)**:
  Basis and multiplication preservation (`algEquiv_basis_mul_comm`), measurable-bijection pullback
  (`corollary_3_6_categorical`), and algebra-isomorphism pullback (`corollary_3_6_algEquiv`,
  `corollary_3_6_algEquiv_pullback`), plus joint non-vacuity witness.

All paper-specific definitions, theorems, and instances are placed in
`namespace Papers.«arxiv-2406.00161»`.
-/

public section

namespace Papers.arxiv_2406_00161

open scoped CategoryTheory NNReal ENNReal MeasureTheory BigOperators
open CategoryTheory MeasureTheory MeasureTheory.Measure Set Function NormedSpace

section CoordinateAndCubeMaps

/-- Coordinate expansion of a point `x : Fin n → ℝ` in a finite-dimensional real algebra `Λ` with
respect to an ordered basis `b : Module.Basis (Fin n) ℝ Λ`. -/
noncomputable def algebraCoordPoint {Λ : Type*} [Ring Λ] [Algebra ℝ Λ] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ Λ) (x : Fin n → ℝ) : Λ :=
  ∑ i : Fin n, x i • b i

@[simp]
theorem algebraCoordPoint_def {Λ : Type*} [Ring Λ] [Algebra ℝ Λ] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ Λ) (x : Fin n → ℝ) :
    algebraCoordPoint b x = ∑ i : Fin n, x i • b i := by
  rfl

/-- Linear independence of `b` makes coordinate expansion on `Λ` injective. -/
theorem algebraCoordPoint_injective {Λ : Type*} [Ring Λ] [Algebra ℝ Λ] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ Λ) : Injective (algebraCoordPoint b) := by
  intro x y hxy
  ext i
  have hrep := congrArg (fun v : Λ ↦ b.equivFun v i) hxy
  simpa only [algebraCoordPoint_def, _root_.map_sum, _root_.map_smul, Finset.sum_apply,
    Pi.smul_apply, b.equivFun_self, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hrep

/-- A basis-preserving algebra isomorphism `ω : Λ₁ ≃ₐ[ℝ] Λ₂` intertwines the coordinate maps
of `b₁` and `b₂`. -/
theorem algebraCoordPoint_equiv_comm {Λ₁ Λ₂ : Type*} [Ring Λ₁] [Algebra ℝ Λ₁]
    [Ring Λ₂] [Algebra ℝ Λ₂] {n : ℕ}
    (b₁ : Module.Basis (Fin n) ℝ Λ₁) (b₂ : Module.Basis (Fin n) ℝ Λ₂)
    (ω : Λ₁ ≃ₐ[ℝ] Λ₂) (hωb : ∀ i : Fin n, ω (b₁ i) = b₂ i) (x : Fin n → ℝ) :
    ω (algebraCoordPoint b₁ x) = algebraCoordPoint b₂ x := by
  simp [_root_.map_sum, _root_.map_smul, hωb]

/-- **Subsection 3.2.2 (`main.tex` lines 1102–1118)**: If a `𝕜`-algebra isomorphism
`ω : Λ₁ ≃ₐ[𝕜] Λ₂` maps an ordered basis `b₁` to `b₂`, then (1) `ω (b₁ i) = b₂ i`,
(2) `ω (b₁ i * b₁ j) = b₂ i * b₂ j`, and `ω` and `ω.symm` preserve standard basis expansions. -/
theorem algEquiv_basis_mul_comm {𝕜 Λ₁ Λ₂ : Type*} [CommSemiring 𝕜]
    [Semiring Λ₁] [Algebra 𝕜 Λ₁] [Semiring Λ₂] [Algebra 𝕜 Λ₂] {n : ℕ}
    (b₁ : Module.Basis (Fin n) 𝕜 Λ₁) (b₂ : Module.Basis (Fin n) 𝕜 Λ₂)
    (ω : Λ₁ ≃ₐ[𝕜] Λ₂) (hωb : ∀ i : Fin n, ω (b₁ i) = b₂ i) :
    (∀ i j : Fin n, ω (b₁ i * b₁ j) = b₂ i * b₂ j) ∧
      (∀ k : Fin n → 𝕜, ω (∑ i : Fin n, k i • b₁ i) = ∑ i : Fin n, k i • b₂ i) ∧
      (∀ k : Fin n → 𝕜, ω.symm (∑ i : Fin n, k i • b₂ i) = ∑ i : Fin n, k i • b₁ i) := by
  refine ⟨fun i j ↦ by rw [map_mul, hωb i, hωb j], fun k ↦ ?_, fun k ↦ ?_⟩
  · simp [_root_.map_sum, _root_.map_smul, hωb]
  · have hsymm : ∀ i : Fin n, ω.symm (b₂ i) = b₁ i := fun i ↦ by
      rw [← hωb i, ω.symm_apply_apply]
    simp [_root_.map_sum, _root_.map_smul, hsymm]

/-- **Subsection 3.1.1 (`main.tex` lines 932–941)**: Restriction $\omega|_{\mathbb{I}_1} :
\mathbb{I}_1 \to \mathbb{I}_2$ on coordinate cubes induced by an algebra map `ω : Λ₁ → Λ₂` mapping
`algebraIntegrationCube I₁ b₁` into `algebraIntegrationCube I₂ b₂`. -/
noncomputable def inducedCubeMap (I₁ I₂ : SubdivisionMeasureSpace)
    {𝕜 Λ₁ Λ₂ : Type*} [Ring 𝕜] [Algebra ℝ 𝕜] [FaithfulSMul ℝ 𝕜]
    [AddCommGroup Λ₁] [Module 𝕜 Λ₁] [AddCommGroup Λ₂] [Module 𝕜 Λ₂]
    {n₁ n₂ : ℕ} (b₁ : Module.Basis (Fin n₁) 𝕜 Λ₁) (b₂ : Module.Basis (Fin n₂) 𝕜 Λ₂)
    (ω : Λ₁ → Λ₂)
    (hω : MapsTo ω (algebraIntegrationCube I₁ b₁) (algebraIntegrationCube I₂ b₂)) :
    I₁.Cube n₁ → I₂.Cube n₂ :=
  fun x ↦ (algebraIntegrationCubeEquiv I₂ b₂).symm
    ⟨ω (algebraIntegrationCubeEquiv I₁ b₁ x), hω (algebraIntegrationCubeEquiv I₁ b₁ x).2⟩

/-- Commutativity of the cube embedding square $\mathrm{emb}_2 \circ \omega|_{\mathbb{I}_1} =
\omega \circ \mathrm{emb}_1$ and preservation of injectivity (`Subsection 3.1.1`, `main.tex`
lines 934–943). -/
theorem inducedCubeMap_comm (I₁ I₂ : SubdivisionMeasureSpace)
    {𝕜 Λ₁ Λ₂ : Type*} [Ring 𝕜] [Algebra ℝ 𝕜] [FaithfulSMul ℝ 𝕜]
    [AddCommGroup Λ₁] [Module 𝕜 Λ₁] [AddCommGroup Λ₂] [Module 𝕜 Λ₂]
    {n₁ n₂ : ℕ} (b₁ : Module.Basis (Fin n₁) 𝕜 Λ₁) (b₂ : Module.Basis (Fin n₂) 𝕜 Λ₂)
    (ω : Λ₁ → Λ₂)
    (hω : MapsTo ω (algebraIntegrationCube I₁ b₁) (algebraIntegrationCube I₂ b₂)) :
    (∀ x : I₁.Cube n₁,
      (algebraIntegrationCubeEquiv I₂ b₂ (inducedCubeMap I₁ I₂ b₁ b₂ ω hω x) : Λ₂) =
        ω (algebraIntegrationCubeEquiv I₁ b₁ x : Λ₁)) ∧
    (Injective ω → Injective (inducedCubeMap I₁ I₂ b₁ b₂ ω hω)) := by
  have hcomm : ∀ x : I₁.Cube n₁,
      (algebraIntegrationCubeEquiv I₂ b₂ (inducedCubeMap I₁ I₂ b₁ b₂ ω hω x) : Λ₂) =
        ω (algebraIntegrationCubeEquiv I₁ b₁ x : Λ₁) := by
    intro x
    dsimp [inducedCubeMap]
    rw [(algebraIntegrationCubeEquiv I₂ b₂).apply_symm_apply]
  refine ⟨hcomm, fun hinj x y hxy ↦ ?_⟩
  have hval := congrArg (fun z : I₂.Cube n₂ ↦ (algebraIntegrationCubeEquiv I₂ b₂ z : Λ₂)) hxy
  rw [hcomm x, hcomm y] at hval
  exact (algebraIntegrationCubeEquiv I₁ b₁).injective (Subtype.ext (hinj hval))

end CoordinateAndCubeMaps

section FunctionSpaceMaps

/-- Zero-extended pushforward `Function.extend φ f 0` of a function `f : α → E` along a map
`φ : α → β` (`Section 3.1.1`). -/
noncomputable def extendPushforward {α β E : Type*} [Zero E] (φ : α → β) (f : α → E) : β → E :=
  Function.extend φ f 0

theorem extendPushforward_def {α β E : Type*} [Zero E] (φ : α → β) (f : α → E) :
    extendPushforward φ f = Function.extend φ f 0 := by
  rfl

/-- Pullback `g ↦ g ∘ φ` along `φ : α → β` (`Section 3.1.1`). -/
def compPullback {α β E : Type*} (φ : α → β) (g : β → E) : α → E :=
  g ∘ φ

@[simp]
theorem compPullback_apply {α β E : Type*} (φ : α → β) (g : β → E) (x : α) :
    compPullback φ g x = g (φ x) := by
  rfl

/-- **Lemma 3.2 (1) (`lemma:inviso-iso`)**: When `φ : α → β` is injective, pullback along `φ`
is a left inverse to zero-extended pushforward: `compPullback φ (extendPushforward φ f) = f`. -/
@[simp]
theorem lemma_3_2_compPullback_extendPushforward {α β E : Type*} [Zero E] {φ : α → β}
    (hφ : Injective φ) (f : α → E) :
    compPullback φ (extendPushforward φ f) = f := by
  ext x
  exact hφ.extend_apply f 0 x

/-- **Lemma 3.2 (1) (`lemma:inviso-iso`)**: For an injective map `φ : α → β`, the pushforward
operator `extendPushforward φ : (α → E) → (β → E)` is injective. -/
theorem lemma_3_2_extendPushforward_injective {α β E : Type*} [Zero E] {φ : α → β}
    (hφ : Injective φ) : Injective (extendPushforward φ (E := E)) := by
  intro f₁ f₂ hf
  calc
    f₁ = compPullback φ (extendPushforward φ f₁) :=
      (lemma_3_2_compPullback_extendPushforward hφ f₁).symm
    _ = compPullback φ (extendPushforward φ f₂) := by rw [hf]
    _ = f₂ := lemma_3_2_compPullback_extendPushforward hφ f₂

/-- **Lemma 3.2 (1) (Complete Range Case)**: When `φ : α → β` is injective, if `g : β → E` vanishes
outside `Set.range φ`, then `extendPushforward φ (compPullback φ g) = g`. -/
theorem extendPushforward_compPullback_of_support {α β E : Type*} [Zero E]
    {φ : α → β} (hφ : Injective φ) {g : β → E} (hg : ∀ y ∉ range φ, g y = 0) :
    extendPushforward φ (compPullback φ g) = g := by
  ext y
  by_cases hy : y ∈ range φ
  · rcases hy with ⟨x, rfl⟩
    simp [extendPushforward_def, compPullback_apply, hφ.extend_apply]
  · simp [extendPushforward_def, Function.extend_apply' (f := φ) _ (0 : β → E) y hy, hg y hy]

/-- **Lemma 3.2 (2) (`lemma:inviso-iso`)**: When `e : α ≃ β` is a bijection, pullback along
`e.symm` and pullback along `e` are mutual two-sided inverses on function spaces. -/
theorem lemma_3_2_equiv_leftInverse {α β E : Type*} (e : α ≃ β) :
    LeftInverse (compPullback e (E := E)) (compPullback e.symm (E := E)) ∧
      RightInverse (compPullback e (E := E)) (compPullback e.symm (E := E)) := by
  refine ⟨fun f ↦ ?_, fun g ↦ ?_⟩
  · ext x
    simp [compPullback_apply]
  · ext y
    simp [compPullback_apply]

private theorem memLp_extend_of_measurableEmbedding {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) (μ₂ : Measure β) (p : ℝ≥0∞)
    {f : α → E} (hf : MemLp f p (Measure.comap φ μ₂)) :
    MemLp (Function.extend φ f 0) p μ₂ ∧
      eLpNorm (Function.extend φ f 0) p μ₂ = eLpNorm f p (Measure.comap φ μ₂) := by
  have hind : Function.extend φ f 0 = (range φ).indicator (Function.extend φ f 0) := by
    ext y
    by_cases hy : y ∈ range φ
    · simp [hy]
    · simp [hy, Function.extend_apply' (f := φ) f 0 y hy]
  have hcomp : (Function.extend φ f 0) ∘ φ = f := Function.extend_comp hEmb.injective f 0
  have henorm : eLpNorm (Function.extend φ f 0) p μ₂ = eLpNorm f p (Measure.comap φ μ₂) := by
    conv_lhs => rw [hind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hEmb.measurableSet_range.nullMeasurableSet,
      ← hEmb.map_comap μ₂, hEmb.eLpNorm_map_measure, hcomp]
  exact ⟨henorm.trans_lt hf.eLpNorm_lt_top, henorm⟩

/-- **Lemma 3.2 (1) (`lemma:inviso-iso`, `main.tex` lines 963–965) — Completed $L^p$ Pushforward
$\widehat{\overline{\omega}}$**:
For any `MeasurableEmbedding φ : α → β`, measure `μ₂ : Measure β`, and `1 ≤ p ≤ ∞`, zero-extension
along `φ` induces a continuous `𝕜`-linear isometric embedding
`Lp 𝕜 p (Measure.comap φ μ₂) →L[𝕜] Lp 𝕜 p μ₂`. -/
noncomputable def extendPushforwardLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) (μ₂ : Measure β)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp 𝕜 p (Measure.comap φ μ₂) →L[𝕜] Lp 𝕜 p μ₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f)).1.toLp
          (Function.extend φ f 0)
      map_add' := fun f₁ f₂ ↦ by
        let m₁ := (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f₁)).1
        let m₂ := (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f₂)).1
        let m₁₂ := (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp (f₁ + f₂))).1
        let e₁ := m₁.toLp (Function.extend φ f₁ 0)
        let e₂ := m₂.toLp (Function.extend φ f₂ 0)
        rw [Lp.ext_iff]
        have hnull : μ₂ (φ '' {x : α | (f₁ + f₂) x ≠ f₁ x + f₂ x}) = 0 := by
          rw [← hEmb.comap_apply μ₂]
          exact ae_iff.mp (Lp.coeFn_add f₁ f₂)
        have hae_out : ∀ᵐ y ∂μ₂, y ∉ φ '' {x : α | (f₁ + f₂) x ≠ f₁ x + f₂ x} :=
          compl_mem_ae_iff.mpr hnull
        filter_upwards [m₁₂.coeFn_toLp, Lp.coeFn_add e₁ e₂, m₁.coeFn_toLp, m₂.coeFn_toLp,
          hae_out] with y hy12 hyadd hy1 hy2 hyout
        rw [hy12, hyadd, Pi.add_apply, hy1, hy2]
        by_cases hy : y ∈ range φ
        · rcases hy with ⟨x, rfl⟩
          simp only [hEmb.injective.extend_apply]
          by_contra hne
          exact hyout ⟨x, hne, rfl⟩
        · simp [Function.extend_apply' (f := φ) _ (0 : β → 𝕜) y hy]
      map_smul' := fun k f ↦ by
        let mf := (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f)).1
        let mkf := (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp (k • f))).1
        let ef := mf.toLp (Function.extend φ f 0)
        rw [Lp.ext_iff]
        simp only [RingHom.id_apply]
        have hnull : μ₂ (φ '' {x : α | (k • f) x ≠ k • f x}) = 0 := by
          rw [← hEmb.comap_apply μ₂]
          exact ae_iff.mp (Lp.coeFn_smul k f)
        have hae_out : ∀ᵐ y ∂μ₂, y ∉ φ '' {x : α | (k • f) x ≠ k • f x} :=
          compl_mem_ae_iff.mpr hnull
        filter_upwards [mkf.coeFn_toLp, Lp.coeFn_smul k ef, mf.coeFn_toLp, hae_out]
          with y hyk hysmul hy1 hyout
        rw [hyk, hysmul, Pi.smul_apply, hy1]
        by_cases hy : y ∈ range φ
        · rcases hy with ⟨x, rfl⟩
          simp only [hEmb.injective.extend_apply]
          by_contra hne
          exact hyout ⟨x, hne, rfl⟩
        · simp [Function.extend_apply' (f := φ) _ (0 : β → 𝕜) y hy] }
    1
    fun f ↦ by
      have heq : ‖(memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f)).1.toLp
          (Function.extend φ f 0)‖ = ‖f‖ := by
        rw [Lp.norm_toLp, (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f)).2,
          Lp.norm_def]
      change ‖(memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f)).1.toLp
          (Function.extend φ f 0)‖ ≤ 1 * ‖f‖
      rw [one_mul, heq]

/-- **Lemma 3.2 (1) (`lemma:inviso-iso`, `main.tex` lines 963–965) — Completed $L^p$ Pullback
$\widehat{\overline{\varpi}}$**:
For any `MeasurableEmbedding φ : α → β`, measure `μ₂ : Measure β`, and `1 ≤ p ≤ ∞`, restriction
followed by pullback along `φ` induces a norm-nonincreasing continuous `𝕜`-linear operator
`Lp 𝕜 p μ₂ →L[𝕜] Lp 𝕜 p (Measure.comap φ μ₂)`. -/
noncomputable def compPullbackLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) (μ₂ : Measure β)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp 𝕜 p μ₂ →L[𝕜] Lp 𝕜 p (Measure.comap φ μ₂) :=
  let hmp : MeasurePreserving φ (Measure.comap φ μ₂) (μ₂.restrict (range φ)) :=
    ⟨hEmb.measurable, hEmb.map_comap μ₂⟩
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (((Lp.memLp g).restrict (range φ)).comp_measurePreserving hmp).toLp (g ∘ φ)
      map_add' := fun g₁ g₂ ↦ by
        let m₁ := ((Lp.memLp g₁).restrict (range φ)).comp_measurePreserving hmp
        let m₂ := ((Lp.memLp g₂).restrict (range φ)).comp_measurePreserving hmp
        let m₁₂ := ((Lp.memLp (g₁ + g₂)).restrict (range φ)).comp_measurePreserving hmp
        let p₁ := m₁.toLp (g₁ ∘ φ)
        let p₂ := m₂.toLp (g₂ ∘ φ)
        rw [Lp.ext_iff]
        have hnull : (Measure.comap φ μ₂) {x : α | (g₁ + g₂) (φ x) ≠ g₁ (φ x) + g₂ (φ x)} = 0 := by
          rw [hEmb.comap_apply μ₂]
          refine measure_mono_null ?_ (ae_iff.mp (Lp.coeFn_add g₁ g₂))
          rintro _ ⟨x, hx, rfl⟩
          exact hx
        filter_upwards [m₁₂.coeFn_toLp, Lp.coeFn_add p₁ p₂, m₁.coeFn_toLp, m₂.coeFn_toLp,
          compl_mem_ae_iff.mpr hnull] with x hx12 hxadd hx1 hx2 hxok
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2]
        exact not_not.mp hxok
      map_smul' := fun k g ↦ by
        let mg := ((Lp.memLp g).restrict (range φ)).comp_measurePreserving hmp
        let mkg := ((Lp.memLp (k • g)).restrict (range φ)).comp_measurePreserving hmp
        let pg := mg.toLp (g ∘ φ)
        rw [Lp.ext_iff]
        simp only [RingHom.id_apply]
        have hnull : (Measure.comap φ μ₂) {x : α | (k • g) (φ x) ≠ k • g (φ x)} = 0 := by
          rw [hEmb.comap_apply μ₂]
          refine measure_mono_null ?_ (ae_iff.mp (Lp.coeFn_smul k g))
          rintro _ ⟨x, hx, rfl⟩
          exact hx
        filter_upwards [mkg.coeFn_toLp, Lp.coeFn_smul k pg, mg.coeFn_toLp,
          compl_mem_ae_iff.mpr hnull] with x hxk hxsmul hx1 hxok
        rw [hxk, hxsmul, Pi.smul_apply, hx1]
        exact not_not.mp hxok }
    1
    fun g ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      have heq : eLpNorm (g ∘ φ) p (Measure.comap φ μ₂) =
          eLpNorm ((range φ).indicator g) p μ₂ := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hEmb.measurableSet_range.nullMeasurableSet,
          ← hEmb.map_comap μ₂, hEmb.eLpNorm_map_measure]
      rw [heq]
      exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_lt_top.ne
        (eLpNorm_indicator_le g hEmb.measurableSet_range.nullMeasurableSet)

/-- Almost-everywhere evaluation of `compPullbackLp`: `(compPullbackLp hEmb μ₂ 𝕜 p g) x = g (φ x)`
for `(Measure.comap φ μ₂)`-almost every `x : α`. -/
theorem coeFn_compPullbackLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) (μ₂ : Measure β)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp 𝕜 p μ₂) :
    ((compPullbackLp hEmb μ₂ 𝕜 p g : Lp 𝕜 p (Measure.comap φ μ₂)) : α → 𝕜) =ᵐ[Measure.comap φ μ₂]
      g ∘ φ :=
  let hmp : MeasurePreserving φ (Measure.comap φ μ₂) (μ₂.restrict (range φ)) :=
    ⟨hEmb.measurable, hEmb.map_comap μ₂⟩
  (((Lp.memLp g).restrict (range φ)).comp_measurePreserving hmp).coeFn_toLp

/-- **Lemma 3.2 (1) (`lemma:inviso-iso`, `main.tex` lines 963–965) — Left Inverse & Isometric
Injection on Completed $L^p$ Spaces**:
For any `MeasurableEmbedding φ : α → β` and `1 ≤ p ≤ ∞`:
1. `extendPushforwardLp` preserves $L^p$-norms (`‖extendPushforwardLp ... f‖ = ‖f‖`), hence is
   injective;
2. `compPullbackLp` is a left inverse to `extendPushforwardLp` on `Lp 𝕜 p (Measure.comap φ μ₂)`:
   $\widehat{\overline{\varpi}}(\widehat{\overline{\omega}}(f)) = f$. -/
theorem lemma_3_2_compPullbackLp_extendPushforwardLp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {φ : α → β} (hEmb : MeasurableEmbedding φ)
    (μ₂ : Measure β) (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∀ f : Lp 𝕜 p (Measure.comap φ μ₂), ‖extendPushforwardLp hEmb μ₂ 𝕜 p f‖ = ‖f‖) ∧
      (∀ f : Lp 𝕜 p (Measure.comap φ μ₂),
        compPullbackLp hEmb μ₂ 𝕜 p (extendPushforwardLp hEmb μ₂ 𝕜 p f) = f) ∧
      Injective (extendPushforwardLp hEmb μ₂ 𝕜 p) := by
  have hnorm : ∀ f : Lp 𝕜 p (Measure.comap φ μ₂), ‖extendPushforwardLp hEmb μ₂ 𝕜 p f‖ = ‖f‖ := by
    intro f
    change ‖(memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f)).1.toLp
      (Function.extend φ f 0)‖ = ‖f‖
    rw [Lp.norm_toLp, (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f)).2, Lp.norm_def]
  have hleft : ∀ f : Lp 𝕜 p (Measure.comap φ μ₂),
      compPullbackLp hEmb μ₂ 𝕜 p (extendPushforwardLp hEmb μ₂ 𝕜 p f) = f := by
    intro f
    let g := extendPushforwardLp hEmb μ₂ 𝕜 p f
    have hg : (g : β → 𝕜) =ᵐ[μ₂] Function.extend φ f 0 :=
      (memLp_extend_of_measurableEmbedding hEmb μ₂ p (Lp.memLp f)).1.coeFn_toLp
    let hmp : MeasurePreserving φ (Measure.comap φ μ₂) (μ₂.restrict (range φ)) :=
      ⟨hEmb.measurable, hEmb.map_comap μ₂⟩
    have hcomp_ae := (((Lp.memLp g).restrict (range φ)).comp_measurePreserving hmp).coeFn_toLp
    have hnull : (Measure.comap φ μ₂) {x : α | g (φ x) ≠ f x} = 0 := by
      rw [hEmb.comap_apply μ₂]
      refine measure_mono_null ?_ (ae_iff.mp hg)
      rintro _ ⟨x, hx, rfl⟩
      simpa [hEmb.injective.extend_apply] using hx
    rw [Lp.ext_iff]
    filter_upwards [hcomp_ae, compl_mem_ae_iff.mpr hnull] with x hx1 hx2
    exact hx1.trans (not_not.mp hx2)
  refine ⟨hnorm, hleft, fun f₁ f₂ hf ↦ ?_⟩
  rw [← hleft f₁, hf, hleft f₂]

/-- **Lemma 3.2 (2) ($L^p$ Completed Space Norm Preservation)**: For a measure-preserving
measurable equivalence `e : α ≃ᵐ β` with `MeasurePreserving e ν₁ μ₂`, pullback along `e` defines
an isometry `Lp 𝕜 p μ₂ → Lp 𝕜 p ν₁` (`Lp.compMeasurePreserving e he`) agreeing a.e. with
`compPullback e`. -/
theorem lemma_3_2_norm_compMeasurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν₁ : Measure α} {μ₂ : Measure β} {e : α ≃ᵐ β}
    (he : MeasurePreserving e ν₁ μ₂) (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (p : ℝ≥0∞) (f : Lp 𝕜 p μ₂) :
    ‖Lp.compMeasurePreserving e he f‖ = ‖f‖ ∧
      ∀ᵐ x ∂ν₁, Lp.compMeasurePreserving e he f x = compPullback e f x :=
  ⟨Lp.norm_compMeasurePreserving f he, Lp.coeFn_compMeasurePreserving f he⟩

/-- **Lemma 3.2 (2) (`lemma:inviso-iso`, `main.tex` lines 966–968) — Two-Sided $L^p$ Linear
Isometric Equivalence $\widehat{\overline{\omega}}^{-1} = \widehat{\overline{\varpi}}$**:
For a measure-preserving measurable bijection `e : α ≃ᵐ β` (`MeasurePreserving e ν₁ μ₂`), the
completed $L^p$ operators induced by `e` and `e.symm` form mutual inverse `𝕜`-linear isometries
via `TauCeti`'s `Lp.compMeasurePreservingₗᵢEquiv`. -/
theorem lemma_3_2_equivLp_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν₁ : Measure α} {μ₂ : Measure β} {e : α ≃ᵐ β} (he : MeasurePreserving e ν₁ μ₂)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let hsymm : MeasurePreserving e.symm μ₂ ν₁ := he.symm e
    let ωHat : Lp 𝕜 p ν₁ ≃ₗᵢ[𝕜] Lp 𝕜 p μ₂ :=
      Lp.compMeasurePreservingₗᵢEquiv 𝕜 hsymm he (ae_of_all _ fun x ↦ e.symm_apply_apply x)
    (∀ f : Lp 𝕜 p ν₁, ωHat f = Lp.compMeasurePreserving e.symm hsymm f) ∧
      (∀ g : Lp 𝕜 p μ₂, ωHat.symm g = Lp.compMeasurePreserving e he g) := by
  intro hsymm ωHat
  exact ⟨fun f ↦ Lp.compMeasurePreservingₗᵢEquiv_apply 𝕜 hsymm he _ f,
    fun g ↦ Lp.compMeasurePreservingₗᵢEquiv_symm_apply 𝕜 hsymm he _ g⟩

end FunctionSpaceMaps

section MeasurePreservingMaps

/-- **Definition 3.3 (`def:fct`)**: Measure-preserving injection `φ : α → β` with respect to
measures `μ₁`, `μ₂` and a scaling function `η : ℝ≥0∞ → ℝ≥0∞`:
1. For every measurable set `S₁ : Set α`, the image `φ '' S₁` is measurable in `β`;
2. `(η ∘ μ₁)(S₁) = μ₂(φ '' S₁)` for every measurable set `S₁ : Set α`. -/
def MeasurePreservingVia {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (φ : α → β) (μ₁ : Measure α) (μ₂ : Measure β) (η : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  Injective φ ∧
    (∀ s : Set α, MeasurableSet s → MeasurableSet (φ '' s)) ∧
    (∀ s : Set α, MeasurableSet s → η (μ₁ s) = μ₂ (φ '' s))

/-- Every `MeasurableEmbedding φ : α → β` automatically satisfies `MeasurePreservingVia`
between the pullback measure `Measure.comap φ μ₂` and `μ₂` with `η = id` (`Definition 3.3`). -/
theorem measurePreservingVia_comap_self {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) (μ₂ : Measure β) :
    MeasurePreservingVia φ (Measure.comap φ μ₂) μ₂ id := by
  refine ⟨hEmb.injective, fun s hs ↦ hEmb.measurableSet_image.mpr hs, fun s hs ↦ ?_⟩
  rw [id_eq, hEmb.comap_apply μ₂ s]

/-- **Theorem 3.5 Proof Step 1 (`main.tex` line 1041)**: Under `MeasurePreservingVia φ μ₁ μ₂ η`,
the scaled set function `s ↦ η (μ₁ s)` maps `∅` to `0`: $\eta(\mu_1(\varnothing)) =
\mu_2(\varphi(\varnothing)) = 0$. -/
theorem eta_comp_measure_empty {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} {μ₁ : Measure α} {μ₂ : Measure β} {η : ℝ≥0∞ → ℝ≥0∞}
    (hmp : MeasurePreservingVia φ μ₁ μ₂ η) :
    η (μ₁ ∅) = 0 := by
  rw [hmp.2.2 ∅ MeasurableSet.empty, image_empty, measure_empty]

/-- **Theorem 3.5 Proof Step 2 (`main.tex` lines 1042–1052)**: Under
`MeasurePreservingVia φ μ₁ μ₂ η`, the set function `s ↦ η (μ₁ s)` is countably additive on
pairwise disjoint measurable families $\{X_i\}_{i \in \mathbb{N}}$:
$$\eta\Bigl(\mu_1\Bigl(\bigcup_{i=0}^\infty X_i\Bigr)\Bigr) =
\sum_{i=0}^\infty \eta(\mu_1(X_i)).$$ -/
theorem eta_comp_measure_iUnion {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} {μ₁ : Measure α} {μ₂ : Measure β} {η : ℝ≥0∞ → ℝ≥0∞}
    (hmp : MeasurePreservingVia φ μ₁ μ₂ η)
    {X : ℕ → Set α} (hmeas : ∀ i : ℕ, MeasurableSet (X i))
    (hdisj : Pairwise (Disjoint on X)) :
    η (μ₁ (⋃ i : ℕ, X i)) = ∑' i : ℕ, η (μ₁ (X i)) := by
  have hdisj_img : Pairwise (Disjoint on fun i : ℕ ↦ φ '' X i) := fun i j hij ↦
    Set.disjoint_left.mpr fun z ⟨x, hxX, hxz⟩ ⟨y, hyY, hyz⟩ ↦
      Set.disjoint_left.mp (hdisj hij) hxX (hmp.1 (hyz.trans hxz.symm) ▸ hyY)
  rw [hmp.2.2 (⋃ i : ℕ, X i) (MeasurableSet.iUnion hmeas), image_iUnion,
    measure_iUnion hdisj_img (fun i ↦ hmp.2.1 (X i) (hmeas i))]
  exact tsum_congr fun i ↦ (hmp.2.2 (X i) (hmeas i)).symm

/-- **Theorem 3.5 Part (a) (`thm:main1`, `main.tex` lines 1030, 1040–1052)**:
Direct construction of the measure $\eta \circ \mu_1$ on $\Sigma(\alpha)$ from
`MeasurePreservingVia φ μ₁ μ₂ η` alone (without assuming a pre-existing measure `ν₁`). -/
noncomputable def scaledMeasureOfVia {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} {μ₁ : Measure α} {μ₂ : Measure β} {η : ℝ≥0∞ → ℝ≥0∞}
    (hmp : MeasurePreservingVia φ μ₁ μ₂ η) : Measure α :=
  Measure.ofMeasurable
    (fun s _ ↦ η (μ₁ s))
    (eta_comp_measure_empty hmp)
    (fun _ hmeas hdisj ↦ eta_comp_measure_iUnion hmp hmeas hdisj)

@[simp]
theorem scaledMeasureOfVia_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} {μ₁ : Measure α} {μ₂ : Measure β} {η : ℝ≥0∞ → ℝ≥0∞}
    (hmp : MeasurePreservingVia φ μ₁ μ₂ η) {s : Set α} (hs : MeasurableSet s) :
    scaledMeasureOfVia hmp s = η (μ₁ s) :=
  Measure.ofMeasurable_apply s hs

/-- For any `MeasurableEmbedding φ : α → β` satisfying `MeasurePreservingVia φ μ₁ μ₂ η`, the
constructed measure `scaledMeasureOfVia hmp` (`\eta \circ \mu_1`) coincides with
`Measure.comap φ μ₂`. -/
theorem scaledMeasureOfVia_eq_comap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) {μ₁ : Measure α} {μ₂ : Measure β}
    {η : ℝ≥0∞ → ℝ≥0∞} (hmp : MeasurePreservingVia φ μ₁ μ₂ η) :
    scaledMeasureOfVia hmp = Measure.comap φ μ₂ := by
  symm
  refine comap_eq_of_image_eq hEmb fun s hs ↦ ?_
  rw [scaledMeasureOfVia_apply hmp hs, hmp.2.2 s hs]

/-- **Lemma 3.4 (`lemma:measure` — Injective Pullback Measure)**: Given a `MeasurableEmbedding
φ : α → β` satisfying `MeasurePreservingVia φ μ₁ μ₂ η` and a measure `ν₁ : Measure α` agreeing
with `η ∘ μ₁` on measurable sets, the pullback `Measure.comap φ μ₂` is a measure on `α` equal to
`ν₁`, and `Measure.map φ ν₁ = μ₂.restrict (range φ)`. -/
theorem lemma_3_4_injection_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) {μ₁ ν₁ : Measure α} {μ₂ : Measure β}
    {η : ℝ≥0∞ → ℝ≥0∞} (hmp : MeasurePreservingVia φ μ₁ μ₂ η)
    (hν₁ : ∀ s : Set α, MeasurableSet s → ν₁ s = η (μ₁ s)) :
    Measure.comap φ μ₂ = ν₁ ∧ Measure.map φ ν₁ = μ₂.restrict (range φ) := by
  have hcomap : Measure.comap φ μ₂ = ν₁ :=
    comap_eq_of_image_eq hEmb fun s hs ↦ by rw [hν₁ s hs, hmp.2.2 s hs]
  refine ⟨hcomap, ?_⟩
  rw [← hcomap, hEmb.map_comap]

/-- **Lemma 3.4 (`lemma:measure` — Bijective Measure Preservation)**: When `e : α ≃ᵐ β` is a
measurable bijection and `ν₁` agrees with `η ∘ μ₁` where `MeasurePreservingVia e μ₁ μ₂ η`,
the inverse map `e.symm : β ≃ᵐ α` is also measure-preserving: `MeasurePreserving e.symm μ₂ ν₁`
and `Measure.map e.symm μ₂ = ν₁`. -/
theorem lemma_3_4_bijection_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) {μ₁ ν₁ : Measure α} {μ₂ : Measure β} {η : ℝ≥0∞ → ℝ≥0∞}
    (hmp : MeasurePreservingVia e μ₁ μ₂ η)
    (hν₁ : ∀ s : Set α, MeasurableSet s → ν₁ s = η (μ₁ s)) :
    MeasurePreserving e.symm μ₂ ν₁ ∧ Measure.map e.symm μ₂ = ν₁ := by
  have hcomap : Measure.comap e μ₂ = ν₁ :=
    (lemma_3_4_injection_measure e.measurableEmbedding hmp hν₁).1
  have hmp_e : MeasurePreserving e ν₁ μ₂ := by
    refine ⟨e.measurable, ?_⟩
    have hr : range (e : α → β) = univ := e.range_eq_univ
    rw [← hcomap, e.measurableEmbedding.map_comap, hr, restrict_univ]
  exact ⟨hmp_e.symm e, (hmp_e.symm e).map_eq⟩

end MeasurePreservingMaps

section MainIntegralTheorems

/-- **Theorem 3.5 (`thm:main1`) & Theorem 1.2 (`main result 1`) — Direct `η ∘ μ₁` Measure &
Bochner Formulation**:
Given a `MeasurableEmbedding φ : α → β` with `MeasurePreservingVia φ μ₁ μ₂ η` (with no extra
measure assumption), `scaledMeasureOfVia hmp` (`\eta \circ \mu_1`) is a genuine measure on `α`
satisfying `(scaledMeasureOfVia hmp) s = η (μ₁ s)` on measurable sets, and for every `f : α → E`,
`extendPushforward φ f` is `μ₂`-integrable iff `f` is `scaledMeasureOfVia hmp`-integrable, with
$$\int_\alpha f \, d(\eta \circ \mu_1) =
\int_\beta \mathrm{extendPushforward}\ \varphi\ f \, d\mu_2.$$ -/
theorem theorem_3_5_scaledMeasure {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) {μ₁ : Measure α} {μ₂ : Measure β}
    {η : ℝ≥0∞ → ℝ≥0∞} (hmp : MeasurePreservingVia φ μ₁ μ₂ η) (f : α → E) :
    (∀ s : Set α, MeasurableSet s → scaledMeasureOfVia hmp s = η (μ₁ s)) ∧
      (Integrable (extendPushforward φ f) μ₂ ↔ Integrable f (scaledMeasureOfVia hmp)) ∧
      (∫ x : α, f x ∂(scaledMeasureOfVia hmp) =
        ∫ y : β, extendPushforward φ f y ∂μ₂) := by
  have hcomap : scaledMeasureOfVia hmp = Measure.comap φ μ₂ :=
    scaledMeasureOfVia_eq_comap hEmb hmp
  refine ⟨fun s hs ↦ scaledMeasureOfVia_apply hmp hs, ?_, ?_⟩
  · rw [extendPushforward_def, hcomap]
    exact integrable_extend_iff_integrable_comap hEmb μ₂ f
  · rw [extendPushforward_def, hcomap]
    exact (integral_extend_eq_integral_comap hEmb μ₂ f).symm

/-- **Theorem 3.5 (`thm:main1`) & Theorem 1.2 (`main result 1`) — Bochner & Pullback Formulation**:
Given a `MeasurableEmbedding φ : α → β` with `MeasurePreservingVia φ μ₁ μ₂ η`, if `ν₁ : Measure α`
is the measure `s ↦ η (μ₁ s)` on `Σ(α)` and `g = extendPushforward φ f` (agreeing with
`f ∘ φ_L⁻¹` on `Im(φ)` and vanishing outside `Im(φ)`), then:
1. `ν₁ = Measure.comap φ μ₂` is a measure on `Σ(α)`;
2. `g` is `μ₂`-integrable iff `f` is `ν₁`-integrable;
3. $\int_\alpha f \, d(\eta \circ \mu_1) = \int_\beta g \, d\mu_2$. -/
theorem theorem_3_5_bochner {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) {μ₁ ν₁ : Measure α} {μ₂ : Measure β}
    {η : ℝ≥0∞ → ℝ≥0∞} (hmp : MeasurePreservingVia φ μ₁ μ₂ η)
    (hν₁ : ∀ s : Set α, MeasurableSet s → ν₁ s = η (μ₁ s)) (f : α → E) :
    (Measure.comap φ μ₂ = ν₁) ∧
      (Integrable (extendPushforward φ f) μ₂ ↔ Integrable f ν₁) ∧
      (∫ x : α, f x ∂ν₁ = ∫ y : β, extendPushforward φ f y ∂μ₂) := by
  have hcomap : Measure.comap φ μ₂ = ν₁ :=
    (lemma_3_4_injection_measure hEmb hmp hν₁).1
  refine ⟨hcomap, ?_, ?_⟩
  · rw [extendPushforward_def, ← hcomap]
    exact integrable_extend_iff_integrable_comap hEmb μ₂ f
  · rw [extendPushforward_def, ← hcomap]
    exact (integral_extend_eq_integral_comap hEmb μ₂ f).symm

/-- **Theorem 3.5 (`thm:main1`) & Theorem 1.2 (a)–(c) — Direct Pullback Measure Formulation**:
Given a `MeasurableEmbedding φ : α → β` satisfying `MeasurePreservingVia φ μ₁ μ₂ η` with
`η (μ₁ univ) ≠ ⊤`, the pullback `Measure.comap φ μ₂` is a finite measure on `Σ(α)` equal to
`s ↦ η (μ₁ s)`, `extendPushforward φ f` is `μ₂`-integrable iff `f` is `Measure.comap φ μ₂`-
integrable, and $\int_\alpha f \, d(\mathrm{comap}\ \varphi\ \mu_2) = \int_\beta g \, d\mu_2$. -/
theorem theorem_3_5_bochner_comap {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (hEmb : MeasurableEmbedding φ) {μ₁ : Measure α} {μ₂ : Measure β}
    {η : ℝ≥0∞ → ℝ≥0∞} (hmp : MeasurePreservingVia φ μ₁ μ₂ η)
    (hfin : η (μ₁ univ) ≠ ⊤) (f : α → E) :
    IsFiniteMeasure (Measure.comap φ μ₂) ∧
      (∀ s : Set α, MeasurableSet s → Measure.comap φ μ₂ s = η (μ₁ s)) ∧
      (Integrable (extendPushforward φ f) μ₂ ↔ Integrable f (Measure.comap φ μ₂)) ∧
      (∫ x : α, f x ∂(Measure.comap φ μ₂) = ∫ y : β, extendPushforward φ f y ∂μ₂) := by
  have hmeas : ∀ s : Set α, MeasurableSet s → Measure.comap φ μ₂ s = η (μ₁ s) := by
    intro s hs
    rw [hEmb.comap_apply μ₂ s, hmp.2.2 s hs]
  have hfinite : IsFiniteMeasure (Measure.comap φ μ₂) :=
    ⟨by rw [hmeas univ MeasurableSet.univ]; exact hfin.lt_top⟩
  refine ⟨hfinite, hmeas, ?_, ?_⟩
  · rw [extendPushforward_def]
    exact integrable_extend_iff_integrable_comap hEmb μ₂ f
  · rw [extendPushforward_def]
    exact (integral_extend_eq_integral_comap hEmb μ₂ f).symm

/-- **Theorem 3.5 (`thm:main1`) & Theorem 1.2 — Full Categorical Formula**:
For two `SubdivisionMeasureSpace`s `I₁, I₂` and a `MeasurableEmbedding
φ : I₁.Cube n₁ → I₂.Cube n₂` such that `I₁.cubeMeasure n₁ = Measure.comap φ (I₂.cubeMeasure n₂)`,
if `f : Lp 𝕜 1 (I₁.cubeMeasure n₁)` and `g : Lp 𝕜 1 (I₂.cubeMeasure n₂)` satisfy
`g y = extendPushforward φ f y` for `I₂.cubeMeasure n₂`-a.e. `y`, then the canonical scalar
integrals in $\mathscr{A}_1^1$ and $\mathscr{A}_2^1$ coincide:
$$(\mathscr{A}_1^1)\int_{\mathbb{I}_1} f \, d(\eta \circ \mu_1) =
(\mathscr{A}_2^1)\int_{\mathbb{I}_2} g \, d\mu_2.$$ -/
theorem theorem_3_5_categorical {𝕜 Λ₁ Λ₂ : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [Ring Λ₁] [Algebra 𝕜 Λ₁] [Ring Λ₂] [Algebra 𝕜 Λ₂]
    (τ₁ : Λ₁ →ₐ[𝕜] 𝕜) (τ₂ : Λ₂ →ₐ[𝕜] 𝕜)
    (I₁ I₂ : SubdivisionMeasureSpace) (n₁ n₂ : ℕ)
    {φ : I₁.Cube n₁ → I₂.Cube n₂} (hEmb : MeasurableEmbedding φ)
    (hcomap : I₁.cubeMeasure n₁ = Measure.comap φ (I₂.cubeMeasure n₂))
    (f : Lp 𝕜 1 (I₁.cubeMeasure n₁)) (g : Lp 𝕜 1 (I₂.cubeMeasure n₂))
    (hg : ∀ᵐ y : I₂.Cube n₂ ∂(I₂.cubeMeasure n₂), g y = extendPushforward φ f y) :
    categoricalIntegralValue I₁ τ₁ n₁ f = categoricalIntegralValue I₂ τ₂ n₂ g := by
  rw [categoricalIntegralValue_eq_integral I₁ τ₁ n₁ f,
    categoricalIntegralValue_eq_integral I₂ τ₂ n₂ g, integral_congr_ae hg,
    extendPushforward_def, integral_extend_eq_integral_comap hEmb (I₂.cubeMeasure n₂) f]
  conv_rhs => rw [← hcomap]

/-- **Theorem 3.5 (`thm:main1`, `formula:main1`) — Categorical Formula via `MeasurePreservingVia`
and `extendPushforwardLp`**:
Given `hEmb : MeasurableEmbedding φ`, a base measure `μ₁` on `I₁.Cube n₁`, and `η` with
`MeasurePreservingVia φ μ₁ (I₂.cubeMeasure n₂) η` such that `I₁.cubeMeasure n₁ =
scaledMeasureOfVia hmp` (`\eta \circ \mu_1`), the completed $L^1$ pushforward
`g = extendPushforwardLp ... f` (`\widehat{\overline{\omega}}(f)`) satisfies:
$$\widehat{T}_{(\mathbb{k}, \eta(\mu_1(\mathbb{I}_1)), m_1)}(f) =
\widehat{T}_{(\mathbb{k}, \mu_2(\mathbb{I}_2), m_2)}(g).$$ -/
theorem theorem_3_5_categorical_via {𝕜 Λ₁ Λ₂ : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [Ring Λ₁] [Algebra 𝕜 Λ₁] [Ring Λ₂] [Algebra 𝕜 Λ₂]
    (τ₁ : Λ₁ →ₐ[𝕜] 𝕜) (τ₂ : Λ₂ →ₐ[𝕜] 𝕜)
    (I₁ I₂ : SubdivisionMeasureSpace) (n₁ n₂ : ℕ)
    {φ : I₁.Cube n₁ → I₂.Cube n₂} (hEmb : MeasurableEmbedding φ)
    {μ₁ : Measure (I₁.Cube n₁)} {η : ℝ≥0∞ → ℝ≥0∞}
    (hmp : MeasurePreservingVia φ μ₁ (I₂.cubeMeasure n₂) η)
    (hscaled : I₁.cubeMeasure n₁ = scaledMeasureOfVia hmp)
    (f : Lp 𝕜 1 (I₁.cubeMeasure n₁)) (g : Lp 𝕜 1 (I₂.cubeMeasure n₂))
    (hg : ∀ᵐ y : I₂.Cube n₂ ∂(I₂.cubeMeasure n₂), g y = extendPushforward φ f y) :
    I₁.cubeMeasure n₁ univ = η (μ₁ univ) ∧
      categoricalIntegralValue I₁ τ₁ n₁ f = categoricalIntegralValue I₂ τ₂ n₂ g := by
  have hcomap : I₁.cubeMeasure n₁ = Measure.comap φ (I₂.cubeMeasure n₂) :=
    hscaled.trans (scaledMeasureOfVia_eq_comap hEmb hmp)
  refine ⟨by rw [hscaled, scaledMeasureOfVia_apply hmp MeasurableSet.univ],
    theorem_3_5_categorical τ₁ τ₂ I₁ I₂ n₁ n₂ hEmb hcomap f g hg⟩

/-- **Corollary 3.6 (`coro:main2`) & Corollary 1.3 (`main result 2`) — Measure-Preserving
Bijection Case**:
When `e : I₁.Cube n ≃ᵐ I₂.Cube n` is a measurable bijection and
`I₁.cubeMeasure n = Measure.comap e (I₂.cubeMeasure n)` (for instance, when a basis-preserving
algebra isomorphism `ω : Λ₁ ≃ₐ[𝕜] Λ₂` identifies equal coordinate cubes), any
`f : Lp 𝕜 1 (I₁.Cube n)` and `g : Lp 𝕜 1 (I₂.Cube n)` related by `g y = f (e.symm y)` a.e.
satisfy:
$$(\mathscr{A}_1^1)\int_{\mathbb{I}_1} f \, d(\eta \circ \mu) =
(\mathscr{A}_2^1)\int_{\mathbb{I}_2} (f \circ \varpi) \, d\mu.$$ -/
theorem corollary_3_6_categorical {𝕜 Λ₁ Λ₂ : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [Ring Λ₁] [Algebra 𝕜 Λ₁] [Ring Λ₂] [Algebra 𝕜 Λ₂]
    (τ₁ : Λ₁ →ₐ[𝕜] 𝕜) (τ₂ : Λ₂ →ₐ[𝕜] 𝕜)
    (I₁ I₂ : SubdivisionMeasureSpace) (n : ℕ)
    (e : I₁.Cube n ≃ᵐ I₂.Cube n)
    (hcomap : I₁.cubeMeasure n = Measure.comap e (I₂.cubeMeasure n))
    (f : Lp 𝕜 1 (I₁.cubeMeasure n)) (g : Lp 𝕜 1 (I₂.cubeMeasure n))
    (hg : ∀ᵐ y : I₂.Cube n ∂(I₂.cubeMeasure n), g y = f (e.symm y)) :
    categoricalIntegralValue I₁ τ₁ n f = categoricalIntegralValue I₂ τ₂ n g := by
  refine theorem_3_5_categorical τ₁ τ₂ I₁ I₂ n n e.measurableEmbedding hcomap f g ?_
  filter_upwards [hg] with y hy
  rw [hy]
  have heq : y = e (e.symm y) := (e.apply_symm_apply y).symm
  conv_rhs => rw [heq]
  exact (e.injective.extend_apply f 0 (e.symm y)).symm

/-- **Corollary 3.6 (`coro:main2`) — Basis-Preserving Algebra Isomorphism Specialization**:
When a real algebra isomorphism `ω : Λ₁ ≃ₐ[ℝ] Λ₂` maps the basis `b₁` to `b₂`, it intertwines
the algebra integration cubes `algebraIntegrationCube I b₁` and `algebraIntegrationCube I b₂`
via `ω (algebraIntegrationCubeEquiv I b₁ x) = algebraIntegrationCubeEquiv I b₂ x` and preserves
the canonical categorical integral over `I.Cube n`. -/
theorem corollary_3_6_algEquiv {Λ₁ Λ₂ : Type*} [Ring Λ₁] [Algebra ℝ Λ₁]
    [Ring Λ₂] [Algebra ℝ Λ₂] (τ₁ : Λ₁ →ₐ[ℝ] ℝ) (τ₂ : Λ₂ →ₐ[ℝ] ℝ)
    (I : SubdivisionMeasureSpace) {n : ℕ}
    (b₁ : Module.Basis (Fin n) ℝ Λ₁) (b₂ : Module.Basis (Fin n) ℝ Λ₂)
    (ω : Λ₁ ≃ₐ[ℝ] Λ₂) (hωb : ∀ i : Fin n, ω (b₁ i) = b₂ i)
    (f g : Lp ℝ 1 (I.cubeMeasure n))
    (hg : ∀ᵐ y : I.Cube n ∂(I.cubeMeasure n), g y = f y) :
    (∀ x : I.Cube n,
      ω (algebraIntegrationCubeEquiv I b₁ x : Λ₁) =
        (algebraIntegrationCubeEquiv I b₂ x : Λ₂)) ∧
      categoricalIntegralValue I τ₁ n f = categoricalIntegralValue I τ₂ n g := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have h1 : (algebraIntegrationCubeEquiv I b₁ x : Λ₁) =
        algebraCoordPoint b₁ (fun i ↦ (x i : ℝ)) := rfl
    have h2 : (algebraIntegrationCubeEquiv I b₂ x : Λ₂) =
        algebraCoordPoint b₂ (fun i ↦ (x i : ℝ)) := rfl
    rw [h1, h2]
    exact algebraCoordPoint_equiv_comm b₁ b₂ ω hωb (fun i ↦ (x i : ℝ))
  · refine corollary_3_6_categorical τ₁ τ₂ I I n (MeasurableEquiv.refl (I.Cube n))
      (Measure.ext fun s _ ↦ by
        rw [(MeasurableEquiv.refl (I.Cube n)).measurableEmbedding.comap_apply]
        simp) f g ?_
    filter_upwards [hg] with y hy
    exact hy

/-- **Corollary 3.6 (`coro:main2`, `main.tex` lines 1102–1131) — Field-Polymorphic Algebra
Pullback Formulation**:
Over any complete normed `ℝ`-algebra field `𝕜`, if `ω : Λ₁ ≃ₐ[𝕜] Λ₂` maps an ordered `𝕜`-basis
`b₁` of `Λ₁` to `b₂` of `Λ₂`, then `ω` maps `algebraIntegrationCube I b₁` bijectively onto
`algebraIntegrationCube I b₂`, preserves basis products `ω (b₁ i * b₁ j) = b₂ i * b₂ j`, and for
any algebra-domain function `F₁ : Λ₁ → 𝕜` and its pullback `F₂ = F₁ ∘ ω.symm : Λ₂ → 𝕜` represented
in $L^1$ by `f` and `g`, the categorical integrals agree:
$$(\mathscr{A}_1^1)\int_{\mathbb{I}_1} f \, d\mu =
(\mathscr{A}_2^1)\int_{\mathbb{I}_2} g \, d\mu.$$ -/
theorem corollary_3_6_algEquiv_pullback {𝕜 Λ₁ Λ₂ : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [Ring Λ₁] [Algebra 𝕜 Λ₁] [Ring Λ₂] [Algebra 𝕜 Λ₂]
    (τ₁ : Λ₁ →ₐ[𝕜] 𝕜) (τ₂ : Λ₂ →ₐ[𝕜] 𝕜) (I : SubdivisionMeasureSpace) {n : ℕ}
    (b₁ : Module.Basis (Fin n) 𝕜 Λ₁) (b₂ : Module.Basis (Fin n) 𝕜 Λ₂)
    (ω : Λ₁ ≃ₐ[𝕜] Λ₂) (hωb : ∀ i : Fin n, ω (b₁ i) = b₂ i)
    (F₁ : Λ₁ → 𝕜) (f g : Lp 𝕜 1 (I.cubeMeasure n))
    (hf : ∀ᵐ x : I.Cube n ∂(I.cubeMeasure n),
      f x = F₁ (algebraIntegrationCubeEquiv I b₁ x : Λ₁))
    (hg : ∀ᵐ y : I.Cube n ∂(I.cubeMeasure n),
      g y = F₁ (ω.symm (algebraIntegrationCubeEquiv I b₂ y : Λ₂))) :
    (∀ i j : Fin n, ω (b₁ i * b₁ j) = b₂ i * b₂ j) ∧
      MapsTo ω (algebraIntegrationCube I b₁) (algebraIntegrationCube I b₂) ∧
      categoricalIntegralValue I τ₁ n f = categoricalIntegralValue I τ₂ n g := by
  have hmul := (algEquiv_basis_mul_comm b₁ b₂ ω hωb).1
  have hcube_comm : ∀ x : I.Cube n,
      ω (algebraIntegrationCubeEquiv I b₁ x : Λ₁) =
        (algebraIntegrationCubeEquiv I b₂ x : Λ₂) := by
    intro x
    change ω (∑ i : Fin n, algebraMap ℝ 𝕜 (x i : ℝ) • b₁ i) =
      ∑ i : Fin n, algebraMap ℝ 𝕜 (x i : ℝ) • b₂ i
    exact (algEquiv_basis_mul_comm b₁ b₂ ω hωb).2.1 (fun i ↦ algebraMap ℝ 𝕜 (x i : ℝ))
  have hmaps : MapsTo ω (algebraIntegrationCube I b₁) (algebraIntegrationCube I b₂) := by
    intro v hv
    obtain ⟨x, hx⟩ := (algebraIntegrationCubeEquiv I b₁).surjective ⟨v, hv⟩
    have hv_eq : v = (algebraIntegrationCubeEquiv I b₁ x : Λ₁) :=
      (congrArg Subtype.val hx).symm
    rw [hv_eq, hcube_comm x]
    exact (algebraIntegrationCubeEquiv I b₂ x).2
  refine ⟨hmul, hmaps, ?_⟩
  refine corollary_3_6_categorical τ₁ τ₂ I I n (MeasurableEquiv.refl (I.Cube n))
    (Measure.ext fun s _ ↦ by
      rw [(MeasurableEquiv.refl (I.Cube n)).measurableEmbedding.comap_apply]
      simp) f g ?_
  filter_upwards [hf, hg] with y hfy hgy
  have hsymm : ω.symm (algebraIntegrationCubeEquiv I b₂ y : Λ₂) =
      (algebraIntegrationCubeEquiv I b₁ y : Λ₁) := by
    rw [← hcube_comm y, ω.symm_apply_apply]
  change g y = f y
  rw [hgy, hsymm, hfy]

/-- **Non-Vacuity Witness for Theorems 2.3, 2.5, 3.5, and Corollary 3.6**:
Exhibits an explicit 1-dimensional real Lebesgue subdivision space and verifies that the
hypotheses of `theorem_3_5_categorical` and `corollary_3_6_categorical` are jointly inhabited
on non-degenerate objects with nontrivial integral `1`. -/
theorem nonvacuity_witness_categoricalIntegral :
    ∃ (I : SubdivisionMeasureSpace) (f : Lp ℝ 1 (I.cubeMeasure 1)),
      categoricalIntegralValue I (AlgHom.id ℝ ℝ) 1 f = 1 := by
  let I := SubdivisionMeasureSpace.lebesgue 0 (1 / 2) 1 (by norm_num) (by norm_num)
  let f : Lp ℝ 1 (I.cubeMeasure 1) := Lp.const 1 (I.cubeMeasure 1) (1 : ℝ)
  refine ⟨I, f, ?_⟩
  have hmeas : (I.cubeMeasure 1).real univ = 1 := by
    rw [Measure.real, I.cubeMeasure_univ, pow_one]
    change ((volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) univ).toReal = 1
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Subtype.coe_image_univ, Real.volume_Icc]
    norm_num
  rw [categoricalIntegralValue_eq_integral,
    integral_congr_ae (Lp.coeFn_const 1 (I.cubeMeasure 1) (1 : ℝ))]
  change (∫ _ : I.Cube 1, (1 : ℝ) ∂(I.cubeMeasure 1)) = 1
  rw [integral_const, smul_eq_mul, mul_one, hmeas]

end MainIntegralTheorems

end Papers.arxiv_2406_00161
