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

public import PaperLib.Analysis.NormedSpace.AugmentedModule.Integration
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Preliminaries on Augmented Normed Modules and Categorical Integration

This module formalizes Section 2 (`sec:preliminaries`) of Gao, Liu, Liu, and Wang
(`arXiv:2406.00161v1`):

* **Subsection 2.1** (`main.tex`, lines 529–660): normed $(\Lambda, \tau)$-modules, the
  $\ell^p$-normed finite-dimensional algebra $(\Lambda, \|\cdot\|_p)$ (`algebraLpNorm_eq_sum_rpow`),
  and the metric completion $\widehat{M}$ as a Banach $(\Lambda, \tau)$-module
  (`completion_norm_smul_eq_tau`).
* **Definitions 2.1 & 2.2** (`IntegralNormedObj`, `IntegralBanachObj`, `forgetToNormedFunctor`):
  the integral normed and Banach $(\Lambda, \tau)$-module categories $\mathscr{N}^p_\Lambda$ and
  $\mathscr{A}^p_\Lambda$, sequential limit preservation $\delta(\lim x_i) = \lim \delta(x_i)$
  (`merge_tendsto_lim`), and the full and faithful subcategory inclusion
  $\mathscr{A}^p_\Lambda \hookrightarrow \mathscr{N}^p_\Lambda$.
* **Theorem 2.3** (`thm:LLHZpre-1`): the uncompleted elementary simple object
  $(\mathbf{S}_\tau(\mathbb{I}_\Lambda), \mathbf{1}_{\mathbb{I}_\Lambda}, \gamma_\xi)$ in
  $\mathscr{N}^p_\Lambda$, existence and uniqueness of
  $T_{(N, v, \delta)} \in \mathrm{Hom}_{\mathscr{N}^p}((\mathbf{S}_\tau(\mathbb{I}_\Lambda),
  \mathbf{1}_{\mathbb{I}_\Lambda}, \gamma_\xi), (N, v, \delta))$ for any $(N, v, \delta)$ in
  $\mathscr{A}^p_\Lambda$, initiality of $\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$ in
  $\mathscr{A}^p_\Lambda$, and unique extension to $\widehat{T}_{(N, v, \delta)}$.
* **Definition 2.4** (`def:sfct.spaces`): step function filtration $\{E_u\}_{u \in \mathbb{N}}$,
  $E_0 \simeq_{\mathbb{k}} \mathbb{k}$, monotonicity $E_0 \subseteq E_1 \subseteq \cdots$, density
  of $\bigcup_{u} E_u$ in $\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$ (`limEu=S`), and the
  step-integral square $T_{u+1} \circ \gamma_\xi = m \circ T_u^{\oplus 2^n}$.
* **Theorem 2.5** (`thm:LLHZpre-2`) & **Equation (2.5)** (`analy.lim`): Bochner comparison,
  unit mass, $\Lambda$-equivariance, and repaired order-comparison for
  $\widehat{T}_{(\mathbb{k}, \mu(\mathbb{I}_\Lambda), m)}$ (`Theorem 2.5 (1)`), Lebesgue
  identification under `(L1)`–`(L6)` over $\mathbb{R}$ and $\mathbb{C}$ (`Theorem 2.5 (2)`), and
  sequential step-integral approximation (`analy.lim`).

In `Theorem 2.5 (1)` (`main.tex`, line 827), the preprint prints the reversed inequality
$\widehat{T}(|f|) \le |\widehat{T}(f)|$; see `README.md#formalization-notes` and `Errata.lean`
for a counterexample on $[0, 1]$ and the sharp repair $|\widehat{T}(f)| \le \widehat{T}(|f|)$
(`categoricalIntegral_abs_le`).
-/

public section

namespace Papers.arxiv_2406_00161

open scoped CategoryTheory NNReal ENNReal MeasureTheory BigOperators Topology
open CategoryTheory Filter MeasureTheory MeasureTheory.Measure Set NormedSpace

section NormedAndBanachModules

variable {𝕜 Λ : Type*} [NormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]

/-- Basis-coordinate $\ell^p$-norm identity on a finite-dimensional algebra $\Lambda$ equipped with
basis $b = \{b_1, \dots, b_n\}$ (`Subsection 2.1`, `main.tex` line 639):
$\|\sum_{i=1}^n k_i b_i\|_p = (\sum_{i=1}^n |k_i|^p)^{1/p}$ for $1 \le p < \infty$. -/
theorem algebraLpNorm_eq_sum_rpow {n : ℕ} (b : Module.Basis (Fin n) 𝕜 Λ) (τ : Λ →ₐ[𝕜] 𝕜)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x : AlgebraLpSpace b τ p) :
    ‖x‖ = (∑ i : Fin n, ‖AlgebraLpSpace.toFunEquiv x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
  AlgebraLpSpace.norm_eq_sum_rpow hp x

/-- Cauchy completion $\widehat{M}$ of a normed $(\Lambda, \tau)$-module $M$ carries a complete
Banach $(\Lambda, \tau)$-module structure satisfying $\|a \cdot \widehat{x}\|_{\widehat{M}} =
|\tau(a)|\,\|\widehat{x}\|_{\widehat{M}}$ (`Subsection 2.1`, `Steps 1–3`, `main.tex`
lines 646–660). -/
theorem completion_norm_smul_eq_tau (τ : Λ →ₐ[𝕜] 𝕜) {M : Type*} [NormedAddCommGroup M]
    [NormedSpace 𝕜 M] [Module Λ M] [IsScalarTower 𝕜 Λ M] [NormedAugmentedModule 𝕜 Λ τ M]
    [UniformContinuousConstSMul Λ M] (a : Λ) (x : UniformSpace.Completion M) :
    ‖a • x‖ = ‖τ a‖ * ‖x‖ ∧
      ∀ m : M, ((a • m : M) : UniformSpace.Completion M) = a • (m : UniformSpace.Completion M) :=
  ⟨completion_norm_smul_eq (τ := τ) a x, fun m ↦ UniformSpace.Completion.coe_smul a m⟩

end NormedAndBanachModules

section CategoricalFramework

variable {𝕜 Λ : Type*} [NontriviallyNormedField 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
  (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ) (w : (Fin n → Bool) → ℝ)

/-- Object space $\mathscr{N}^p_\Lambda$ of integral normed $(\Lambda, \tau)$-modules
(`Definition 2.1`, `main.tex` lines 668–697). -/
abbrev IntegralNormedObj := IntegralNormedModule 𝕜 Λ τ n p w

/-- Object space $\mathscr{A}^p_\Lambda$ of integral Banach $(\Lambda, \tau)$-modules
(`Definition 2.2`, `main.tex` lines 699–701). -/
abbrev IntegralBanachObj := IntegralBanachModule 𝕜 Λ τ n p w

/-- Underlying object of $\mathscr{N}^p_\Lambda$ associated with an object of
$\mathscr{A}^p_\Lambda$ (`Definition 2.2`). -/
def forgetToNormedObj (N : IntegralBanachObj τ n p w) : IntegralNormedObj τ n p w :=
  N.toIntegralNormedModule

/-- Full subcategory inclusion functor $\mathscr{A}^p_\Lambda \hookrightarrow
\mathscr{N}^p_\Lambda$ (`Definition 2.2`, `main.tex` lines 699–701). -/
def forgetToNormedFunctor : IntegralBanachObj τ n p w ⥤ IntegralNormedObj τ n p w where
  obj N := N.toIntegralNormedModule
  map f := f

/-- Faithfulness of the subcategory inclusion $\mathscr{A}^p_\Lambda \hookrightarrow
\mathscr{N}^p_\Lambda$ (`Definition 2.2`). -/
instance instFaithfulForgetToNormedFunctor :
    Functor.Faithful (forgetToNormedFunctor τ n p w) where
  map_injective h := h

/-- Fullness of the subcategory inclusion $\mathscr{A}^p_\Lambda \hookrightarrow
\mathscr{N}^p_\Lambda$ (`Definition 2.2`). -/
instance instFullForgetToNormedFunctor :
    Functor.Full (forgetToNormedFunctor τ n p w) where
  map_surjective f := ⟨f, rfl⟩

/-- The `p`-normed direct sum merge inequality on `(Fin n → Bool) → N` in `Definition 2.1`. -/
theorem merge_norm_le_sum (N : IntegralNormedObj τ n p w) (x : (Fin n → Bool) → N) :
    ‖N.merge x‖ ≤ (∑ δ : Fin n → Bool, w δ * ‖x δ‖ ^ p) ^ (1 / p) :=
  N.merge_norm_le x

/-- Sequential limit commutativity $\delta(\lim_{i \to \infty} x_i) = \lim_{i \to \infty}
\delta(x_i)$ for any convergent (in particular, monotone decreasing Cauchy) sequence in
$N^{\oplus_p 2^n}$ (`Definition 2.1`, `main.tex` lines 672–674). -/
theorem merge_tendsto_lim (N : IntegralNormedObj τ n p w)
    (x : ℕ → ((Fin n → Bool) → N)) (xLim : (Fin n → Bool) → N)
    (hx : Tendsto x atTop (𝓝 xLim)) :
    Tendsto (fun i ↦ N.merge (x i)) atTop (𝓝 (N.merge xLim)) :=
  (N.merge.continuous.tendsto xLim).comp hx

/-- The left scalar action by a fixed element `a : Λ'` on an object of
$\mathscr{N}^p_{\Lambda'}$ is continuous (`Definition 2.1`). -/
theorem smul_continuous_left {Λ' : Type*} [NormedRing Λ'] [NormedAlgebra 𝕜 Λ']
    (τ' : Λ' →ₐ[𝕜] 𝕜) (N : IntegralNormedModule 𝕜 Λ' τ' n p w) (a : Λ') :
    Continuous (fun m : N ↦ a • m) :=
  (uniformContinuousConstSMul_of_normedAugmentedModule τ' N).uniformContinuous_const_smul
    a |>.continuous

end CategoricalFramework

section InitialityTheorem

variable (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [Ring Λ] [Algebra 𝕜 Λ] (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [CompleteSpace 𝕜] in
private theorem elemSimple_juxtapose_mem (hp : p ≠ ⊤)
    (x : (Fin n → Bool) → I.elemSimpleSubmodule n 𝕜 p hp) :
    I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))) ∈
      I.elemSimpleSubmodule n 𝕜 p hp := by
  classical
  let u := Finset.univ.sup fun δ ↦
    Nat.find ((I.mem_elemSimpleSubmodule n 𝕜 p hp).mp (x δ).2)
  refine I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp (u + 1) ?_
  rw [I.mem_stepSubmodule_succ n 𝕜 p hp]
  exact ⟨fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n)), fun δ ↦
    I.stepSubmodule_mono n 𝕜 p hp (Finset.le_sup (Finset.mem_univ δ))
      (Nat.find_spec ((I.mem_elemSimpleSubmodule n 𝕜 p hp).mp (x δ).2)), rfl⟩

omit [CompleteSpace 𝕜] in
private noncomputable def elemSimpleJuxtaposeSubCLM (hp : p ≠ ⊤) :
    ((Fin n → Bool) → I.elemSimpleSubmodule n 𝕜 p hp) →L[𝕜]
      I.elemSimpleSubmodule n 𝕜 p hp :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n)),
          elemSimple_juxtapose_mem I n p hp x⟩
      map_add' := fun x y ↦ Subtype.ext <|
        map_add (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp)
          (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n)))
          (fun δ ↦ (y δ : Lp 𝕜 p (I.cubeMeasure n)))
      map_smul' := fun k x ↦ Subtype.ext <|
        map_smul (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp) k
          (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))) }
    1
    fun x ↦ by
      have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      change ‖I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))‖ ≤
        1 * ‖x‖
      rw [one_mul, I.norm_juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp]
      calc
        (∑ δ : Fin n → Bool,
            I.cubeWeight δ * ‖(x δ : Lp 𝕜 p (I.cubeMeasure n))‖ ^ p.toReal) ^
            (1 / p.toReal)
            ≤ (∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x‖ ^ p.toReal) ^ (1 / p.toReal) := by
              refine Real.rpow_le_rpow
                (Finset.sum_nonneg fun δ _ ↦ mul_nonneg (I.cubeWeight_nonneg δ) (by positivity))
                (Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm x δ) hp_pos.le)
                  (I.cubeWeight_nonneg δ))
                (by positivity)
        _ = ‖x‖ := by
              rw [← Finset.sum_mul, I.sum_cubeWeight n, one_mul,
                ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

omit [CompleteSpace 𝕜] in
/-- Restricted juxtaposition operator $\gamma_\xi : \mathbf{S}_\tau(\mathbb{I}_\Lambda)^{2^n} \to
\mathbf{S}_\tau(\mathbb{I}_\Lambda)$ on the uncompleted elementary simple submodule
(`Subsection 2.2.2`, `main.tex` lines 706–713). -/
noncomputable def elemSimpleJuxtaposeCLM (hp : p ≠ ⊤) :
    ((Fin n → Bool) → AugmentedModule τ (I.elemSimpleSubmodule n 𝕜 p hp)) →L[𝕜]
      AugmentedModule τ (I.elemSimpleSubmodule n 𝕜 p hp) :=
  (AugmentedModule.ofUnderlyingCLM τ (I.elemSimpleSubmodule n 𝕜 p hp)).comp
    ((elemSimpleJuxtaposeSubCLM I n p hp).comp
      (ContinuousLinearMap.pi fun δ ↦
        (AugmentedModule.toUnderlyingCLM τ (I.elemSimpleSubmodule n 𝕜 p hp)).comp
          (ContinuousLinearMap.proj δ)))

omit [CompleteSpace 𝕜] in
private theorem elemSimpleJuxtaposeCLM_coe (hp : p ≠ ⊤)
    (x : (Fin n → Bool) → AugmentedModule τ (I.elemSimpleSubmodule n 𝕜 p hp)) :
    ((AugmentedModule.toUnderlying (τ := τ) (elemSimpleJuxtaposeCLM I τ n p hp x) :
        I.elemSimpleSubmodule n 𝕜 p hp) : Lp 𝕜 p (I.cubeMeasure n)) =
      I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦
        ((AugmentedModule.toUnderlying (τ := τ) (x δ) :
          I.elemSimpleSubmodule n 𝕜 p hp) : Lp 𝕜 p (I.cubeMeasure n)) :=
  rfl

omit [CompleteSpace 𝕜] in
/-- The uncompleted elementary simple object $(\mathbf{S}_\tau(\mathbb{I}_\Lambda),
\mathbf{1}_{\mathbb{I}_\Lambda}, \gamma_\xi)$ in $\mathscr{N}^p_\Lambda$ (`Subsection 2.2.2`,
`main.tex` line 713). -/
noncomputable abbrev elementarySimpleNormedObj (hp : p ≠ ⊤) :
    IntegralNormedModule 𝕜 Λ τ n p.toReal I.cubeWeight where
  carrier := AugmentedModule τ (I.elemSimpleSubmodule n 𝕜 p hp)
  point := AugmentedModule.ofUnderlying (τ := τ)
    ⟨Lp.const p (I.cubeMeasure n) (1 : 𝕜),
      I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp 0
        (by rw [SubdivisionMeasureSpace.stepSubmodule_zero]; exact Submodule.subset_span rfl)⟩
  merge := elemSimpleJuxtaposeCLM I τ n p hp
  merge_smul a x := by
    apply (AugmentedModule.toUnderlying (τ := τ)).injective
    refine Subtype.ext ?_
    rw [elemSimpleJuxtaposeCLM_coe, AugmentedModule.toUnderlying_smul, Submodule.coe_smul,
      elemSimpleJuxtaposeCLM_coe]
    exact map_smul (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp) (τ a)
      (fun δ ↦ ((AugmentedModule.toUnderlying (τ := τ) (x δ) :
        I.elemSimpleSubmodule n 𝕜 p hp) : Lp 𝕜 p (I.cubeMeasure n)))
  merge_point := by
    apply (AugmentedModule.toUnderlying (τ := τ)).injective
    refine Subtype.ext ?_
    rw [elemSimpleJuxtaposeCLM_coe]
    exact I.juxtaposeLp_const (𝕜 := 𝕜) n 𝕜 p hp (1 : 𝕜)
  merge_norm_le x := by
    rw [← AugmentedModule.norm_toUnderlying, ← Submodule.norm_coe, elemSimpleJuxtaposeCLM_coe,
      I.norm_juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp]
    rfl

/-- The completed space $\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$ equipped with its
canonical Banach `(Λ, τ)`-module structure, point $\mathbf{1}_{\mathbb{I}_\Lambda}$, and
juxtaposition merge map (`Theorem 2.3` / `thm:LLHZpre-1`). -/
noncomputable abbrev completedIntegralSpace (hp : p ≠ ⊤) :
    IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight :=
  lpIntegralBanachModule I τ n p hp

/-- Dense isometric inclusion morphism $(\mathbf{S}_\tau(\mathbb{I}_\Lambda),
\mathbf{1}_{\mathbb{I}_\Lambda}, \gamma_\xi) \to
(\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}, \mathbf{1}_{\mathbb{I}_\Lambda},
\widehat{\gamma}_\xi)$ in $\mathscr{N}^p_\Lambda$ (`Theorem 2.3`, `main.tex` lines 713–726). -/
noncomputable def inclElemSimpleHom (hp : p ≠ ⊤) :
    elementarySimpleNormedObj I τ n p hp ⟶
      (completedIntegralSpace I τ n p hp).toIntegralNormedModule :=
  IntegralNormedHom.ofContinuousLinearMap
    ((AugmentedModule.ofUnderlyingCLM τ (Lp 𝕜 p (I.cubeMeasure n))).comp
      (((I.elemSimpleSubmodule n 𝕜 p hp).subtypeL).comp
        (AugmentedModule.toUnderlyingCLM τ (I.elemSimpleSubmodule n 𝕜 p hp))))
    (by
      apply (AugmentedModule.toUnderlying (τ := τ)).injective
      rfl)
    (fun x ↦ by
      apply (AugmentedModule.toUnderlying (τ := τ)).injective
      exact elemSimpleJuxtaposeCLM_coe I τ n p hp x)

/-- Distinguished identity function $\mathbf{1}_{\mathbb{I}_\Lambda}$ in
$\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$ (`Theorem 2.3`). -/
noncomputable def unitIndicatorPoint (hp : p ≠ ⊤) :
    completedIntegralSpace I τ n p hp :=
  (lpIntegralBanachModule I τ n p hp).point

/-- The unique morphism $\widehat{T}_{(N, v, \delta)} :
\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)} \to N$ in $\mathscr{A}^p_\Lambda$
(`Theorem 2.3` / `thm:LLHZpre-1`). -/
noncomputable def canonicalIntegralHom (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight) :
    completedIntegralSpace I τ n p hp ⟶ N :=
  initialIntegralHom I τ n p hp N

/-- The unique uncompleted morphism $T_{(N, v, \delta)} \in
\mathrm{Hom}_{\mathscr{N}^p}((\mathbf{S}_\tau(\mathbb{I}_\Lambda),
\mathbf{1}_{\mathbb{I}_\Lambda}, \gamma_\xi), (N, v, \delta))$ (`Theorem 2.3` / `thm:LLHZpre-1`,
`main.tex` lines 722–723). -/
noncomputable def uncompletedIntegralHom (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight) :
    elementarySimpleNormedObj I τ n p hp ⟶ N.toIntegralNormedModule :=
  inclElemSimpleHom I τ n p hp ≫ canonicalIntegralHom I τ n p hp N

/-- Initiality of $(\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)},
\mathbf{1}_{\mathbb{I}_\Lambda}, \widehat{\gamma}_\xi)$ in the category $\mathscr{A}^p_\Lambda$
for every $1 \le p < \infty$ (`Theorem 2.3` / `thm:LLHZpre-1`, `main.tex` line 714). -/
noncomputable def theorem_2_3_initiality (hp : p ≠ ⊤) :
    Limits.IsInitial (completedIntegralSpace I τ n p hp) :=
  lpIntegralBanachModuleIsInitial I τ n p hp

/-- Existence and uniqueness of $\widehat{T}_{(N, v, \delta)} :
\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)} \to N$ in $\mathscr{A}^p_\Lambda$
(`Theorem 2.3` / `thm:LLHZpre-1`). -/
theorem theorem_2_3_unique_hom (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight) :
    ∃ φ : completedIntegralSpace I τ n p hp ⟶ N,
      ∀ ψ : completedIntegralSpace I τ n p hp ⟶ N, ψ = φ :=
  ⟨canonicalIntegralHom I τ n p hp N, fun ψ ↦ unique_initialIntegralHom I τ n p hp N ψ⟩

/-- Uniqueness equality form of `Theorem 2.3` (`thm:LLHZpre-1`) on
$\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$. -/
theorem theorem_2_3_hom_eq (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (φ : completedIntegralSpace I τ n p hp ⟶ N) :
    φ = canonicalIntegralHom I τ n p hp N :=
  unique_initialIntegralHom I τ n p hp N φ

/-- Existence and uniqueness of the uncompleted morphism $T_{(N, v, \delta)} \in
\mathrm{Hom}_{\mathscr{N}^p}((\mathbf{S}_\tau(\mathbb{I}_\Lambda), \mathbf{1}_{\mathbb{I}_\Lambda},
\gamma_\xi), (N, v, \delta))$ together with its unique extension $\widehat{T}_{(N, v, \delta)} \in
\mathrm{Hom}_{\mathscr{A}^p}((\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)},
\mathbf{1}_{\mathbb{I}_\Lambda}, \widehat{\gamma}_\xi), (N, v, \delta))$ (`Theorem 2.3` /
`thm:LLHZpre-1`, `main.tex` lines 721–726). -/
theorem theorem_2_3_unique_extension (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight) :
    (∀ T : elementarySimpleNormedObj I τ n p hp ⟶ N.toIntegralNormedModule,
      T = uncompletedIntegralHom I τ n p hp N) ∧
    (∃! T_hat : completedIntegralSpace I τ n p hp ⟶ N,
      inclElemSimpleHom I τ n p hp ≫ T_hat = uncompletedIntegralHom I τ n p hp N) := by
  refine ⟨fun T ↦ ?_, canonicalIntegralHom I τ n p hp N, rfl, fun T_hat _ ↦
    theorem_2_3_hom_eq I τ n p hp N T_hat⟩
  let g : I.elemSimpleSubmodule n 𝕜 p hp →ₗ[𝕜] N :=
    T.toContinuousLinearMap.toLinearMap.comp
      (AugmentedModule.ofUnderlyingCLM τ (I.elemSimpleSubmodule n 𝕜 p hp)).toLinearMap
  have hg : g = I.elemSimpleLinearMap τ n p hp N.toIntegralNormedModule := by
    refine I.eq_elemSimpleLinearMap τ n p hp N.toIntegralNormedModule g ?_ ?_
    · intro _
      exact T.map_point
    · intro x hx
      have hm :
          AugmentedModule.ofUnderlying (τ := τ)
            (⟨I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp (fun δ ↦ (x δ : Lp 𝕜 p (I.cubeMeasure n))), hx⟩ :
              I.elemSimpleSubmodule n 𝕜 p hp) =
          (elementarySimpleNormedObj I τ n p hp).merge
            (fun δ ↦ AugmentedModule.ofUnderlying (τ := τ) (x δ)) := by
        apply (AugmentedModule.toUnderlying (τ := τ)).injective
        refine Subtype.ext ?_
        exact (elemSimpleJuxtaposeCLM_coe I τ n p hp _).symm
      exact (congrArg T.toContinuousLinearMap hm).trans
        (T.map_merge (fun δ ↦ AugmentedModule.ofUnderlying (τ := τ) (x δ)))
  refine IntegralNormedHom.ext_apply fun z ↦ ?_
  let f : I.elemSimpleSubmodule n 𝕜 p hp := AugmentedModule.toUnderlying (τ := τ) z
  change T.toContinuousLinearMap z =
    (uncompletedIntegralHom I τ n p hp N).toContinuousLinearMap z
  have h1 : T.toContinuousLinearMap z = g f := rfl
  have h2 : (uncompletedIntegralHom I τ n p hp N).toContinuousLinearMap z =
      I.elemSimpleLinearMap τ n p hp N.toIntegralNormedModule f :=
    initialIntegralHom_apply_elemSimple I τ n p hp N f
  rw [h1, hg, h2]

omit [CompleteSpace 𝕜] in
/-- Step-function filtration $E_u$ inside `Lp 𝕜 p (I.cubeMeasure n)` (`Definition 2.4` /
`def:sfct.spaces`, `main.tex` lines 758–774). -/
noncomputable abbrev stepSpace (hp : p ≠ ⊤) (u : ℕ) : Submodule 𝕜 (Lp 𝕜 p (I.cubeMeasure n)) :=
  I.stepSubmodule n 𝕜 p hp u

omit [CompleteSpace 𝕜] in
/-- Linear isomorphism $\mathbb{k} \simeq_{\mathbb{k}} E_0$ at the base of the step-function
tower (`Definition 2.4`, `main.tex` line 767). -/
noncomputable def stepZeroLinearEquiv (hp : p ≠ ⊤) : 𝕜 ≃ₗ[𝕜] stepSpace (𝕜 := 𝕜) I n p hp 0 :=
  I.stepZeroEquiv 𝕜 n p hp

omit [CompleteSpace 𝕜] in
/-- Monotonicity of the step-function filtration:
$E_0 \subseteq E_1 \subseteq \cdots \subseteq E_u \subseteq E_{u+1} \subseteq \cdots$
(`Definition 2.4` / `def:sfct.spaces`, `main.tex` lines 765–768). -/
theorem stepSpace_mono (hp : p ≠ ⊤) {u v : ℕ} (huv : u ≤ v) :
    stepSpace (𝕜 := 𝕜) I n p hp u ≤ stepSpace (𝕜 := 𝕜) I n p hp v :=
  I.stepSubmodule_mono n 𝕜 p hp huv

omit [CompleteSpace 𝕜] in
/-- Elementary simple function subspace $\mathbf{S}_\tau(\mathbb{I}_\Lambda) = \bigcup_{u} E_u$
(`Definition 2.4` / `def:sfct.spaces`). -/
noncomputable abbrev elementarySimpleSpace (hp : p ≠ ⊤) : Submodule 𝕜 (Lp 𝕜 p (I.cubeMeasure n)) :=
  I.elemSimpleSubmodule n 𝕜 p hp

omit [CompleteSpace 𝕜] in
/-- Characterization of $\mathbf{S}_\tau(\mathbb{I}_\Lambda)$ as the union of all finite-level step
spaces $E_u$ (`Definition 2.4`). -/
theorem mem_elementarySimpleSpace_iff (hp : p ≠ ⊤) (f : Lp 𝕜 p (I.cubeMeasure n)) :
    f ∈ elementarySimpleSpace (𝕜 := 𝕜) I n p hp ↔
      ∃ u : ℕ, f ∈ stepSpace (𝕜 := 𝕜) I n p hp u :=
  I.mem_elemSimpleSubmodule n 𝕜 p hp

omit [CompleteSpace 𝕜] in
/-- Density of $\mathbf{S}_\tau(\mathbb{I}_\Lambda)$ in the completed space
$\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$ (`Definition 2.4` / `limEu=S`, `main.tex`
lines 770–773). -/
theorem denseRange_elementarySimpleSpace (hp : p ≠ ⊤) :
    DenseRange (elementarySimpleSpace (𝕜 := 𝕜) I n p hp).subtype :=
  I.denseRange_elemSimpleSubmodule n 𝕜 p hp

/-- Explicit evaluation of $\widehat{T}_{(N, v, \delta)}$ on any step function $f \in E_u$
(`Definition 2.4` & `Theorem 2.3`). -/
theorem canonicalIntegralHom_apply_step (hp : p ≠ ⊤)
    (N : IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight)
    (u : ℕ) (f : Lp 𝕜 p (I.cubeMeasure n)) (hf : f ∈ stepSpace (𝕜 := 𝕜) I n p hp u) :
    IntegralNormedHom.toContinuousLinearMap (canonicalIntegralHom I τ n p hp N)
        (AugmentedModule.ofUnderlying (τ := τ) f) =
      I.stepLinearMap τ n p hp N.toIntegralNormedModule u ⟨f, hf⟩ :=
  (initialIntegralHom_apply_elemSimple I τ n p hp N
    ⟨f, I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp u hf⟩).trans
    (I.elemSimpleLinearMap_apply_of_mem τ n p hp N.toIntegralNormedModule ⟨f, hf⟩)

end InitialityTheorem

section BochnerAndLebesgueComparison

variable (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [NormedAlgebra ℝ 𝕜] [Ring Λ] [Algebra 𝕜 Λ] (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ)

/-- The canonical scalar integral Banach `(Λ, τ)`-module $(\mathbb{k}, \mu(\mathbb{I}_\Lambda), m)$
in $\mathscr{A}^1_\Lambda$ (`Definition 2.4` / `Theorem 2.5`, `main.tex` lines 806–810). -/
noncomputable abbrev scalarIntegralModule :
    IntegralBanachModule 𝕜 Λ τ n 1 I.cubeWeight :=
  scalarIntegralBanachModule I τ n

/-- Step-level scalar integral $T_u : E_u \to \mathbb{k}_\tau$ (`Equation (2.2)` / `def:Tu`,
`main.tex` lines 777–784). -/
noncomputable def stepScalarIntegral (u : ℕ) :
    stepSpace (𝕜 := 𝕜) I n 1 ENNReal.one_ne_top u →ₗ[𝕜]
      scalarIntegralModule I τ n :=
  I.stepLinearMap τ n 1 ENNReal.one_ne_top (scalarIntegralModule I τ n).toIntegralNormedModule u

/-- Commutativity of the step-integral juxtaposition square $T_{u+1}(\gamma_\xi(x)) =
m(T_u \circ x)$ (`Subsection 2.2.2`, `main.tex` lines 793–801). -/
theorem stepScalarIntegral_juxtapose (u : ℕ)
    (x : (Fin n → Bool) → stepSpace (𝕜 := 𝕜) I n 1 ENNReal.one_ne_top u) :
    stepScalarIntegral I τ n (u + 1) (I.stepSuccEquiv 𝕜 n 1 ENNReal.one_ne_top u x) =
      (scalarIntegralModule I τ n).merge (fun δ ↦ stepScalarIntegral I τ n u (x δ)) :=
  I.stepLinearMap_succ_juxtapose τ n 1 ENNReal.one_ne_top
    (scalarIntegralModule I τ n).toIntegralNormedModule u x

/-- The canonical scalar integral functional $(\mathscr{A}^1)\int_{\mathbb{I}_\Lambda} \cdot \, d\mu
= \widehat{T}_{(\mathbb{k}, \mu(\mathbb{I}_\Lambda), m)}$ on
$\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$ (`Theorem 2.5`). -/
noncomputable def categoricalIntegral :
    lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top ⟶ scalarIntegralModule I τ n :=
  canonicalIntegralHom I τ n 1 ENNReal.one_ne_top (scalarIntegralModule I τ n)

/-- Scalar value in $\mathbb{k}$ of the categorical integral of $f \in L^1(\mathbb{I}_\Lambda)$. -/
noncomputable def categoricalIntegralValue (f : Lp 𝕜 1 (I.cubeMeasure n)) : 𝕜 :=
  AugmentedModule.toUnderlying (τ := τ) (M := 𝕜)
    ((categoricalIntegral I τ n).toContinuousLinearMap (AugmentedModule.ofUnderlying (τ := τ) f))

/-- On $\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)} = L^1$, the unique categorical integral
morphism $\widehat{T}_{(\mathbb{k}, \mu(\mathbb{I}_\Lambda), m)}$ coincides with the Bochner
integral morphism (`Theorem 2.5` / `thm:LLHZpre-2`, `main.tex` lines 819–829). -/
theorem theorem_2_5_eq_bochner :
    categoricalIntegral I τ n = bochnerIntegralHom I τ n :=
  initialIntegralHom_eq_bochnerIntegral I τ n

/-- Explicit formula equating the categorical integral value of any $f \in L^1(\mathbb{I}_\Lambda)$
with its Bochner integral (`Theorem 2.5` / `thm:LLHZpre-2`). -/
theorem categoricalIntegralValue_eq_integral (f : Lp 𝕜 1 (I.cubeMeasure n)) :
    categoricalIntegralValue I τ n f = ∫ y : I.Cube n, f y ∂(I.cubeMeasure n) :=
  initialIntegralHom_scalar_apply I τ n f

/-- Additivity of the categorical integral morphism (`Theorem 2.5 (1)`, `main.tex` line 826). -/
theorem categoricalIntegral_add (f g : lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top) :
    (categoricalIntegral I τ n).toContinuousLinearMap (f + g) =
      (categoricalIntegral I τ n).toContinuousLinearMap f +
        (categoricalIntegral I τ n).toContinuousLinearMap g :=
  map_add (categoricalIntegral I τ n).toContinuousLinearMap f g

/-- $\mathbb{k}$-linearity of the categorical integral morphism (`Theorem 2.5 (1)` & `(2)`). -/
theorem categoricalIntegral_smul_field (k : 𝕜)
    (f : lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top) :
    (categoricalIntegral I τ n).toContinuousLinearMap (k • f) =
      k • (categoricalIntegral I τ n).toContinuousLinearMap f :=
  map_smul (categoricalIntegral I τ n).toContinuousLinearMap k f

/-- Left $\Lambda$-module homomorphism property $\widehat{T}(a \cdot f) = a \cdot \widehat{T}(f)$
for all $a \in \Lambda$ (`Theorem 2.5 (1)`, bullet 2, `main.tex` line 826). -/
theorem categoricalIntegral_smul_algebra (a : Λ)
    (f : lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top) :
    (categoricalIntegral I τ n).toContinuousLinearMap (a • f) =
      a • (categoricalIntegral I τ n).toContinuousLinearMap f :=
  initialIntegralHom_scalar_smul I τ n a f

/-- Norm triangle inequality $\|\widehat{T}_{(\mathbb{k}, \mu(\mathbb{I}_\Lambda), m)}(f)\| \le
\int \|f\| \, d\mu$ (`Theorem 2.5 (1)`). -/
theorem categoricalIntegral_norm_le (f : Lp 𝕜 1 (I.cubeMeasure n)) :
    ‖(categoricalIntegral I τ n).toContinuousLinearMap (AugmentedModule.ofUnderlying (τ := τ) f)‖ ≤
      ∫ y : I.Cube n, ‖f y‖ ∂(I.cubeMeasure n) :=
  norm_initialIntegralHom_scalar_le I τ n f

/-- Sharp order comparison for real-valued integrable functions:
$|\widehat{T}(f)| \le \widehat{T}(|f|)$ (`Repaired Theorem 2.5 (1)` / `thm:LLHZpre-2`, `main.tex`
line 827; see `Errata.lean` for the counterexample refuting the reversed inequality printed in the
preprint). -/
theorem categoricalIntegral_abs_le (I₀ : SubdivisionMeasureSpace) {Λ₀ : Type*} [Ring Λ₀]
    [Algebra ℝ Λ₀] (τ₀ : Λ₀ →ₐ[ℝ] ℝ) (n₀ : ℕ) (f : Lp ℝ 1 (I₀.cubeMeasure n₀)) :
    |categoricalIntegralValue I₀ τ₀ n₀ f| ≤ ∫ y : I₀.Cube n₀, |f y| ∂(I₀.cubeMeasure n₀) :=
  abs_realIntegralHom_le I₀ n₀ τ₀ f

/-- Normalization on the unit indicator: $\widehat{T}(\mathbf{1}_{\mathbb{I}_\Lambda}) =
\mu(\mathbb{I}_\Lambda)$ (`Theorem 2.5 (1)`, bullet 1, `main.tex` line 825). -/
theorem categoricalIntegral_unit :
    (categoricalIntegral I τ n).toContinuousLinearMap
        (lpIntegralBanachModule I τ n 1 ENNReal.one_ne_top).point =
      AugmentedModule.ofUnderlying (τ := τ) (algebraMap ℝ 𝕜 ((I.cubeMeasure n).real univ)) :=
  initialIntegralHom_scalar_point I τ n

/-- Under any 1-dimensional Lebesgue subdivision space on $[c, d]$ (`c < ξ < d`), the categorical
integral value of $f \in L^1([c, d])$ coincides with the Lebesgue interval integral
$\int_c^d F(x) \, dx$ (`Theorem 2.5 (2)`). -/
theorem categoricalIntegralValue_lebesgue_eq_intervalIntegral
    {c ξ d : ℝ} (hcξ : c < ξ) (hξd : ξ < d)
    (f : Lp 𝕜 1 ((SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd).cubeMeasure 1))
    (F : ℝ → 𝕜)
    (hF : ∀ᵐ y : (SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd).Cube 1
      ∂((SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd).cubeMeasure 1),
      f y = F (y 0 : ℝ)) :
    categoricalIntegralValue (SubdivisionMeasureSpace.lebesgue c ξ d hcξ hξd) τ 1 f =
      ∫ x in c..d, F x :=
  initialIntegralHom_lebesgue_eq_intervalIntegral τ hcξ hξd f F hF

/-- Canonical L-condition Lebesgue subdivision space on $[x_1, x_2]$ (`x₁ < x₂`) with midpoint
$\xi = \frac{x_1 + x_2}{2}$, $\kappa_{x_1}(x) = \frac{x + x_1}{2}$, and
$\kappa_{x_2}(x) = \frac{x + x_2}{2}$ (`Theorem 2.5 (2)`, Conditions `(L3)`–`(L6)`,
`main.tex` lines 835–839). -/
noncomputable abbrev lConditionSubdivisionSpace (x₁ x₂ : ℝ) (hx : x₁ < x₂) :
    SubdivisionMeasureSpace :=
  SubdivisionMeasureSpace.lebesgue x₁ ((x₁ + x₂) / 2) x₂ (by linarith) (by linarith)

/-- Verification of Conditions `(L1)`–`(L6)` in `Theorem 2.5 (2)` (`main.tex` lines 831–844) over
both $\mathbb{k} = \mathbb{R}$ and $\mathbb{k} = \mathbb{C}$ (and any complete normed
$\mathbb{R}$-algebra field $\mathbb{k}$): midpoint bijections match $\frac{x + x_1}{2}$ and
$\frac{x + x_2}{2}$, and $\widehat{T}_{(\mathbb{k}, x_2 - x_1, m)}(f) = \int_{x_1}^{x_2} F(x)\,dx$
(including both `𝕜 = ℝ` and `𝕜 = ℂ`). -/
theorem theorem_2_5_part2_L_conditions {x₁ x₂ : ℝ} (hx : x₁ < x₂) :
    (∀ x : Icc x₁ x₂,
      ((lConditionSubdivisionSpace x₁ x₂ hx).κLeft x : ℝ) = (x.1 + x₁) / 2 ∧
      ((lConditionSubdivisionSpace x₁ x₂ hx).κRight x : ℝ) = (x.1 + x₂) / 2) ∧
    (∀ (f : Lp ℝ 1 ((lConditionSubdivisionSpace x₁ x₂ hx).cubeMeasure 1)) (F : ℝ → ℝ),
      (∀ᵐ y ∂((lConditionSubdivisionSpace x₁ x₂ hx).cubeMeasure 1), f y = F (y 0 : ℝ)) →
      categoricalIntegralValue (lConditionSubdivisionSpace x₁ x₂ hx) (AlgHom.id ℝ ℝ) 1 f =
        ∫ t in x₁..x₂, F t) ∧
    (∀ (f : Lp ℂ 1 ((lConditionSubdivisionSpace x₁ x₂ hx).cubeMeasure 1)) (F : ℝ → ℂ),
      (∀ᵐ y ∂((lConditionSubdivisionSpace x₁ x₂ hx).cubeMeasure 1), f y = F (y 0 : ℝ)) →
      categoricalIntegralValue (lConditionSubdivisionSpace x₁ x₂ hx) (AlgHom.id ℂ ℂ) 1 f =
        ∫ t in x₁..x₂, F t) := by
  refine ⟨fun x ↦ ⟨?_, ?_⟩,
    fun f F hF ↦ categoricalIntegralValue_lebesgue_eq_intervalIntegral
      (AlgHom.id ℝ ℝ) (by linarith) (by linarith) f F hF,
    fun f F hF ↦ categoricalIntegralValue_lebesgue_eq_intervalIntegral
      (AlgHom.id ℂ ℂ) (by linarith) (by linarith) f F hF⟩
  · change x₁ + (((x₁ + x₂) / 2 - x₁) / (x₂ - x₁)) * (x.1 - x₁) = (x.1 + x₁) / 2
    have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.ne'
    field_simp
    ring
  · change (x₁ + x₂) / 2 + ((x₂ - (x₁ + x₂) / 2) / (x₂ - x₁)) * (x.1 - x₁) = (x.1 + x₂) / 2
    have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.ne'
    field_simp
    ring

/-- Integral-error preorder $g \preceq_f h \iff \|\widehat{T}(g - f)\| \le \|\widehat{T}(h - f)\|$
on $\widehat{\mathbf{S}_\tau(\mathbb{I}_\Lambda)}$ (`Subsection 2.2.3`, `main.tex`
lines 852–855). -/
def preceqWrt (f g h : Lp 𝕜 1 (I.cubeMeasure n)) : Prop :=
  ‖categoricalIntegralValue I τ n (g - f)‖ ≤ ‖categoricalIntegralValue I τ n (h - f)‖

/-- Sequential step-function approximation of the categorical integral (`Equation (2.5)` /
`analy.lim`, `main.tex` lines 856–868): for every $f \in L^1(\mathbb{I}_\Lambda)$, there exist step
levels $u_i \in \mathbb{N}$ and step functions $f_i \in E_{u_i}$ converging to $f$ in $L^1$ with
monotonically decreasing integral error $f_{i+1} \preceq_f f_i$ such that
$\lim_{i \to \infty} T_{u_i}(f_i) = (\mathscr{A}^1)\int_{\mathbb{I}_\Lambda} f \, d\mu$. -/
theorem theorem_2_5_step_approx_lim (f : Lp 𝕜 1 (I.cubeMeasure n)) :
    ∃ (u : ℕ → ℕ) (fSeq : ∀ i : ℕ, stepSpace (𝕜 := 𝕜) I n 1 ENNReal.one_ne_top (u i)),
      Tendsto (fun i : ℕ ↦ (fSeq i : Lp 𝕜 1 (I.cubeMeasure n))) atTop (𝓝 f) ∧
      (∀ i : ℕ, preceqWrt I τ n f (fSeq (i + 1)) (fSeq i)) ∧
      Tendsto (fun i : ℕ ↦
        AugmentedModule.toUnderlying (τ := τ) (M := 𝕜)
          (stepScalarIntegral I τ n (u i) (fSeq i)))
        atTop (𝓝 (categoricalIntegralValue I τ n f)) := by
  have hdense := denseRange_elementarySimpleSpace (𝕜 := 𝕜) I n 1 ENNReal.one_ne_top
  rw [denseRange_iff_closure_range, Submodule.coe_subtype, Subtype.range_coe_subtype,
    ← dense_iff_closure_eq, Metric.dense_iff] at hdense
  have hex : ∀ i : ℕ, ∃ (u : ℕ) (g : stepSpace (𝕜 := 𝕜) I n 1 ENNReal.one_ne_top u),
      ‖(g : Lp 𝕜 1 (I.cubeMeasure n)) - f‖ < (1 / (2 * ((i : ℝ) + 1))) := by
    intro i
    obtain ⟨g, hg_ball, hg_mem⟩ := hdense f (1 / (2 * ((i : ℝ) + 1))) (by positivity)
    obtain ⟨u, hu⟩ := (mem_elementarySimpleSpace_iff I n 1 ENNReal.one_ne_top g).mp hg_mem
    rw [Metric.mem_ball, dist_eq_norm] at hg_ball
    exact ⟨u, ⟨g, hu⟩, hg_ball⟩
  choose u g hg using hex
  let vol : ℝ := (I.cubeMeasure n).real univ
  have hvol_pos : 0 < vol := I.cubeMeasure_real_univ_pos n
  let unitLp : Lp 𝕜 1 (I.cubeMeasure n) := Lp.const 1 (I.cubeMeasure n) (1 : 𝕜)
  have hunit_mem : ∀ k : ℕ, unitLp ∈ stepSpace (𝕜 := 𝕜) I n 1 ENNReal.one_ne_top k := fun k ↦
    stepSpace_mono (𝕜 := 𝕜) I n 1 ENNReal.one_ne_top (Nat.zero_le k)
      (by
        change unitLp ∈ I.stepSubmodule n 𝕜 1 ENNReal.one_ne_top 0
        rw [SubdivisionMeasureSpace.stepSubmodule_zero]
        exact Submodule.subset_span rfl)
  have hunit_int : categoricalIntegralValue I τ n unitLp = algebraMap ℝ 𝕜 vol := by
    have hpt := congrArg (AugmentedModule.toUnderlying (τ := τ) (M := 𝕜))
      (categoricalIntegral_unit I τ n)
    rw [AugmentedModule.toUnderlying_ofUnderlying] at hpt
    exact hpt
  have hunit_norm : ‖unitLp‖ = vol := by
    have hconst : (Function.const (I.Cube n) (1 : 𝕜)) = fun _ : I.Cube n ↦ (1 : 𝕜) := rfl
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_const 1 (I.cubeMeasure n) (1 : 𝕜)), hconst,
      eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
    simp [vol, Measure.real]
  have hboch : ∀ a : Lp 𝕜 1 (I.cubeMeasure n),
      categoricalIntegralValue I τ n a = bochnerIntegralCLM (𝕜 := 𝕜) I n a :=
    categoricalIntegralValue_eq_integral I τ n
  have hlin_sub : ∀ a b : Lp 𝕜 1 (I.cubeMeasure n),
      categoricalIntegralValue I τ n (a - b) =
        categoricalIntegralValue I τ n a - categoricalIntegralValue I τ n b := by
    intro a b
    rw [hboch, hboch, hboch, map_sub]
  have hlin_smul : ∀ (k : 𝕜) (a : Lp 𝕜 1 (I.cubeMeasure n)),
      categoricalIntegralValue I τ n (k • a) = k * categoricalIntegralValue I τ n a := by
    intro k a
    rw [hboch, hboch, map_smul, smul_eq_mul]
  let corr : ℕ → 𝕜 := fun i ↦
    (algebraMap ℝ 𝕜 vol⁻¹) * categoricalIntegralValue I τ n ((g i : Lp 𝕜 1 (I.cubeMeasure n)) - f)
  let fSeq : ∀ i : ℕ, stepSpace (𝕜 := 𝕜) I n 1 ENNReal.one_ne_top (u i) := fun i ↦
    ⟨(g i : Lp 𝕜 1 (I.cubeMeasure n)) - corr i • unitLp,
      Submodule.sub_mem _ (g i).2 (Submodule.smul_mem _ (corr i) (hunit_mem (u i)))⟩
  have hint_zero : ∀ i : ℕ,
      categoricalIntegralValue I τ n ((fSeq i : Lp 𝕜 1 (I.cubeMeasure n)) - f) = 0 := by
    intro i
    have hsub : (fSeq i : Lp 𝕜 1 (I.cubeMeasure n)) - f =
        ((g i : Lp 𝕜 1 (I.cubeMeasure n)) - f) - corr i • unitLp := by
      dsimp [fSeq]
      abel
    rw [hsub, hlin_sub, hlin_smul, hunit_int]
    dsimp [corr]
    rw [mul_comm _ (algebraMap ℝ 𝕜 vol), ← mul_assoc, ← map_mul,
       mul_inv_cancel₀ hvol_pos.ne', map_one, one_mul, sub_self]
  have hnorm_bound : ∀ i : ℕ,
      ‖(fSeq i : Lp 𝕜 1 (I.cubeMeasure n)) - f‖ < 1 / ((i : ℝ) + 1) := by
    intro i
    have hsub : (fSeq i : Lp 𝕜 1 (I.cubeMeasure n)) - f =
        ((g i : Lp 𝕜 1 (I.cubeMeasure n)) - f) - corr i • unitLp := by
      dsimp [fSeq]
      abel
    have hcorr_norm : ‖corr i • unitLp‖ ≤ ‖(g i : Lp 𝕜 1 (I.cubeMeasure n)) - f‖ := by
      rw [norm_smul, hunit_norm]
      dsimp [corr]
      rw [norm_mul, norm_algebraMap', Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
      have hle_int : ‖categoricalIntegralValue I τ n ((g i : Lp 𝕜 1 (I.cubeMeasure n)) - f)‖ ≤
          ‖(g i : Lp 𝕜 1 (I.cubeMeasure n)) - f‖ := by
        rw [categoricalIntegralValue_eq_integral]
        exact (norm_integral_le_integral_norm _).trans_eq <| by
          have hae := (Lp.aestronglyMeasurable ((g i : Lp 𝕜 1 (I.cubeMeasure n)) - f))
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ norm_nonneg _) hae.norm]
          simp_rw [ofReal_norm]
          rw [← eLpNorm_one_eq_lintegral_eNorm hae, Lp.norm_def]
      calc
        vol⁻¹ * ‖categoricalIntegralValue I τ n ((g i : Lp 𝕜 1 (I.cubeMeasure n)) - f)‖ * vol
            = ‖categoricalIntegralValue I τ n ((g i : Lp 𝕜 1 (I.cubeMeasure n)) - f)‖ := by
              field_simp [hvol_pos.ne']
        _ ≤ ‖(g i : Lp 𝕜 1 (I.cubeMeasure n)) - f‖ := hle_int
    calc
      ‖(fSeq i : Lp 𝕜 1 (I.cubeMeasure n)) - f‖
          ≤ ‖(g i : Lp 𝕜 1 (I.cubeMeasure n)) - f‖ + ‖corr i • unitLp‖ := by
            rw [hsub]
            exact norm_sub_le _ _
      _ ≤ 2 * ‖(g i : Lp 𝕜 1 (I.cubeMeasure n)) - f‖ := by linarith
      _ < 2 * (1 / (2 * ((i : ℝ) + 1))) :=
            mul_lt_mul_of_pos_left (hg i) (by norm_num)
      _ = 1 / ((i : ℝ) + 1) := by field_simp
  have htend_f : Tendsto (fun i : ℕ ↦ (fSeq i : Lp 𝕜 1 (I.cubeMeasure n))) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun i hi ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hnorm_bound i).trans (lt_of_le_of_lt ?_ hM)
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hi_cast : (M : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
    linarith
  refine ⟨u, fSeq, htend_f, fun i ↦ ?_, ?_⟩
  · simp [preceqWrt, hint_zero]
  · have hstep_eq : ∀ i : ℕ,
        AugmentedModule.toUnderlying (τ := τ) (M := 𝕜)
          (stepScalarIntegral I τ n (u i) (fSeq i)) =
        categoricalIntegralValue I τ n (fSeq i) := by
      intro i
      have happ := congrArg (AugmentedModule.toUnderlying (τ := τ) (M := 𝕜))
        (canonicalIntegralHom_apply_step I τ n 1 ENNReal.one_ne_top
          (scalarIntegralModule I τ n) (u i) (fSeq i).1 (fSeq i).2)
      exact happ.symm
    simp_rw [hstep_eq]
    have hval_eq : ∀ i : ℕ, categoricalIntegralValue I τ n (fSeq i) =
        categoricalIntegralValue I τ n f := by
      intro i
      have h0 := hint_zero i
      rw [hlin_sub, sub_eq_zero] at h0
      exact h0
    simp_rw [hval_eq]
    exact tendsto_const_nhds

end BochnerAndLebesgueComparison

section AlgebraCubes

/-- Integration region $\mathbb{I}_\Lambda = \sum_{i=1}^n [c, d]_{\mathbb{k}} b_i \subseteq \Lambda$
associated with a basis $b = \{b_1, \dots, b_n\}$ of an $n$-dimensional algebra $\Lambda$. -/
abbrev algebraIntegrationCube (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*} [Ring 𝕜] [AddCommGroup Λ]
    [Module 𝕜 Λ] [Algebra ℝ 𝕜] {n : ℕ} (b : Module.Basis (Fin n) 𝕜 Λ) : Set Λ :=
  I.algebraCube b

/-- Equivalence between the abstract cube `[c, d]^n` and the algebra subset
$\mathbb{I}_\Lambda \subseteq \Lambda$. -/
noncomputable abbrev algebraIntegrationCubeEquiv (I : SubdivisionMeasureSpace) {𝕜 Λ : Type*}
    [Ring 𝕜] [AddCommGroup Λ] [Module 𝕜 Λ] [Algebra ℝ 𝕜] [FaithfulSMul ℝ 𝕜]
    {n : ℕ} (b : Module.Basis (Fin n) 𝕜 Λ) :
    I.Cube n ≃ algebraIntegrationCube I b :=
  I.cubeEquivAlgebraCube b

end AlgebraCubes

end Papers.arxiv_2406_00161
