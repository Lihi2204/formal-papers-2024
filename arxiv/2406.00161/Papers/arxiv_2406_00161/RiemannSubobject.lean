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

public import Papers.arxiv_2406_00161.RiemannIntegrability

/-!
# Categorical Riemann Subobject `R([0, 1])` in $\mathscr{N}^1_{\mathbb{R}}$

This module formalizes the categorical Riemann subobject construction of Section 4.4
(`app:Lint and Rint`, `main.tex` lines 1421–1446) of Gao, Liu, Liu, and Wang
(`arXiv:2406.00161v1`):

* `Papers.«arxiv-2406.00161».unitLebesgueSubdivision`: canonical L-condition Lebesgue subdivision
  space on `[0, 1]` split at `1 / 2`.
* `Papers.«arxiv-2406.00161».riemannSubmodule`: the genuine real linear subspace
  $R([0, 1]) \subseteq \widehat{\mathbf{S}_{\mathrm{id}_{\mathbb{R}}}([0, 1])} = L^1([0, 1];
  \mathbb{R})$ consisting of $L^1$ equivalence classes represented a.e. by Riemann-integrable
  functions `F : ℝ → ℝ` (`RiemannIntegrableOn01 F`).
* `Papers.«arxiv-2406.00161».unitIndicator_mem_riemannSubmodule`,
  `Papers.«arxiv-2406.00161».riemannSubmodule_juxtapose`,
  `Papers.«arxiv-2406.00161».stepSpace_le_riemannSubmodule`,
  `Papers.«arxiv-2406.00161».elementarySimpleSpace_le_riemannSubmodule`: closure under constant
  unit indicator, dyadic juxtaposition $\gamma_{1/2}$, and inclusion of all dyadic step spaces
  $E_u$ and $\mathbf{S}_{\mathrm{id}_{\mathbb{R}}}([0, 1])$.
* `Papers.«arxiv-2406.00161».riemannIntegralNormedObj`,
  `Papers.«arxiv-2406.00161».inclRiemannHom`,
  `Papers.«arxiv-2406.00161».inclRiemannHom_injective`: the genuine categorical object
  $(R([0, 1]), \mathbf{1}_{[0, 1]}, \gamma_{1/2}|_{R([0, 1])^{\oplus_1 2}})$ in $\mathscr{N}^1$ and
  its injective subobject inclusion into $(\widehat{\mathbf{S}_{\mathrm{id}_{\mathbb{R}}}([0, 1])},
  \mathbf{1}_{[0, 1]}, \widehat{\gamma}_{1/2})$.
* `Papers.«arxiv-2406.00161».riemannRestrictedIntegralHom`,
  `Papers.«arxiv-2406.00161».riemannRestrictedIntegralHom_eq_riemannIntegral`: the restricted
  morphism $\widehat{T}_{(\mathbb{R}, 1, m)}|_{R([0, 1])}$ in $\mathscr{N}^1_{\mathbb{R}}$ sending
  each element of $R([0, 1])$ to its Riemann integral.

All paper-specific definitions and theorems are placed in `namespace Papers.«arxiv-2406.00161»`.
-/

public section

namespace Papers.arxiv_2406_00161

open scoped CategoryTheory NNReal ENNReal MeasureTheory BigOperators
open CategoryTheory MeasureTheory MeasureTheory.Measure MeasureTheory.SubdivisionMeasureSpace
  Set Function NormedSpace

section RiemannCategoricalSubobject

/-- Canonical 1-dimensional Lebesgue `SubdivisionMeasureSpace` on `[0, 1]` split at `1 / 2`
(`Section 4.4`, `main.tex` lines 1416–1425). -/
noncomputable abbrev unitLebesgueSubdivision : SubdivisionMeasureSpace :=
  SubdivisionMeasureSpace.lebesgue 0 (1 / 2) 1 (by norm_num) (by norm_num)

/-- **Section 4.4 (`R([0, 1])`, `main.tex` lines 1421–1423)**: The genuine real linear subspace
$R([0, 1]) \subseteq \widehat{\mathbf{S}_{\mathrm{id}_{\mathbb{R}}}([0, 1])} =
L^1([0, 1]; \mathbb{R})$ consisting of $L^1$ classes represented almost everywhere on `[0, 1]` by
Riemann-integrable functions `F : ℝ → ℝ` (`RiemannIntegrableOn01 F`). -/
noncomputable def riemannSubmodule :
    Submodule ℝ (Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) where
  carrier := {f : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1) |
    ∃ F : ℝ → ℝ, RiemannIntegrableOn01 F ∧
      ∀ᵐ y ∂(unitLebesgueSubdivision.cubeMeasure 1), f y = F (y 0 : ℝ)}
  zero_mem' := by
    refine ⟨0, riemannIntegrableOn01_zero, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)] with y hy
    simpa only [Pi.zero_apply] using hy
  add_mem' := by
    rintro f g ⟨Ff, hFf, hae_f⟩ ⟨Fg, hFg, hae_g⟩
    refine ⟨Ff + Fg, riemannIntegrableOn01_add hFf hFg, ?_⟩
    filter_upwards [Lp.coeFn_add f g, hae_f, hae_g] with y hyadd hyf hyg
    simp only [Pi.add_apply] at hyadd ⊢
    rw [hyadd, hyf, hyg]
  smul_mem' := by
    rintro c f ⟨Ff, hFf, hae_f⟩
    refine ⟨c • Ff, riemannIntegrableOn01_smul c hFf, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hae_f] with y hysmul hyf
    simp only [Pi.smul_apply, smul_eq_mul] at hysmul ⊢
    rw [hysmul, hyf]

theorem mem_riemannSubmodule_iff (f : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) :
    f ∈ riemannSubmodule ↔
      ∃ F : ℝ → ℝ, RiemannIntegrableOn01 F ∧
        ∀ᵐ y ∂(unitLebesgueSubdivision.cubeMeasure 1), f y = F (y 0 : ℝ) :=
  Iff.rfl

/-- Every Riemann-integrable function `F : ℝ → ℝ` on `[0, 1]` defines an element of
`Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)` belonging to `riemannSubmodule`. -/
theorem exists_lp_mem_riemannSubmodule_of_riemannIntegrableOn01 {F : ℝ → ℝ}
    (hF : RiemannIntegrableOn01 F) :
    ∃ f : riemannSubmodule,
      ∀ᵐ y ∂(unitLebesgueSubdivision.cubeMeasure 1),
        (f : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) y = F (y 0 : ℝ) := by
  let I₀ := unitLebesgueSubdivision
  rcases hF with ⟨val, hval⟩
  obtain ⟨hint_Icc, _⟩ := integrableOn_and_integral_eq_of_riemannIntegrableOn01 hval
  have hEmb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hint_sub : Integrable (fun x : Icc (0 : ℝ) 1 ↦ F x.1) I₀.measure := by
    change Integrable (F ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) (volume.comap Subtype.val)
    rw [← hEmb.integrableOn_range_iff_comap, Subtype.range_coe]
    exact hint_Icc
  have hpi : MeasurePreserving
      (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) (I₀.cubeMeasure 1) I₀.measure :=
    measurePreserving_piUnique fun _ : Fin 1 ↦ I₀.measure
  have hint_cube : Integrable (fun y : I₀.Cube 1 ↦ F (y 0 : ℝ)) (I₀.cubeMeasure 1) :=
    hpi.integrable_comp_of_integrable hint_sub
  have hmemLp : MemLp (fun y : I₀.Cube 1 ↦ F (y 0 : ℝ)) 1 (I₀.cubeMeasure 1) :=
    memLp_one_iff_integrable.mpr hint_cube
  let fLp : Lp ℝ 1 (I₀.cubeMeasure 1) := hmemLp.toLp (fun y : I₀.Cube 1 ↦ F (y 0 : ℝ))
  have hae : ∀ᵐ y ∂(I₀.cubeMeasure 1), fLp y = F (y 0 : ℝ) := hmemLp.coeFn_toLp
  exact ⟨⟨fLp, ⟨F, ⟨val, hval⟩, hae⟩⟩, hae⟩

/-- The constant unit function $\mathbf{1}_{[0, 1]}$ belongs to `riemannSubmodule`
(`Section 4.4`, `main.tex` line 1425). -/
theorem unitIndicator_mem_riemannSubmodule :
    Lp.const 1 (unitLebesgueSubdivision.cubeMeasure 1) (1 : ℝ) ∈ riemannSubmodule := by
  refine ⟨fun _ ↦ 1, riemannIntegrableOn01_one, ?_⟩
  filter_upwards [Lp.coeFn_const 1 (unitLebesgueSubdivision.cubeMeasure 1) (1 : ℝ)] with y hy
  exact hy

private theorem unitLebesgue_subcubeInv_false_coord
    {y : unitLebesgueSubdivision.Cube 1}
    (hy : y ∈ unitLebesgueSubdivision.subcubeSet (fun _ ↦ false)) :
    (y 0 : ℝ) ≤ 1 / 2 ∧
      ((unitLebesgueSubdivision.subcubeInv (fun _ ↦ false) y 0) : ℝ) = 2 * (y 0 : ℝ) := by
  let I₀ := unitLebesgueSubdivision
  have hy0 : y 0 ∈ range I₀.leftSelfMap := by simpa [I₀] using Set.mem_univ_pi.mp hy 0
  have hy0_mem : y 0 ∈ Iic I₀.splitPtMem := by rwa [← I₀.range_leftSelfMap]
  have hle : (y 0 : ℝ) ≤ 1 / 2 := hy0_mem
  rcases hy0 with ⟨x, hx⟩
  have hval : (y 0 : ℝ) = (x : ℝ) / 2 := by
    have h1 := congrArg (Subtype.val : Icc (0 : ℝ) 1 → ℝ) hx.symm
    change (y 0 : ℝ) = 0 + ((1 / 2 - 0) / (1 - 0)) * ((x : ℝ) - 0) at h1
    linarith
  have hcoord : ((I₀.subcubeInv (fun _ ↦ false) y 0) : ℝ) = 2 * (y 0 : ℝ) := by
    have hinv : I₀.leftInvSelf (y 0) = x := by rw [← hx, I₀.leftInvSelf_leftSelfMap]
    change ((I₀.leftInvSelf (y 0)) : ℝ) = 2 * (y 0 : ℝ)
    rw [hinv, hval]
    ring
  exact ⟨hle, hcoord⟩

private theorem unitLebesgue_subcubeInv_true_coord
    {y : unitLebesgueSubdivision.Cube 1}
    (hyInt : y ∈ unitLebesgueSubdivision.interiorCube 1)
    (hy : y ∈ unitLebesgueSubdivision.subcubeSet (fun _ ↦ true)) :
    1 / 2 < (y 0 : ℝ) ∧
      ((unitLebesgueSubdivision.subcubeInv (fun _ ↦ true) y 0) : ℝ) = 2 * (y 0 : ℝ) - 1 := by
  let I₀ := unitLebesgueSubdivision
  have hy0 : y 0 ∈ range I₀.rightSelfMap := by simpa [I₀] using Set.mem_univ_pi.mp hy 0
  have hy0_mem : y 0 ∈ Ici I₀.splitPtMem := by rwa [← I₀.range_rightSelfMap]
  have hge : 1 / 2 ≤ (y 0 : ℝ) := hy0_mem
  have hne : (y 0 : ℝ) ≠ 1 / 2 := fun heq ↦ hyInt 0 (Subtype.ext heq)
  have hgt : 1 / 2 < (y 0 : ℝ) := lt_of_le_of_ne hge hne.symm
  rcases hy0 with ⟨x, hx⟩
  have hval : (y 0 : ℝ) = 1 / 2 + (x : ℝ) / 2 := by
    have h1 := congrArg (Subtype.val : Icc (0 : ℝ) 1 → ℝ) hx.symm
    change (y 0 : ℝ) = 1 / 2 + ((1 - 1 / 2) / (1 - 0)) * ((x : ℝ) - 0) at h1
    linarith
  have hcoord : ((I₀.subcubeInv (fun _ ↦ true) y 0) : ℝ) = 2 * (y 0 : ℝ) - 1 := by
    have hinv : I₀.rightInvSelf (y 0) = x := by rw [← hx, I₀.rightInvSelf_rightSelfMap]
    change ((I₀.rightInvSelf (y 0)) : ℝ) = 2 * (y 0 : ℝ) - 1
    rw [hinv, hval]
    ring
  exact ⟨hgt, hcoord⟩

/-- **Section 4.4 (`\gamma_{1/2}|_{R([0, 1])^{\oplus_1 2}}`, `main.tex` lines 1423–1425)**:
The genuine Riemann-integrable subspace `riemannSubmodule` is closed under the juxtaposition merge
operator $\gamma_{1/2}$. -/
theorem riemannSubmodule_juxtapose
    (x : (Fin 1 → Bool) → riemannSubmodule) :
    unitLebesgueSubdivision.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
      (fun δ ↦ (x δ : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1))) ∈ riemannSubmodule := by
  let I₀ := unitLebesgueSubdivision
  obtain ⟨F₀, hF₀, hae₀⟩ := (x (fun _ ↦ false)).2
  obtain ⟨F₁, hF₁, hae₁⟩ := (x (fun _ ↦ true)).2
  have hae_coord : ∀ δ : Fin 1 → Bool,
      ((x δ : Lp ℝ 1 (I₀.cubeMeasure 1)) : I₀.Cube 1 → ℝ) =ᵐ[I₀.cubeMeasure 1]
        fun z : I₀.Cube 1 ↦ if δ 0 then F₁ (z 0 : ℝ) else F₀ (z 0 : ℝ) := by
    intro δ
    rcases Bool.dichotomy (δ 0) with h | h
    · have hδ : δ = fun _ ↦ false := by ext i; fin_cases i; exact h
      rw [hδ]
      filter_upwards [hae₀] with z hz
      change ((x (fun _ ↦ false) : Lp ℝ 1 (I₀.cubeMeasure 1)) : I₀.Cube 1 → ℝ) z =
        if (false : Bool) = true then F₁ (z 0 : ℝ) else F₀ (z 0 : ℝ)
      rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (Bool.false_ne_true hc)]
      exact hz
    · have hδ : δ = fun _ ↦ true := by ext i; fin_cases i; exact h
      rw [hδ]
      filter_upwards [hae₁] with z hz
      change ((x (fun _ ↦ true) : Lp ℝ 1 (I₀.cubeMeasure 1)) : I₀.Cube 1 → ℝ) z =
        if (true : Bool) = true then F₁ (z 0 : ℝ) else F₀ (z 0 : ℝ)
      rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc rfl)]
      exact hz
  refine ⟨juxtapose01 F₀ F₁, riemannIntegrableOn01_juxtapose hF₀ hF₁, ?_⟩
  filter_upwards [I₀.coeFn_juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
      (fun δ ↦ (x δ : Lp ℝ 1 (I₀.cubeMeasure 1))),
    I₀.juxtaposeFun_ae_eq hae_coord,
    I₀.ae_mem_interiorCube 1] with y hy1 hy2 hyInt
  change ((I₀.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
      (fun δ ↦ (x δ : Lp ℝ 1 (I₀.cubeMeasure 1)))) : I₀.Cube 1 → ℝ) y =
    juxtapose01 F₀ F₁ (y 0 : ℝ)
  rw [hy1, hy2]
  obtain ⟨δ₀, hyδ₀, _⟩ := I₀.existsUnique_subcubeSet_of_mem_interiorCube hyInt
  rw [I₀.juxtaposeFun_eq_of_mem_interiorCube _ hyInt hyδ₀]
  rcases Bool.dichotomy (δ₀ 0) with h | h
  · have hδ₀ : δ₀ = fun _ ↦ false := by ext i; fin_cases i; exact h
    rw [hδ₀] at hyδ₀ ⊢
    obtain ⟨hle, hcoord⟩ := unitLebesgue_subcubeInv_false_coord hyδ₀
    dsimp only [I₀]
    rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (Bool.false_ne_true hc), juxtapose01_def,
      ite_eq_left_iff.mpr fun hc ↦ False.elim (hc hle), hcoord]
  · have hδ₀ : δ₀ = fun _ ↦ true := by ext i; fin_cases i; exact h
    rw [hδ₀] at hyδ₀ ⊢
    obtain ⟨hgt, hcoord⟩ := unitLebesgue_subcubeInv_true_coord hyInt hyδ₀
    dsimp only [I₀]
    rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc rfl), juxtapose01_def,
      ite_eq_right_iff.mpr fun hc ↦ False.elim (hgt.not_ge hc), hcoord]

/-- Every dyadic step function space $E_u$ on `[0, 1]` is contained in `riemannSubmodule`. -/
theorem stepSpace_le_riemannSubmodule (u : ℕ) :
    stepSpace (𝕜 := ℝ) unitLebesgueSubdivision 1 1 ENNReal.one_ne_top u ≤ riemannSubmodule := by
  induction u with
  | zero =>
    change unitLebesgueSubdivision.stepSubmodule 1 ℝ 1 ENNReal.one_ne_top 0 ≤ riemannSubmodule
    rw [SubdivisionMeasureSpace.stepSubmodule_zero, Submodule.span_singleton_le_iff_mem]
    exact unitIndicator_mem_riemannSubmodule
  | succ u ih =>
    intro f hf
    rw [unitLebesgueSubdivision.mem_stepSubmodule_succ 1 ℝ 1 ENNReal.one_ne_top] at hf
    rcases hf with ⟨x, hx, rfl⟩
    exact riemannSubmodule_juxtapose fun δ ↦ ⟨x δ, ih (hx δ)⟩

/-- The uncompleted elementary simple space $\mathbf{S}_{\mathrm{id}_{\mathbb{R}}}([0, 1])$ is
contained in `riemannSubmodule` (`Section 4.4`, `main.tex` lines 1421–1423). -/
theorem elementarySimpleSpace_le_riemannSubmodule :
    elementarySimpleSpace (𝕜 := ℝ) unitLebesgueSubdivision 1 1 ENNReal.one_ne_top ≤
      riemannSubmodule :=
  iSup_le stepSpace_le_riemannSubmodule

private noncomputable def riemannJuxtaposeSubCLM :
    ((Fin 1 → Bool) → riemannSubmodule) →L[ℝ] riemannSubmodule :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨unitLebesgueSubdivision.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
          fun δ ↦ (x δ : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)),
          riemannSubmodule_juxtapose x⟩
      map_add' := fun x y ↦ Subtype.ext <|
        map_add (unitLebesgueSubdivision.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top)
          (fun δ ↦ (x δ : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)))
          (fun δ ↦ (y δ : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)))
      map_smul' := fun k x ↦ Subtype.ext <|
        map_smul (unitLebesgueSubdivision.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top) k
          (fun δ ↦ (x δ : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1))) }
    1
    fun x ↦ by
      let I₀ := unitLebesgueSubdivision
      change ‖I₀.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top
        fun δ ↦ (x δ : Lp ℝ 1 (I₀.cubeMeasure 1))‖ ≤ 1 * ‖x‖
      rw [one_mul, I₀.norm_juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      calc
        ∑ δ : Fin 1 → Bool, I₀.cubeWeight δ * ‖(x δ : Lp ℝ 1 (I₀.cubeMeasure 1))‖
            ≤ ∑ δ : Fin 1 → Bool, I₀.cubeWeight δ * ‖x‖ :=
              Finset.sum_le_sum fun δ _ ↦
                mul_le_mul_of_nonneg_left (norm_le_pi_norm x δ) (I₀.cubeWeight_nonneg δ)
        _ = ‖x‖ := by rw [← Finset.sum_mul, I₀.sum_cubeWeight 1, one_mul]

section CategoricalObject

variable {Λ : Type*} [Ring Λ] [Algebra ℝ Λ] (τ : Λ →ₐ[ℝ] ℝ)

/-- Restricted juxtaposition continuous linear map
$\gamma_{1/2}|_{R([0, 1])^{\oplus_1 2}} : R([0, 1])^{\oplus_1 2} \to R([0, 1])$
(`Section 4.4`, `main.tex` line 1424). -/
noncomputable def riemannJuxtaposeCLM :
    ((Fin 1 → Bool) → AugmentedModule τ riemannSubmodule) →L[ℝ]
      AugmentedModule τ riemannSubmodule :=
  (AugmentedModule.ofUnderlyingCLM τ riemannSubmodule).comp
    (riemannJuxtaposeSubCLM.comp
      (ContinuousLinearMap.pi fun δ ↦
        (AugmentedModule.toUnderlyingCLM τ riemannSubmodule).comp
          (ContinuousLinearMap.proj δ)))

private theorem riemannJuxtaposeCLM_coe
    (x : (Fin 1 → Bool) → AugmentedModule τ riemannSubmodule) :
    ((AugmentedModule.toUnderlying (τ := τ) (riemannJuxtaposeCLM τ x) :
        riemannSubmodule) : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) =
      unitLebesgueSubdivision.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top fun δ ↦
        ((AugmentedModule.toUnderlying (τ := τ) (x δ) :
          riemannSubmodule) : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) :=
  rfl

/-- **Section 4.4 (`(R([0, 1]), \mathbf{1}_{[0, 1]}, \gamma_{1/2}|_{R([0, 1])^{\oplus_1 2}})`,
`main.tex` lines 1424–1425)**: The genuine categorical object of Riemann-integrable functions in
the integral normed module category $\mathscr{N}^1_{\mathbb{R}}$. -/
noncomputable abbrev riemannIntegralNormedObj :
    IntegralNormedModule ℝ Λ τ 1 (1 : ℝ≥0∞).toReal unitLebesgueSubdivision.cubeWeight where
  carrier := AugmentedModule τ riemannSubmodule
  point := AugmentedModule.ofUnderlying (τ := τ)
    ⟨Lp.const 1 (unitLebesgueSubdivision.cubeMeasure 1) (1 : ℝ), unitIndicator_mem_riemannSubmodule⟩
  merge := riemannJuxtaposeCLM τ
  merge_smul a x := by
    apply (AugmentedModule.toUnderlying (τ := τ)).injective
    refine Subtype.ext ?_
    rw [riemannJuxtaposeCLM_coe, AugmentedModule.toUnderlying_smul, Submodule.coe_smul,
      riemannJuxtaposeCLM_coe]
    exact map_smul (unitLebesgueSubdivision.juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top) (τ a)
      (fun δ ↦ ((AugmentedModule.toUnderlying (τ := τ) (x δ) :
        riemannSubmodule) : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)))
  merge_point := by
    apply (AugmentedModule.toUnderlying (τ := τ)).injective
    refine Subtype.ext ?_
    rw [riemannJuxtaposeCLM_coe]
    exact unitLebesgueSubdivision.juxtaposeLp_const (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top (1 : ℝ)
  merge_norm_le x := by
    rw [← AugmentedModule.norm_toUnderlying, ← Submodule.norm_coe, riemannJuxtaposeCLM_coe,
      unitLebesgueSubdivision.norm_juxtaposeLp (𝕜 := ℝ) 1 ℝ 1 ENNReal.one_ne_top]
    rfl

/-- **Section 4.4
(`R([0, 1]) \hookrightarrow \widehat{\mathbf{S}_{\mathrm{id}_{\mathbb{R}}}([0, 1])}`,
`main.tex` line 1425)**: Subobject inclusion morphism in $\mathscr{N}^1_{\mathbb{R}}$ from
`riemannIntegralNormedObj` into the completed integral space on `[0, 1]`. -/
noncomputable def inclRiemannHom :
    riemannIntegralNormedObj τ ⟶
      (completedIntegralSpace unitLebesgueSubdivision τ 1 (1 : ℝ≥0∞)
        ENNReal.one_ne_top).toIntegralNormedModule :=
  IntegralNormedHom.ofContinuousLinearMap
    ((AugmentedModule.ofUnderlyingCLM τ
      (Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1))).comp
      (riemannSubmodule.subtypeL.comp
        (AugmentedModule.toUnderlyingCLM τ riemannSubmodule)))
    (by
      apply (AugmentedModule.toUnderlying (τ := τ)).injective
      rfl)
    (fun x ↦ by
      apply (AugmentedModule.toUnderlying (τ := τ)).injective
      exact riemannJuxtaposeCLM_coe τ x)

/-- The subobject inclusion morphism `inclRiemannHom` in $\mathscr{N}^1_{\mathbb{R}}$ is injective
(`Section 4.4`, `main.tex` line 1425). -/
theorem inclRiemannHom_injective :
    Injective (inclRiemannHom τ).toContinuousLinearMap := by
  intro x y hxy
  have hval : ((AugmentedModule.toUnderlying (τ := τ) x : riemannSubmodule) :
      Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) =
      ((AugmentedModule.toUnderlying (τ := τ) y : riemannSubmodule) :
        Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) :=
    congrArg (AugmentedModule.toUnderlying (τ := τ)) hxy
  exact (AugmentedModule.toUnderlying (τ := τ)).injective (Subtype.ext hval)

/-- Canonical scalar Banach `(Λ, τ)`-module $(\mathbb{R}, 1, m)$ viewed in
`IntegralBanachModule ℝ Λ τ 1 (1 : ℝ≥0∞).toReal unitLebesgueSubdivision.cubeWeight` (with
`merge_norm_le` stated via `(1 : ℝ≥0∞).toReal`). -/
noncomputable abbrev unitScalarIntegralBanachObj :
    IntegralBanachModule ℝ Λ τ 1 (1 : ℝ≥0∞).toReal unitLebesgueSubdivision.cubeWeight where
  carrier := AugmentedModule τ ℝ
  point := (scalarIntegralModule unitLebesgueSubdivision τ 1).point
  merge := (scalarIntegralModule unitLebesgueSubdivision τ 1).merge
  merge_smul := (scalarIntegralModule unitLebesgueSubdivision τ 1).merge_smul
  merge_point := (scalarIntegralModule unitLebesgueSubdivision τ 1).merge_point
  merge_norm_le x := by
    rw [ENNReal.toReal_one]
    exact (scalarIntegralModule unitLebesgueSubdivision τ 1).merge_norm_le x

/-- **Section 4.4 (`\widehat{T}_{(\mathbb{R}, 1, m)}|_{R([0, 1])}`, `main.tex` lines 1427–1442)**:
The restricted integral morphism in $\mathrm{Hom}_{\mathscr{N}^1}((R([0, 1]), \mathbf{1}_{[0, 1]},
\gamma_{1/2}|_{R([0, 1])^{\oplus_1 2}}), (\mathbb{R}, 1, m))$. -/
noncomputable def riemannRestrictedIntegralHom :
    riemannIntegralNormedObj τ ⟶
      (unitScalarIntegralBanachObj τ).toIntegralNormedModule :=
  inclRiemannHom τ ≫
    canonicalIntegralHom unitLebesgueSubdivision τ 1 (1 : ℝ≥0∞) ENNReal.one_ne_top
      (unitScalarIntegralBanachObj τ)

/-- **Section 4.4 (`main.tex` lines 1427–1442)**: Evaluating `riemannRestrictedIntegralHom` on any
`f : riemannSubmodule` represented a.e. by `F : ℝ → ℝ` with Riemann integral `val`
(`HasRiemannStieltjesIntegral F id 0 1 val`) yields the exact Riemann integral `val`. -/
theorem riemannRestrictedIntegralHom_eq_riemannIntegral
    (f : riemannSubmodule) {F : ℝ → ℝ} {val : ℝ}
    (hF : HasRiemannStieltjesIntegral F id 0 1 val)
    (hae : ∀ᵐ y ∂(unitLebesgueSubdivision.cubeMeasure 1),
      (f : Lp ℝ 1 (unitLebesgueSubdivision.cubeMeasure 1)) y = F (y 0 : ℝ)) :
    AugmentedModule.toUnderlying (τ := τ) (M := ℝ)
      ((riemannRestrictedIntegralHom τ).toContinuousLinearMap
        (AugmentedModule.ofUnderlying (τ := τ) f)) = val := by
  let I₀ := unitLebesgueSubdivision
  let bochHom :
      lpIntegralBanachModule I₀ τ 1 1 ENNReal.one_ne_top ⟶ unitScalarIntegralBanachObj τ :=
    { toContinuousLinearMap := (bochnerIntegralHom I₀ τ 1).toContinuousLinearMap
      map_smul_algebra := (bochnerIntegralHom I₀ τ 1).map_smul_algebra
      map_point := (bochnerIntegralHom I₀ τ 1).map_point
      map_merge := (bochnerIntegralHom I₀ τ 1).map_merge }
  have huniq :
      canonicalIntegralHom I₀ τ 1 (1 : ℝ≥0∞) ENNReal.one_ne_top (unitScalarIntegralBanachObj τ) =
        bochHom :=
    (theorem_2_3_hom_eq I₀ τ 1 (1 : ℝ≥0∞) ENNReal.one_ne_top
      (unitScalarIntegralBanachObj τ) bochHom).symm
  have hval :
      AugmentedModule.toUnderlying (τ := τ) (M := ℝ)
        ((riemannRestrictedIntegralHom τ).toContinuousLinearMap
          (AugmentedModule.ofUnderlying (τ := τ) f)) =
      categoricalIntegralValue I₀ τ 1
        (f : Lp ℝ 1 (I₀.cubeMeasure 1)) := by
    have hrhs :
        (riemannRestrictedIntegralHom τ).toContinuousLinearMap
          (AugmentedModule.ofUnderlying (τ := τ) f) =
        (canonicalIntegralHom I₀ τ 1 (1 : ℝ≥0∞) ENNReal.one_ne_top
          (unitScalarIntegralBanachObj τ)).toContinuousLinearMap
          ((inclRiemannHom τ).toContinuousLinearMap
            (AugmentedModule.ofUnderlying (τ := τ) f)) := rfl
    have hincl :
        (inclRiemannHom τ).toContinuousLinearMap (AugmentedModule.ofUnderlying (τ := τ) f) =
        AugmentedModule.ofUnderlying (τ := τ) (f : Lp ℝ 1 (I₀.cubeMeasure 1)) := rfl
    rw [hrhs, hincl, huniq]
    change AugmentedModule.toUnderlying (τ := τ) (M := ℝ)
        ((bochnerIntegralHom I₀ τ 1).toContinuousLinearMap
          (AugmentedModule.ofUnderlying (τ := τ) (f : Lp ℝ 1 (I₀.cubeMeasure 1)))) =
      categoricalIntegralValue I₀ τ 1 (f : Lp ℝ 1 (I₀.cubeMeasure 1))
    rw [categoricalIntegralValue_eq_integral]
    rfl
  rw [hval]
  have hint_eq := categoricalIntegralValue_lebesgue_eq_intervalIntegral
    (𝕜 := ℝ) (Λ := Λ) τ (c := (0 : ℝ)) (ξ := (1 / 2 : ℝ)) (d := (1 : ℝ))
    (by norm_num) (by norm_num) (f : Lp ℝ 1 _) F hae
  rw [hint_eq]
  exact (intervalIntegrable_and_integral_eq_of_riemannIntegrableOn01 hF).2

end CategoricalObject

end RiemannCategoricalSubobject

end Papers.arxiv_2406_00161
