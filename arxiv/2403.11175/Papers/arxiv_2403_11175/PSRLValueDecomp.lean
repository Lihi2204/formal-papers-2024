module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.PosteriorVariance
public import Papers.arxiv_2403_11175.AnalysisTools
public import Papers.arxiv_2403_11175.CondIndep
public import Papers.arxiv_2403_11175.PSRLProcess
public import Papers.arxiv_2403_11175.PSRLCondIndep

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PSRL Value-Targeted Decomposition and Pessimism Vanishing

Formalization in Lean with standard axioms of the parametric value-function measurability bridge,
full-stage transition conditional expectation, pessimism vanishing, and history-conditioned
estimation error decompositions from Yingru Li and
Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling reinforcement learning with function
approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.mFull`, `Papers.arxiv_2403_11175.condExp_mFull_stageSucc`:
  full-stage history $\sigma$-algebra and general conditional transition expectation identity.
- `Papers.arxiv_2403_11175.pessimism_vanishing`: conditional vanishing of the episode-$\ell$
  pessimism gap given $\mathcal{H}_\ell$.
- `Papers.arxiv_2403_11175.condExp_estErr_decomp`,
  `Papers.arxiv_2403_11175.condExp_abs_estErr_decomp`,
  `Papers.arxiv_2403_11175.condExp_estErr_linear_decomp`,
  `Papers.arxiv_2403_11175.condExp_abs_estErr_linear_decomp`: history-conditioned estimation
  error decompositions.

## Source correspondence

- `sections/analysis_perspective.tex`: pessimism vanishing, ,
  .
- `sections/regret_decompose.tex`: .
- `appendix/prelim_proofs.tex`: proofs of  and
  .

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Matrix Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder

/-! ### 1. Parametric Value Function Measurability Bridge -/

section ParametricValFun

private def linValFun {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (rew : Fin H → S → A → ℝ) (θ : Fin H → EuclideanSpace ℝ (Fin d))
    (π : DetPolicy S A H) (j : ℕ) (s : S) : ℝ :=
  if hj : j < H then
    max 0 (min (H : ℝ)
      (rew ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s) +
        ⟪θ ⟨j, hj⟩, valueCorFeat ν φ (linValFun ν φ rew θ π (j + 1))
          ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s)⟫))
  else 0
termination_by H - j

private lemma valFun_eq_linValFun {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (rew : Fin H → S → A → ℝ) (M : FiniteHorizonMDP S A H)
    (θ : Fin H → EuclideanSpace ℝ (Fin d))
    (hlin : IsLinearMixtureKernel ν φ M θ) (hrew : M.reward = rew)
    (π : DetPolicy S A H) (j : ℕ) (s : S) :
    valFun M π j s = linValFun ν φ rew θ π j s := by
  by_cases hj : j < H
  · rw [valFun_succ_of_lt M π hj s, linValFun, dite_eq_left hj, hrew]
    have ih : valFun M π (j + 1) = linValFun ν φ rew θ π (j + 1) :=
      funext fun s' ↦ valFun_eq_linValFun ν φ rew M θ hlin hrew π (j + 1) s'
    have hker : kernelOp M (valFun M π (j + 1)) ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s) =
        ⟪θ ⟨j, hj⟩, valueCorFeat ν φ (linValFun ν φ rew θ π (j + 1))
          ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s)⟫ := by
      rw [kernelOp_apply, ← ih]
      exact hlin ⟨j, hj⟩ s (π.act ⟨j, hj⟩ s) (valFun M π (j + 1)) (measurable_valFun M π (j + 1))
        ⟨(H : ℝ), fun y ↦ by
          have hy := valFun_mem_Icc M π (j + 1) y
          rw [abs_of_nonneg hy.1]
          exact hy.2⟩
    have hmem := valFun_mem_Icc M π j s
    rw [valFun_succ_of_lt M π hj s, hrew, hker] at hmem
    rw [hker, min_eq_right hmem.2, max_eq_right hmem.1]
  · rw [valFun_ge_horizon M π (not_lt.mp hj) s, linValFun, dite_eq_right hj]
termination_by H - j

private lemma measurable_linValFun_param {S A Ω Pol : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Pol] {H d : ℕ}
    (ν : Measure S) [SFinite ν] (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2))
    (rew : Fin H → S → A → ℝ) (hrew : ∀ h, Measurable (fun q : S × A ↦ rew h q.1 q.2))
    (evalPol : Pol → DetPolicy S A H)
    (heval : ∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2))
    {θ : Ω → Fin H → EuclideanSpace ℝ (Fin d)} (hθ : Measurable θ)
    {p : Ω → Pol} (hp : Measurable p) (j : ℕ) :
    Measurable (fun q : Ω × S ↦ linValFun ν φ rew (θ q.1) (evalPol (p q.1)) j q.2) := by
  by_cases hj : j < H
  · have heq :
        (fun q : Ω × S ↦ linValFun ν φ rew (θ q.1) (evalPol (p q.1)) j q.2) =
        fun q : Ω × S ↦ max 0 (min (H : ℝ)
          (rew ⟨j, hj⟩ q.2 ((evalPol (p q.1)).act ⟨j, hj⟩ q.2) +
            ⟪θ q.1 ⟨j, hj⟩, valueCorFeat ν φ (linValFun ν φ rew (θ q.1) (evalPol (p q.1)) (j + 1))
              ⟨j, hj⟩ q.2 ((evalPol (p q.1)).act ⟨j, hj⟩ q.2)⟫)) := by
      ext q; rw [linValFun, dite_eq_left hj]
    rw [heq]
    have ih := measurable_linValFun_param ν φ hφ rew hrew evalPol heval hθ hp (j + 1)
    have hact : Measurable (fun q : Ω × S ↦ (evalPol (p q.1)).act ⟨j, hj⟩ q.2) :=
      (heval ⟨j, hj⟩).comp ((hp.comp measurable_fst).prodMk measurable_snd)
    have hrew_q : Measurable (fun q : Ω × S ↦
        rew ⟨j, hj⟩ q.2 ((evalPol (p q.1)).act ⟨j, hj⟩ q.2)) :=
      (hrew ⟨j, hj⟩).comp (measurable_snd.prodMk hact)
    have hV : Measurable (Function.uncurry
        (fun (q : Ω × S) (y : S) ↦
          linValFun ν φ rew (θ q.1) (evalPol (p q.1)) (j + 1) y)) :=
      ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hfeat := measurable_valueCorFeat_param ν φ hφ ⟨j, hj⟩ measurable_snd hact hV
    have hθj : Measurable (fun q : Ω × S ↦ θ q.1 ⟨j, hj⟩) :=
      (measurable_pi_apply ⟨j, hj⟩).comp (hθ.comp measurable_fst)
    have hinner : Measurable (fun q : Ω × S ↦
        ⟪θ q.1 ⟨j, hj⟩, valueCorFeat ν φ (linValFun ν φ rew (θ q.1) (evalPol (p q.1)) (j + 1))
          ⟨j, hj⟩ q.2 ((evalPol (p q.1)).act ⟨j, hj⟩ q.2)⟫) :=
      (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
        (hθj.prodMk hfeat)
    exact (continuous_const.max (continuous_const.min continuous_id)).measurable.comp
      (hrew_q.add hinner)
  · have heq : (fun q : Ω × S ↦ linValFun ν φ rew (θ q.1) (evalPol (p q.1)) j q.2) =
        fun _ ↦ 0 := by ext q; rw [linValFun, dite_eq_right hj]
    rw [heq]; exact measurable_const
termination_by H - j

private lemma measurable_valFun_of_isLinearMixtureKernel {S A Ω Pol : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace Pol] {H d : ℕ}
    (ν : Measure S) [SFinite ν] (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2))
    (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
    (hM_rew : ∀ θ₁ θ₂, (M_lin θ₁).reward = (M_lin θ₂).reward)
    (evalPol : Pol → DetPolicy S A H)
    (heval : ∀ h, Measurable (fun q : Pol × S ↦ (evalPol q.1).act h q.2))
    (m : MeasurableSpace Ω) {θ : Ω → Fin H → EuclideanSpace ℝ (Fin d)}
    (hθ : Measurable[m] θ) {p : Ω → Pol} (hp : Measurable[m] p)
    (hlin : ∀ ω, IsLinearMixtureKernel ν φ (M_lin (θ ω)) (θ ω)) (j : ℕ) :
    @Measurable (Ω × S) ℝ (m.prod inferInstance) inferInstance
      (fun q ↦ valFun (M_lin (θ q.1)) (evalPol (p q.1)) j q.2) := by
  have heq :
      (fun q : Ω × S ↦ valFun (M_lin (θ q.1)) (evalPol (p q.1)) j q.2) =
      fun q : Ω × S ↦ linValFun ν φ (M_lin 0).reward (θ q.1) (evalPol (p q.1)) j q.2 := by
    ext q
    exact valFun_eq_linValFun ν φ (M_lin 0).reward (M_lin (θ q.1)) (θ q.1) (hlin q.1)
      (hM_rew (θ q.1) 0) (evalPol (p q.1)) j q.2
  rw [heq]
  exact @measurable_linValFun_param S A Ω Pol _ _ m _ H d ν _ φ hφ (M_lin 0).reward
    (M_lin 0).measurable_reward evalPol heval θ hθ p hp j

end ParametricValFun

/-! ### 2. Full-Stage History Conditional Expectation Bridge -/

section FullStageBridge

/-- Full-stage history $\sigma$-algebra containing $\Theta^*$, $\mathcal{H}^o_\ell$,
$\mathcal{H}^u_\ell$, $U_\ell$, and $\hat{O}_{\ell, j}$. -/
@[expose, instance_reducible]
def mFull {S A Ω 𝒰 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] {L H d : ℕ}
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (U : Fin L → Ω → 𝒰) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (j : Fin H) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦
    (fun k ↦ θStar k ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω,
      U ℓ ω, stageObsMap s a Vhat ℓ j.castSucc ω)) inferInstance

/-- Definitional unfolding of `mFull`. -/
lemma mFull_def {S A Ω 𝒰 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] {L H d : ℕ}
    (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (U : Fin L → Ω → 𝒰) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (j : Fin H) :
    mFull θStar s a U Vhat ℓ j =
      MeasurableSpace.comap (fun ω ↦
        (fun k ↦ θStar k ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω,
          U ℓ ω, stageObsMap s a Vhat ℓ j.castSucc ω)) inferInstance := rfl

section MeasHelpers

private lemma comap_comp_le' {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (f : Ω → α) {g : α → β} (hg : Measurable g) :
    MeasurableSpace.comap (fun ω ↦ g (f ω)) mβ ≤ MeasurableSpace.comap f mα :=
  (MeasurableSpace.comap_comp (g := f) (f := g)).symm ▸ MeasurableSpace.comap_mono hg.comap_le

private lemma measurable_prodMk_m {Ω α β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : Ω → β} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ (f ω, g ω)) := by
  let : MeasurableSpace Ω := m; exact hf.prodMk hg

private lemma measurable_comp_m {Ω α β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : α → β} (hg : Measurable g) (hf : Measurable[m] f) :
    Measurable[m] (fun ω ↦ g (f ω)) := by
  let : MeasurableSpace Ω := m; exact hg.comp hf

private lemma measurable_sub_prod_m {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {f g : Ω × S → ℝ} (hf : Measurable[m.prod inferInstance] f)
    (hg : Measurable[m.prod inferInstance] g) :
    Measurable[m.prod inferInstance] (fun q ↦ f q - g q) := by
  let : MeasurableSpace Ω := m; exact hf.sub hg

private lemma measurable_inner_m {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f g : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ ⟪f ω, g ω⟫) := by
  let : MeasurableSpace Ω := m
  exact (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp (hf.prodMk hg)

private lemma measurable_evalVal_prod_m {Ω S 𝒱 : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace 𝒱] {evalVal : 𝒱 → S → ℝ}
    (heval : Measurable (fun q : 𝒱 × S ↦ evalVal q.1 q.2))
    {V : Ω → 𝒱} (hV : Measurable[m] V) :
    Measurable[m.prod inferInstance] (Function.uncurry (fun ω y ↦ evalVal (V ω) y)) := by
  let : MeasurableSpace Ω := m
  exact heval.comp ((hV.comp measurable_fst).prodMk measurable_snd)

private lemma measurable_uncurry_apply_m {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] {F : Ω → S → ℝ}
    (hF : Measurable[m.prod inferInstance] (Function.uncurry F)) (ω : Ω) : Measurable (F ω) := by
  let : MeasurableSpace Ω := m
  exact hF.comp measurable_prodMk_left

private lemma stronglyMeasurable_integral_kernel_m {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] (κ : Ω → Measure S) (hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ_meas : ∀ B, MeasurableSet B → Measurable[m] (fun ω ↦ κ ω B))
    {F : Ω → S → ℝ} (hF : Measurable[m.prod inferInstance] (Function.uncurry F)) :
    StronglyMeasurable[m] (fun ω ↦ ∫ y, F ω y ∂κ ω) := by
  let : MeasurableSpace Ω := m
  let K : Kernel Ω S :=
    { toFun := κ
      measurable' := Measure.measurable_of_measurable_coe κ hκ_meas }
  have : IsMarkovKernel K := ⟨hκ_prob⟩
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := K) hF.stronglyMeasurable :
    StronglyMeasurable[m] (fun ω ↦ ∫ y, F ω y ∂K ω))

private lemma comap_of_measurable_m {Ω α : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    {f : Ω → α} (hf : Measurable[m] f) : MeasurableSpace.comap f inferInstance ≤ m := by
  let : MeasurableSpace Ω := m; exact hf.comap_le

private lemma measurable_of_comap_le_m {Ω α : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    {f : Ω → α} (hf : MeasurableSpace.comap f inferInstance ≤ m) : Measurable[m] f := by
  let : MeasurableSpace Ω := m; exact Measurable.of_comap_le hf

private lemma measurable_pi_m {Ω ι : Type*} {α : ι → Type*} {m : MeasurableSpace Ω}
    [∀ i, MeasurableSpace (α i)] {f : Ω → ∀ i, α i} (hf : ∀ i, Measurable[m] (fun ω ↦ f ω i)) :
    Measurable[m] f := by
  let : MeasurableSpace Ω := m; exact measurable_pi_iff.mpr hf

private lemma measurable_prod_mk_le {Ω S : Type*} {m m₀ : MeasurableSpace Ω} [MeasurableSpace S]
    (hm : m ≤ m₀) {g : Ω → S} (hg : Measurable[m₀] g)
    {F : Ω → S → ℝ} (hF : Measurable[m.prod inferInstance] (Function.uncurry F)) :
    Measurable[m₀] (fun ω ↦ F ω (g ω)) := by
  let : MeasurableSpace Ω := m₀
  exact (hF.mono (MeasurableSpace.prod_mono hm le_rfl) le_rfl).comp (measurable_id.prodMk hg)

end MeasHelpers

section
variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

private def mFullMap (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
    (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
    (U : Fin L → Ω → 𝒰) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
    (ℓ : Fin L) (j : Fin H) (ω : Ω) :=
  (fun k ↦ θStar k ω, obsHistMap s a ℓ.castSucc ω, algHistMap U ℓ.castSucc ω,
    U ℓ ω, stageObsMap s a Vhat ℓ j.castSucc ω)

/-- `mFull` is a sub-$\sigma$-algebra of the ambient measurable space. -/
lemma mFull_le
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) :
    mFull θStar s a U Vhat ℓ j ≤ m₀ := by
  rw [mFull_def]
  refine Measurable.comap_le ?_
  refine (measurable_pi_iff.mpr hPSRL.measurable_θStar).prodMk ?_
  refine (Measurable.of_comap_le (hPSRL.obsHist_le ℓ.castSucc)).prodMk ?_
  refine (Measurable.of_comap_le (hPSRL.algHist_le ℓ.castSucc)).prodMk ?_
  refine (hPSRL.measurable_U ℓ).prodMk (measurable_pi_iff.mpr fun k ↦ ?_)
  refine (hPSRL.measurable_s ℓ _).prodMk (Measurable.prodMk ?_ (hPSRL.measurable_Vhat ℓ _))
  by_cases hk : k.1 < H
  · simp only [hk, ↓reduceDIte]; exact measurable_inr.comp (hPSRL.measurable_a ℓ _)
  · simp only [hk, ↓reduceDIte]; exact measurable_const

/-- `stageHist s a π Vhat ℓ j.castSucc` is a sub-$\sigma$-algebra of `mFull`. -/
lemma stageHist_le_mFull
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) :
    stageHist s a π Vhat ℓ j.castSucc ≤ mFull θStar s a U Vhat ℓ j := by
  let F := mFullMap θStar s a U Vhat ℓ j
  have hobs : obsHist s a ℓ.castSucc ≤ mFull θStar s a U Vhat ℓ j := by
    rw [obsHist_def, mFull_def]
    exact comap_comp_le' F (measurable_fst.comp measurable_snd)
  have halg : algHist U ℓ.castSucc ≤ mFull θStar s a U Vhat ℓ j := by
    rw [algHist_def, mFull_def]
    exact comap_comp_le' F (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hU : MeasurableSpace.comap (U ℓ) inferInstance ≤ mFull θStar s a U Vhat ℓ j := by
    rw [mFull_def]
    exact comap_comp_le' F
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have haug : Measurable[mFull θStar s a U Vhat ℓ j] (augHistMap s a π Vhat ℓ.castSucc) :=
    measurable_of_comap_le_m <|
      (augHist_le_obsHist_sup_algHist s a U π Vhat hPSRL.measurable_π_hist_U
        hPSRL.measurable_Vhat_hist_U ℓ.castSucc).trans (sup_le hobs halg)
  have hπ : Measurable[mFull θStar s a U Vhat ℓ j] (π ℓ) :=
    (hPSRL.measurable_π_hist_U ℓ).mono (sup_le (sup_le hobs halg) hU) le_rfl
  have hst : Measurable[mFull θStar s a U Vhat ℓ j] (stageObsMap s a Vhat ℓ j.castSucc) :=
    measurable_of_comap_le_m <| by
      rw [mFull_def]
      exact comap_comp_le' F
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  rw [stageHist_def]
  exact comap_of_measurable_m (measurable_prodMk_m haug (measurable_prodMk_m hπ hst))

omit m₀ [StandardBorelSpace Ω] in
/-- Coordinate `θStar k` is measurable with respect to `mFull`. -/
lemma θStar_le_mFull (ℓ : Fin L) (j k : Fin H) :
    MeasurableSpace.comap (θStar k) inferInstance ≤ mFull θStar s a U Vhat ℓ j := by
  rw [mFull_def]
  exact comap_comp_le' (mFullMap θStar s a U Vhat ℓ j)
    ((measurable_pi_apply k).comp measurable_fst)

omit m₀ [StandardBorelSpace Ω] in
/-- The entire parameter vector `θStar` is measurable with respect to `mFull`. -/
lemma all_θStar_le_mFull (ℓ : Fin L) (j : Fin H) :
    MeasurableSpace.comap (fun ω k ↦ θStar k ω) inferInstance ≤ mFull θStar s a U Vhat ℓ j := by
  rw [mFull_def]
  exact comap_comp_le' (mFullMap θStar s a U Vhat ℓ j) measurable_fst

/-- The sampled parameter vector `θHat ℓ` is measurable with respect to `mFull`. -/
lemma all_θHat_le_mFull
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) :
    MeasurableSpace.comap (fun ω k ↦ θHat ℓ k ω) inferInstance ≤ mFull θStar s a U Vhat ℓ j := by
  let F := mFullMap θStar s a U Vhat ℓ j
  have hobs : obsHist s a ℓ.castSucc ≤ mFull θStar s a U Vhat ℓ j := by
    rw [obsHist_def, mFull_def]
    exact comap_comp_le' F (measurable_fst.comp measurable_snd)
  have hU : MeasurableSpace.comap (U ℓ) inferInstance ≤ mFull θStar s a U Vhat ℓ j := by
    rw [mFull_def]
    exact comap_comp_le' F
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine comap_of_measurable_m (measurable_pi_m fun k ↦ ?_)
  exact (hPSRL.measurable_θHat_obs_U ℓ k).mono (sup_le hobs hU) le_rfl

private lemma measurable_mFull_kernel_real
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) {B : Set S} (hB : MeasurableSet B) :
    Measurable[mFull θStar s a U Vhat ℓ j]
      (fun ω ↦ ((M_lin (fun k ↦ θStar k ω)).transition j (s ℓ j.castSucc ω) (a ℓ j ω)).real B) := by
  have hs_mF : Measurable[mFull θStar s a U Vhat ℓ j] (s ℓ j.castSucc) :=
    (measurable_s_stageHist s a π Vhat ℓ (j := j.castSucc) le_rfl).mono
      (stageHist_le_mFull hPSRL ℓ j) le_rfl
  have ha_mF : Measurable[mFull θStar s a U Vhat ℓ j] (a ℓ j) :=
    (measurable_a_stageHist_castSucc s a π Vhat ℓ j).mono
      (stageHist_le_mFull hPSRL ℓ j) le_rfl
  have hθj_mF : Measurable[mFull θStar s a U Vhat ℓ j] (θStar j) :=
    measurable_of_comap_le_m (θStar_le_mFull ℓ j j)
  have heq :
      (fun ω ↦ ((M_lin (fun k ↦ θStar k ω)).transition j
        (s ℓ j.castSucc ω) (a ℓ j ω)).real B) =
      fun ω ↦ ⟪θStar j ω, valueCorFeat ν φ (B.indicator (fun _ ↦ (1 : ℝ))) j
        (s ℓ j.castSucc ω) (a ℓ j ω)⟫ := by
    ext ω
    have hint_ind :
        ((M_lin (fun k ↦ θStar k ω)).transition j (s ℓ j.castSucc ω) (a ℓ j ω)).real B =
        ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y
          ∂((M_lin (fun k ↦ θStar k ω)).transition j (s ℓ j.castSucc ω) (a ℓ j ω)) := by
      rw [integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one, Measure.real]
    rw [hint_ind]
    exact hPSRL.isLinearMixtureKernel_θStar ω j (s ℓ j.castSucc ω) (a ℓ j ω)
      (B.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hB)
      ⟨1, fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]⟩
  rw [heq]
  have hfeat := measurable_valueCorFeat_prod ν φ hPSRL.measurable_φ j
    ((measurable_const (a := (1 : ℝ))).indicator hB)
  have hXY : Measurable[mFull θStar s a U Vhat ℓ j]
      (fun ω ↦ valueCorFeat ν φ (B.indicator fun _ ↦ (1 : ℝ)) j
        (s ℓ j.castSucc ω) (a ℓ j ω)) := by
    let : MeasurableSpace Ω := mFull θStar s a U Vhat ℓ j
    exact hfeat.comp (hs_mF.prodMk ha_mF)
  exact measurable_inner_m hθj_mF hXY

private lemma integrable_kernel_sub_eval_mFull
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) {F : Ω → S → ℝ}
    (hF_meas : Measurable[(mFull θStar s a U Vhat ℓ j).prod inferInstance] (Function.uncurry F))
    (hF_bdd : ∃ C : ℝ, ∀ ω y, |F ω y| ≤ C) :
    let κ : Ω → Measure S := fun ω ↦
      (M_lin (fun k ↦ θStar k ω)).transition j (s ℓ j.castSucc ω) (a ℓ j ω)
    Integrable (fun ω ↦ ∫ y, F ω y ∂κ ω) P ∧
      Integrable (fun ω ↦ F ω (s ℓ j.succ ω)) P ∧
      StronglyMeasurable[mFull θStar s a U Vhat ℓ j] (fun ω ↦ ∫ y, F ω y ∂κ ω) := by
  intro κ
  rcases hF_bdd with ⟨C, hC⟩
  have hmF := mFull_le hPSRL ℓ j
  have hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω) :=
    fun ω ↦ (M_lin _).isProbabilityMeasure_transition j (s ℓ j.castSucc ω) (a ℓ j ω)
  have hκ_meas : ∀ B, MeasurableSet B →
      Measurable[mFull θStar s a U Vhat ℓ j] (fun ω ↦ κ ω B) := fun B hB ↦ by
    have heq : (fun ω ↦ κ ω B) = fun ω ↦ ENNReal.ofReal ((κ ω).real B) := by
      ext ω; have := hκ_prob ω; exact (ENNReal.ofReal_toReal (measure_ne_top (κ ω) B)).symm
    rw [heq]
    exact measurable_comp_m ENNReal.measurable_ofReal (measurable_mFull_kernel_real hPSRL ℓ j hB)
  have hK_sm : StronglyMeasurable[mFull θStar s a U Vhat ℓ j] (fun ω ↦ ∫ y, F ω y ∂κ ω) :=
    stronglyMeasurable_integral_kernel_m κ hκ_prob hκ_meas hF_meas
  have hG_int : Integrable (fun ω ↦ ∫ y, F ω y ∂κ ω) P := by
    refine Integrable.mono' (integrable_const (max C 0))
      (hK_sm.mono hmF).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have := hκ_prob ω
    have hFy_int : Integrable (F ω) (κ ω) :=
      Integrable.mono' (integrable_const (max C 0))
        (measurable_uncurry_apply_m hF_meas ω).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ (hC ω y).trans (le_max_left C 0))
    calc ‖∫ y, F ω y ∂κ ω‖ ≤ ∫ y, ‖F ω y‖ ∂κ ω := norm_integral_le_integral_norm _
      _ ≤ ∫ _, max C 0 ∂κ ω :=
        integral_mono hFy_int.norm (integrable_const (max C 0)) fun y ↦
          (hC ω y).trans (le_max_left C 0)
      _ = max C 0 := by simp
  have hFs_meas : Measurable (fun ω ↦ F ω (s ℓ j.succ ω)) :=
    measurable_prod_mk_le hmF (hPSRL.measurable_s ℓ j.succ) hF_meas
  have hFs_int : Integrable (fun ω ↦ F ω (s ℓ j.succ ω)) P :=
    Integrable.mono' (integrable_const (max C 0)) hFs_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (hC ω (s ℓ j.succ ω)).trans (le_max_left C 0))
  exact ⟨hG_int, hFs_int, hK_sm⟩

private lemma condExp_mFull_stageSucc_and_diff
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) {F : Ω → S → ℝ}
    (hF_meas : Measurable[(mFull θStar s a U Vhat ℓ j).prod inferInstance] (Function.uncurry F))
    (hF_bdd : ∃ C : ℝ, ∀ ω y, |F ω y| ≤ C) :
    P[fun ω ↦ (∫ y, F ω y ∂((M_lin (fun k ↦ θStar k ω)).transition j
          (s ℓ j.castSucc ω) (a ℓ j ω))) - F ω (s ℓ j.succ ω) |
        mFull θStar s a U Vhat ℓ j] =ᵐ[P] 0 ∧
    P[fun ω ↦ F ω (s ℓ j.succ ω) | mFull θStar s a U Vhat ℓ j] =ᵐ[P]
      fun ω ↦ ∫ y, F ω y ∂((M_lin (fun k ↦ θStar k ω)).transition j
        (s ℓ j.castSucc ω) (a ℓ j ω)) := by
  have hmF := mFull_le hPSRL ℓ j
  let κ : Ω → Measure S := fun ω ↦
    (M_lin (fun k ↦ θStar k ω)).transition j (s ℓ j.castSucc ω) (a ℓ j ω)
  have hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω) :=
    fun ω ↦ (M_lin _).isProbabilityMeasure_transition j (s ℓ j.castSucc ω) (a ℓ j ω)
  have hκ_meas : ∀ B, MeasurableSet B →
      Measurable[mFull θStar s a U Vhat ℓ j] (fun ω ↦ κ ω B) := fun B hB ↦ by
    have heq : (fun ω ↦ κ ω B) = fun ω ↦ ENNReal.ofReal ((κ ω).real B) := by
      ext ω; have := hκ_prob ω; exact (ENNReal.ofReal_toReal (measure_ne_top (κ ω) B)).symm
    rw [heq]
    exact measurable_comp_m ENNReal.measurable_ofReal (measurable_mFull_kernel_real hPSRL ℓ j hB)
  have hκ_cond : ∀ A B, MeasurableSet[mFull θStar s a U Vhat ℓ j] A → MeasurableSet B →
      ∫ ω in A, (κ ω).real B ∂P = P.real (A ∩ s ℓ j.succ ⁻¹' B) := by
    intro A B hA hB
    have hce_ind := hPSRL.condExp_s_succ ℓ j (B.indicator (fun _ ↦ (1 : ℝ)))
      (measurable_const.indicator hB) ⟨1, fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]⟩
    rw [← mFull_def] at hce_ind
    have hce_eq : (fun ω ↦ (κ ω).real B) =ᵐ[P]
        P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (s ℓ j.succ ω) |
          mFull θStar s a U Vhat ℓ j] := by
      filter_upwards [hce_ind] with ω hω
      rw [hω, integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one, Measure.real]
    have hset_int : ∫ ω in A, (κ ω).real B ∂P =
        ∫ ω in A, P[fun ω' ↦ B.indicator (fun _ ↦ (1 : ℝ)) (s ℓ j.succ ω') |
          mFull θStar s a U Vhat ℓ j] ω ∂P :=
      setIntegral_congr_ae (hmF A hA) (hce_eq.mono fun _ hx _ ↦ hx)
    have hind_eq : (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (s ℓ j.succ ω)) =
        (s ℓ j.succ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := rfl
    rw [hset_int, hind_eq, setIntegral_condExp hmF
      ((integrable_const (1 : ℝ)).indicator ((hPSRL.measurable_s ℓ j.succ) hB)) hA]
    rw [setIntegral_indicator ((hPSRL.measurable_s ℓ j.succ) hB), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Set.inter_comm]
  have hmd := martingale_diff_condExp hmF (hPSRL.measurable_s ℓ j.succ) hκ_prob hκ_meas
    hκ_cond hF_meas hF_bdd
  refine ⟨hmd, ?_⟩
  obtain ⟨hG_int, hFs_int, hK_sm⟩ := integrable_kernel_sub_eval_mFull hPSRL ℓ j hF_meas hF_bdd
  have hce_G : P[fun ω ↦ ∫ y, F ω y ∂κ ω | mFull θStar s a U Vhat ℓ j] =
      fun ω ↦ ∫ y, F ω y ∂κ ω := condExp_of_stronglyMeasurable hmF hK_sm hG_int
  filter_upwards [hmd, condExp_sub hG_int hFs_int (mFull θStar s a U Vhat ℓ j)] with ω h0 hsub
  have h0' : P[(fun ω' ↦ ∫ y, F ω' y ∂κ ω') - (fun ω' ↦ F ω' (s ℓ j.succ ω')) |
      mFull θStar s a U Vhat ℓ j] ω = 0 := h0
  rw [hsub, Pi.sub_apply, hce_G, sub_eq_zero] at h0'
  exact h0'.symm

/-- General conditional expectation identity given `mFull` for any bounded jointly
`(mFull ℓ j).prod inferInstance`-measurable function `F : Ω → S → ℝ`. -/
theorem condExp_mFull_stageSucc
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) {F : Ω → S → ℝ}
    (hF_meas : Measurable[(mFull θStar s a U Vhat ℓ j).prod inferInstance] (Function.uncurry F))
    (hF_bdd : ∃ C : ℝ, ∀ ω y, |F ω y| ≤ C) :
    P[fun ω ↦ F ω (s ℓ j.succ ω) | mFull θStar s a U Vhat ℓ j] =ᵐ[P]
      fun ω ↦ ∫ y, F ω y ∂((M_lin (fun k ↦ θStar k ω)).transition j
        (s ℓ j.castSucc ω) (a ℓ j ω)) :=
  (condExp_mFull_stageSucc_and_diff hPSRL ℓ j hF_meas hF_bdd).2

private lemma condExp_martingaleDiff_stageHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) {F : Ω → S → ℝ}
    (hF_meas : Measurable[(mFull θStar s a U Vhat ℓ j).prod inferInstance] (Function.uncurry F))
    (hF_bdd : ∃ C : ℝ, ∀ ω y, |F ω y| ≤ C) :
    P[fun ω ↦ (∫ y, F ω y ∂((M_lin (fun k ↦ θStar k ω)).transition j
        (s ℓ j.castSucc ω) (a ℓ j ω))) - F ω (s ℓ j.succ ω) |
      stageHist s a π Vhat ℓ j.castSucc] =ᵐ[P] 0 := by
  have hmd := (condExp_mFull_stageSucc_and_diff hPSRL ℓ j hF_meas hF_bdd).1
  have htower := condExp_condExp_of_le (μ := P)
    (f := fun ω ↦ (∫ y, F ω y ∂((M_lin (fun k ↦ θStar k ω)).transition j
      (s ℓ j.castSucc ω) (a ℓ j ω))) - F ω (s ℓ j.succ ω))
    (stageHist_le_mFull hPSRL ℓ j) (mFull_le hPSRL ℓ j)
  exact htower.symm.trans ((condExp_congr_ae hmd).trans (EventuallyEq.of_eq condExp_zero))

end

end FullStageBridge

/-! ### 3. Pessimism Vanishing -/

section PessimismVanishing

/-- Conditional vanishing of the episode-$\ell$ pessimism gap given $\mathcal{H}_\ell$. -/
theorem pessimism_vanishing {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
    [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S} [SFinite ν]
    {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
    {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
    {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
    {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
    {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
    {a : Fin L → Fin H → Ω → A}
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) :
    P[fun ω ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
        expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) |
      augHist s a π Vhat ℓ.castSucc] =ᵐ[P] 0 := by
  obtain ⟨optPol, hopt_pol, hopt_meas⟩ := hPSRL.exists_optPol
  let g0 : (Fin H → EuclideanSpace ℝ (Fin d)) → ℝ := fun θ ↦
    ∫ s₀, linValFun ν φ (M_lin 0).reward θ (evalPol (optPol θ)) 0 s₀ ∂(M_lin 0).initDist
  let g : (Fin H → EuclideanSpace ℝ (Fin d)) → ℝ := fun θ ↦ max 0 (min (H : ℝ) (g0 θ))
  have hg0_sm : StronglyMeasurable g0 :=
    (measurable_linValFun_param ν φ hPSRL.measurable_φ (M_lin 0).reward
      (M_lin 0).measurable_reward evalPol hPSRL.measurable_evalPol
      measurable_id hopt_meas 0).stronglyMeasurable.integral_prod_right'
  have hg_meas : Measurable g :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable.comp hg0_sm.measurable
  have hg_bdd : ∀ θ, |g θ| ≤ (H : ℝ) := fun θ ↦ by
    have h0 : 0 ≤ g θ := le_max_left _ _
    have hH : g θ ≤ (H : ℝ) := max_le (Nat.cast_nonneg H) (min_le_left _ _)
    rw [abs_of_nonneg h0]
    exact hH
  have hopt_star : ∀ ω, optExpectedVal (M_lin (fun h ↦ θStar h ω)) = g (fun h ↦ θStar h ω) := by
    intro ω
    have h1 : optExpectedVal (M_lin (fun h ↦ θStar h ω)) =
        expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (optPol (fun h ↦ θStar h ω))) :=
      optExpectedVal_eq_of_isOptimalPolicy _ (hopt_pol _)
    have h2 : expectedVal (M_lin (fun h ↦ θStar h ω)) (evalPol (optPol (fun h ↦ θStar h ω))) =
        g0 (fun h ↦ θStar h ω) := by
      rw [expectedVal_def, hPSRL.initDist_eq _ 0]
      refine integral_congr_ae (Eventually.of_forall fun s₀ ↦ ?_)
      exact valFun_eq_linValFun ν φ (M_lin 0).reward _ _ (hPSRL.isLinearMixtureKernel_θStar ω)
        (hPSRL.reward_eq _ 0) _ 0 s₀
    have hmem := expectedVal_mem_Icc (M_lin (fun h ↦ θStar h ω))
      (evalPol (optPol (fun h ↦ θStar h ω)))
    rw [h1, h2]
    dsimp only [g]
    rw [min_eq_right (h2 ▸ hmem.2), max_eq_right (h2 ▸ hmem.1)]
  have hopt_hat : ∀ ω,
      expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) = g (fun h ↦ θHat ℓ h ω) := by
    intro ω
    have h1 : expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω)) =
        optExpectedVal (M_lin (fun h ↦ θHat ℓ h ω)) :=
      (optExpectedVal_eq_of_isOptimalPolicy _ (hPSRL.isOptimalPolicy_π ℓ ω)).symm
    have h2 : optExpectedVal (M_lin (fun h ↦ θHat ℓ h ω)) =
        expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (optPol (fun h ↦ θHat ℓ h ω))) :=
      optExpectedVal_eq_of_isOptimalPolicy _ (hopt_pol _)
    have h3 : expectedVal (M_lin (fun h ↦ θHat ℓ h ω))
        (evalPol (optPol (fun h ↦ θHat ℓ h ω))) = g0 (fun h ↦ θHat ℓ h ω) := by
      rw [expectedVal_def, hPSRL.initDist_eq _ 0]
      refine integral_congr_ae (Eventually.of_forall fun s₀ ↦ ?_)
      exact valFun_eq_linValFun ν φ (M_lin 0).reward _ _ (hPSRL.isLinearMixtureKernel_θHat ℓ ω)
        (hPSRL.reward_eq _ 0) _ 0 s₀
    have hmem := expectedVal_mem_Icc (M_lin (fun h ↦ θHat ℓ h ω))
      (evalPol (optPol (fun h ↦ θHat ℓ h ω)))
    rw [h1, h2, h3]
    dsimp only [g]
    rw [min_eq_right (h3 ▸ hmem.2), max_eq_right (h3 ▸ hmem.1)]
  have hH := measurable_augHistMap hPSRL ℓ.castSucc
  have hΘStar : Measurable (fun ω h ↦ θStar h ω) := measurable_pi_iff.mpr hPSRL.measurable_θStar
  have hΘHat : Measurable (fun ω h ↦ θHat ℓ h ω) := measurable_pi_iff.mpr (hPSRL.measurable_θHat ℓ)
  have hint_star : Integrable (fun ω ↦ g (fun h ↦ θStar h ω)) P :=
    Integrable.mono' (integrable_const (H : ℝ)) (hg_meas.comp hΘStar).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hg_bdd _)
  have hint_hat : Integrable (fun ω ↦ g (fun h ↦ θHat ℓ h ω)) P :=
    Integrable.mono' (integrable_const (H : ℝ)) (hg_meas.comp hΘHat).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hg_bdd _)
  have hce_star := condExp_ae_eq_integral_condDistrib (μ := P) hH hΘStar.aemeasurable
    hg_meas.stronglyMeasurable hint_star
  have hce_hat := condExp_ae_eq_integral_condDistrib (μ := P) hH hΘHat.aemeasurable
    hg_meas.stronglyMeasurable hint_hat
  have hcd := ae_of_ae_map hH.aemeasurable (condDistrib_θHat_eq_θStar_augHist hPSRL ℓ)
  have hce_eq : P[fun ω ↦ g (fun h ↦ θStar h ω) | augHist s a π Vhat ℓ.castSucc] =ᵐ[P]
      P[fun ω ↦ g (fun h ↦ θHat ℓ h ω) | augHist s a π Vhat ℓ.castSucc] := by
    rw [augHist_def]
    filter_upwards [hce_star, hce_hat, hcd] with ω h1 h2 h3
    rw [h1, h2, h3]
  have heq_fn : (fun ω ↦ optExpectedVal (M_lin (fun h ↦ θStar h ω)) -
      expectedVal (M_lin (fun h ↦ θHat ℓ h ω)) (evalPol (π ℓ ω))) =
      (fun ω ↦ g (fun h ↦ θStar h ω)) - (fun ω ↦ g (fun h ↦ θHat ℓ h ω)) := by
    ext ω; rw [hopt_star, hopt_hat]; rfl
  rw [heq_fn]
  filter_upwards [condExp_sub hint_star hint_hat (augHist s a π Vhat ℓ.castSucc), hce_eq]
    with ω hsub heq
  rw [Pi.zero_apply, hsub, Pi.sub_apply, heq, sub_self]

end PessimismVanishing

/-! ### 4. History-Conditioned Estimation Error Decompositions -/

section ErrorDecompositions

variable {S A Ω 𝒰 Pol 𝒱 : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒰]
  [MeasurableSpace Pol] [MeasurableSpace 𝒱] {L H d : ℕ} {ν : Measure S}
  {φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)}
  {M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H}
  {evalPol : Pol → DetPolicy S A H} {evalVal : 𝒱 → S → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d)} {U : Fin L → Ω → 𝒰}
  {θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d)} {π : Fin L → Ω → Pol}
  {Vhat : Fin L → Fin (H + 2) → Ω → 𝒱} {s : Fin L → Fin (H + 1) → Ω → S}
  {a : Fin L → Fin H → Ω → A}

private lemma measurable_estErr_mFull
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) (k : ℕ) :
    Measurable[(mFull θStar s a U Vhat ℓ j).prod inferInstance]
      (Function.uncurry (fun ω y ↦ estErr M_lin evalPol θStar θHat π ℓ k ω y)) := by
  have hπ : Measurable[mFull θStar s a U Vhat ℓ j] (π ℓ) :=
    (measurable_pi_stageHist s a π Vhat ℓ j.castSucc).mono (stageHist_le_mFull hPSRL ℓ j) le_rfl
  have hθHat : Measurable[mFull θStar s a U Vhat ℓ j] (fun ω r ↦ θHat ℓ r ω) :=
    measurable_of_comap_le_m (all_θHat_le_mFull hPSRL ℓ j)
  have hθStar : Measurable[mFull θStar s a U Vhat ℓ j] (fun ω r ↦ θStar r ω) :=
    measurable_of_comap_le_m (all_θStar_le_mFull ℓ j)
  have h1 := measurable_valFun_of_isLinearMixtureKernel ν φ hPSRL.measurable_φ M_lin
    hPSRL.reward_eq evalPol hPSRL.measurable_evalPol (mFull θStar s a U Vhat ℓ j)
    hθHat hπ (hPSRL.isLinearMixtureKernel_θHat ℓ) k
  have h2 := measurable_valFun_of_isLinearMixtureKernel ν φ hPSRL.measurable_φ M_lin
    hPSRL.reward_eq evalPol hPSRL.measurable_evalPol (mFull θStar s a U Vhat ℓ j)
    hθStar hπ hPSRL.isLinearMixtureKernel_θStar k
  exact measurable_sub_prod_m h1 h2

omit m₀ [StandardBorelSpace Ω] [MeasurableSpace Pol] in
/-- Uniform bound `|estErr ...| ≤ H` on estimation error. -/
lemma abs_estErr_le (ℓ : Fin L) (k : ℕ) (ω : Ω) (y : S) :
    |estErr M_lin evalPol θStar θHat π ℓ k ω y| ≤ (H : ℝ) := by
  rw [estErr_def, virtualVal_def]
  have h1 := valFun_mem_Icc (M_lin (fun r ↦ θHat ℓ r ω)) (evalPol (π ℓ ω)) k y
  have h2 := valFun_mem_Icc (M_lin (fun r ↦ θStar r ω)) (evalPol (π ℓ ω)) k y
  exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩

/-- Integrability of stage estimation error along the trajectory. -/
lemma integrable_estErr_stage
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (k : ℕ) (k' : Fin (H + 1)) :
    Integrable (fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ k ω (s ℓ k' ω)) P := by
  have hθHat : Measurable (fun ω r ↦ θHat ℓ r ω) := measurable_pi_iff.mpr (hPSRL.measurable_θHat ℓ)
  have hθStar : Measurable (fun ω r ↦ θStar r ω) := measurable_pi_iff.mpr hPSRL.measurable_θStar
  have h1 := measurable_valFun_of_isLinearMixtureKernel ν φ hPSRL.measurable_φ M_lin
    hPSRL.reward_eq evalPol hPSRL.measurable_evalPol m₀ hθHat (hPSRL.measurable_π ℓ)
    (hPSRL.isLinearMixtureKernel_θHat ℓ) k
  have h2 := measurable_valFun_of_isLinearMixtureKernel ν φ hPSRL.measurable_φ M_lin
    hPSRL.reward_eq evalPol hPSRL.measurable_evalPol m₀ hθStar (hPSRL.measurable_π ℓ)
    (hPSRL.isLinearMixtureKernel_θStar) k
  exact Integrable.mono' (integrable_const (H : ℝ))
    ((h1.sub h2).comp (measurable_id.prodMk (hPSRL.measurable_s ℓ k'))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ abs_estErr_le ℓ k ω (s ℓ k' ω))

/-- Value-targeted linear transition identity for `kernelOp` difference along the trajectory. -/
lemma kernelOp_diff_eq_inner_valueCorFeatHist
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) (ω : Ω) :
    kernelOp (M_lin (fun k ↦ θHat ℓ k ω))
        (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j (s ℓ j.castSucc ω) (a ℓ j ω) -
      kernelOp (M_lin (fun k ↦ θStar k ω))
        (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j (s ℓ j.castSucc ω) (a ℓ j ω) =
      ⟪θHat ℓ j ω - θStar j ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫ := by
  have hV_eq : (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) =
      valFun (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω)) j.castSucc.succ.1 :=
    funext fun y ↦ hPSRL.evalVal_Vhat_eq ℓ j.castSucc.succ ω y
  have hV_meas : Measurable (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) := by
    rw [hV_eq]; exact measurable_valFun _ _ _
  have hV_bdd : ∃ C : ℝ, ∀ y, |evalVal (Vhat ℓ j.castSucc.succ ω) y| ≤ C := by
    refine ⟨(H : ℝ), fun y ↦ ?_⟩
    rw [hPSRL.evalVal_Vhat_eq ℓ j.castSucc.succ ω y]
    have hy := valFun_mem_Icc (M_lin (fun k ↦ θHat ℓ k ω)) (evalPol (π ℓ ω)) j.castSucc.succ.1 y
    rw [abs_of_nonneg hy.1]
    exact hy.2
  rw [kernelOp_apply, kernelOp_apply,
    hPSRL.isLinearMixtureKernel_θHat ℓ ω j (s ℓ j.castSucc ω) (a ℓ j ω) _ hV_meas hV_bdd,
    hPSRL.isLinearMixtureKernel_θStar ω j (s ℓ j.castSucc ω) (a ℓ j ω) _ hV_meas hV_bdd,
    valueCorFeatHist_def, inner_sub_left]

/-- Integrability of the one-step value-targeted kernel difference along the trajectory. -/
lemma integrable_kernelOp_err
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (j : Fin H) :
    Integrable (fun ω ↦
      kernelOp (M_lin (fun k ↦ θHat ℓ k ω))
        (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j (s ℓ j.castSucc ω) (a ℓ j ω) -
      kernelOp (M_lin (fun k ↦ θStar k ω))
        (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j (s ℓ j.castSucc ω) (a ℓ j ω)) P := by
  have heq : (fun ω ↦
      kernelOp (M_lin (fun k ↦ θHat ℓ k ω))
        (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j (s ℓ j.castSucc ω) (a ℓ j ω) -
      kernelOp (M_lin (fun k ↦ θStar k ω))
        (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j (s ℓ j.castSucc ω) (a ℓ j ω)) =
      fun ω ↦ ⟪θHat ℓ j ω - θStar j ω,
        valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫ :=
    funext (kernelOp_diff_eq_inner_valueCorFeatHist hPSRL ℓ j)
  rw [heq]
  have hX_meas : Measurable (valueCorFeatHist ν φ evalVal Vhat s a ℓ j) :=
    measurable_valueCorFeat_param ν φ hPSRL.measurable_φ j
      (hPSRL.measurable_s ℓ j.castSucc) (hPSRL.measurable_a ℓ j)
      (hPSRL.measurable_evalVal.comp
        (((hPSRL.measurable_Vhat ℓ j.castSucc.succ).comp measurable_fst).prodMk measurable_snd))
  have hmeas : Measurable (fun ω ↦
      ⟪θHat ℓ j ω - θStar j ω, valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω⟫) :=
    (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
      (((hPSRL.measurable_θHat ℓ j).sub (hPSRL.measurable_θStar j)).prodMk hX_meas)
  refine Integrable.mono' (integrable_const (H : ℝ)) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, ← kernelOp_diff_eq_inner_valueCorFeatHist hPSRL ℓ j ω]
  exact abs_kernelOp_sub_kernelOp_le (M_lin (fun k ↦ θStar k ω)) (M_lin (fun k ↦ θHat ℓ k ω))
    j (s ℓ j.castSucc ω) (a ℓ j ω) fun y ↦ by
      rw [hPSRL.evalVal_Vhat_eq ℓ j.castSucc.succ ω y]
      exact valFun_mem_Icc _ _ _ y

private lemma condExp_sumTail_step
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    (ℓ : Fin L) (j : Fin H) (err : Fin H → Ω → ℝ) :
    P[err j | stageHist s a π Vhat ℓ j.castSucc] +
      P[P[fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1),
          P[err r | stageHist s a π Vhat ℓ r.castSucc] ω | stageHist s a π Vhat ℓ j.succ] |
        stageHist s a π Vhat ℓ j.castSucc] =ᵐ[P]
    P[fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1),
        P[err r | stageHist s a π Vhat ℓ r.castSucc] ω |
      stageHist s a π Vhat ℓ j.castSucc] := by
  have htail_eq :
      Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1) =
        insert j (Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hj_notMem : j ∉ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1) := by simp
  have hsum_split :
      (fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 ≤ r.1),
        P[err r | stageHist s a π Vhat ℓ r.castSucc] ω) =
      P[err j | stageHist s a π Vhat ℓ j.castSucc] +
      fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1),
        P[err r | stageHist s a π Vhat ℓ r.castSucc] ω := by
    ext ω; rw [htail_eq, Finset.sum_insert hj_notMem]; rfl
  have hce_j_self :
      P[P[err j | stageHist s a π Vhat ℓ j.castSucc] | stageHist s a π Vhat ℓ j.castSucc] =
        P[err j | stageHist s a π Vhat ℓ j.castSucc] :=
    condExp_of_stronglyMeasurable (hPSRL.stageHist_le ℓ j.castSucc)
      stronglyMeasurable_condExp integrable_condExp
  have hce_tail_tower :=
    condExp_condExp_of_le (μ := P)
      (f := fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1),
        P[err r | stageHist s a π Vhat ℓ r.castSucc] ω)
      (stageHist_mono s a π Vhat ℓ (Fin.castSucc_le_succ j)) (hPSRL.stageHist_le ℓ j.succ)
  have hint_tail : Integrable (fun ω ↦
      ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ j.1 + 1 ≤ r.1),
        P[err r | stageHist s a π Vhat ℓ r.castSucc] ω) P :=
    integrable_finsetSum _ fun _ _ ↦ integrable_condExp
  have hce_tail_add := condExp_add (integrable_condExp (μ := P)
      (m := stageHist s a π Vhat ℓ j.castSucc) (f := err j))
    hint_tail (stageHist s a π Vhat ℓ j.castSucc)
  rw [hsum_split]
  filter_upwards [hce_tail_tower, hce_tail_add] with ω htw hta
  simp only [Pi.add_apply] at hta ⊢
  rw [hta, hce_j_self, htw]

private lemma filter_ge_eq_Ici {H : ℕ} (h : Fin H) :
    Finset.univ.filter (fun j : Fin H ↦ h.1 ≤ j.1) = Finset.Ici h := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici,
    Fin.le_iff_val_le_val]

/-- History-conditioned estimation error decomposition (, signed).
-/
theorem condExp_estErr_decomp
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (h : Fin H) :
    P[fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω) |
        stageHist s a π Vhat ℓ h.castSucc] =ᵐ[P]
      P[fun ω ↦ ∑ j ∈ Finset.Ici h,
          P[fun ω' ↦
              kernelOp (M_lin (fun k ↦ θHat ℓ k ω'))
                (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω') y) j
                (s ℓ j.castSucc ω') (a ℓ j ω') -
              kernelOp (M_lin (fun k ↦ θStar k ω'))
                (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω') y) j
                (s ℓ j.castSucc ω') (a ℓ j ω') |
            stageHist s a π Vhat ℓ j.castSucc] ω |
        stageHist s a π Vhat ℓ h.castSucc] := by
  let err : Fin H → Ω → ℝ := fun j ω ↦
    kernelOp (M_lin (fun k ↦ θHat ℓ k ω)) (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j
      (s ℓ j.castSucc ω) (a ℓ j ω) -
    kernelOp (M_lin (fun k ↦ θStar k ω)) (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j
      (s ℓ j.castSucc ω) (a ℓ j ω)
  have herr_int : ∀ j, Integrable (err j) P := integrable_kernelOp_err hPSRL ℓ
  have hback : ∀ (n : ℕ) (k : Fin (H + 1)), H - k.1 = n →
      P[fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ k.1 ω (s ℓ k ω) |
          stageHist s a π Vhat ℓ k] =ᵐ[P]
        P[fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ k.1 ≤ r.1),
            P[err r | stageHist s a π Vhat ℓ r.castSucc] ω |
          stageHist s a π Vhat ℓ k] := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hkH : k.1 = H := by omega
      have heq0 : (fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ k.1 ω (s ℓ k ω)) = 0 := by
        ext ω; simp [hkH, estErr_def, virtualVal_def, valFun_horizon]
      have hfil : Finset.univ.filter (fun r : Fin H ↦ k.1 ≤ r.1) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; omega
      have hsum0 : (fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ k.1 ≤ r.1),
          P[err r | stageHist s a π Vhat ℓ r.castSucc] ω) = 0 := by
        rw [hfil]; ext ω; simp
      rw [heq0, hsum0]
    | succ n ih =>
      intro k hk
      have hk_lt : k.1 < H := by omega
      let j : Fin H := ⟨k.1, hk_lt⟩
      have hk_eq : k = j.castSucc := Fin.ext rfl
      have ih' := ih j.succ (by simp [j]; omega)
      simp only [Fin.val_succ] at ih'
      let F : Ω → S → ℝ := fun ω y ↦ estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω y
      have hF_meas := measurable_estErr_mFull hPSRL ℓ j (j.1 + 1)
      have hF_bdd : ∃ C : ℝ, ∀ ω y, |F ω y| ≤ C := ⟨(H : ℝ), abs_estErr_le ℓ (j.1 + 1)⟩
      have hmd := condExp_martingaleDiff_stageHist hPSRL ℓ j hF_meas hF_bdd
      let md : Ω → ℝ := fun ω ↦ (∫ y, F ω y ∂((M_lin (fun r ↦ θStar r ω)).transition j
        (s ℓ j.castSucc ω) (a ℓ j ω))) - F ω (s ℓ j.succ ω)
      have hdecomp : (fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ j.1 ω (s ℓ j.castSucc ω)) =
          err j + (fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω (s ℓ j.succ ω)) +
            md := by
        ext ω
        simp only [Pi.add_apply, err, md, F, estErr_def, virtualVal_def]
        have heqV : (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) =
            valFun (M_lin (fun r ↦ θHat ℓ r ω)) (evalPol (π ℓ ω)) (j.1 + 1) :=
          funext fun y ↦ hPSRL.evalVal_Vhat_eq ℓ j.castSucc.succ ω y
        have he := estimation_error_decomposition
          (M_lin (fun r ↦ θStar r ω)) (M_lin (fun r ↦ θHat ℓ r ω)) (evalPol (π ℓ ω))
          (hPSRL.reward_eq _ _) j (s ℓ j.castSucc ω) (s ℓ j.succ ω)
        rw [← hPSRL.a_eq ℓ j ω] at he
        simpa only [heqV, kernelOp_apply] using he
      have hint_Δ1 := integrable_estErr_stage hPSRL ℓ (j.1 + 1) j.succ
      have hint_md : Integrable md P :=
        (integrable_kernel_sub_eval_mFull hPSRL ℓ j hF_meas hF_bdd).1.sub
          (integrable_kernel_sub_eval_mFull hPSRL ℓ j hF_meas hF_bdd).2.1
      have htower_Δ1 := (condExp_condExp_of_le (μ := P)
        (f := fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω (s ℓ j.succ ω))
        (stageHist_mono s a π Vhat ℓ (Fin.castSucc_le_succ j)) (hPSRL.stageHist_le ℓ j.succ)).symm
      rw [hk_eq]
      change P[fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ j.1 ω (s ℓ j.castSucc ω) |
          stageHist s a π Vhat ℓ j.castSucc] =ᵐ[P] _
      rw [hdecomp]
      filter_upwards [condExp_add ((herr_int j).add hint_Δ1) hint_md
          (stageHist s a π Vhat ℓ j.castSucc),
        condExp_add (herr_int j) hint_Δ1 (stageHist s a π Vhat ℓ j.castSucc),
        hmd, htower_Δ1,
        condExp_congr_ae (m := stageHist s a π Vhat ℓ j.castSucc) ih',
        condExp_sumTail_step hPSRL ℓ j err] with ω hs hs1 h0 htw1 hih hstep
      change P[(err j + fun ω' ↦ estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω'
          (s ℓ j.succ ω')) + md | stageHist s a π Vhat ℓ j.castSucc] ω =
        (P[err j + fun ω' ↦ estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω'
          (s ℓ j.succ ω') | stageHist s a π Vhat ℓ j.castSucc] +
          P[md | stageHist s a π Vhat ℓ j.castSucc]) ω at hs
      change P[md | stageHist s a π Vhat ℓ j.castSucc] ω = 0 at h0
      rw [hs, Pi.add_apply, hs1, Pi.add_apply, h0, add_zero, htw1, hih]
      exact hstep
  simpa only [Fin.val_castSucc, filter_ge_eq_Ici h] using hback (H - h.1) h.castSucc rfl

/-- History-conditioned absolute estimation error decomposition
(, absolute value). -/
theorem condExp_abs_estErr_decomp
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (h : Fin H) :
    P[fun ω ↦ |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| |
        stageHist s a π Vhat ℓ h.castSucc] ≤ᵐ[P]
      P[fun ω ↦ ∑ j ∈ Finset.Ici h,
          P[fun ω' ↦
              |kernelOp (M_lin (fun k ↦ θHat ℓ k ω'))
                (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω') y) j
                (s ℓ j.castSucc ω') (a ℓ j ω') -
              kernelOp (M_lin (fun k ↦ θStar k ω'))
                (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω') y) j
                (s ℓ j.castSucc ω') (a ℓ j ω')| |
            stageHist s a π Vhat ℓ j.castSucc] ω |
        stageHist s a π Vhat ℓ h.castSucc] := by
  let err : Fin H → Ω → ℝ := fun j ω ↦
    |kernelOp (M_lin (fun k ↦ θHat ℓ k ω)) (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j
      (s ℓ j.castSucc ω) (a ℓ j ω) -
    kernelOp (M_lin (fun k ↦ θStar k ω)) (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) j
      (s ℓ j.castSucc ω) (a ℓ j ω)|
  have herr_int : ∀ j, Integrable (err j) P := fun j ↦ (integrable_kernelOp_err hPSRL ℓ j).abs
  have hback : ∀ (n : ℕ) (k : Fin (H + 1)), H - k.1 = n →
      P[fun ω ↦ |estErr M_lin evalPol θStar θHat π ℓ k.1 ω (s ℓ k ω)| |
          stageHist s a π Vhat ℓ k] ≤ᵐ[P]
        P[fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ k.1 ≤ r.1),
            P[err r | stageHist s a π Vhat ℓ r.castSucc] ω |
          stageHist s a π Vhat ℓ k] := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hkH : k.1 = H := by omega
      have heq0 : (fun ω ↦ |estErr M_lin evalPol θStar θHat π ℓ k.1 ω (s ℓ k ω)|) = 0 := by
        ext ω; simp [hkH, estErr_def, virtualVal_def, valFun_horizon]
      have hfil : Finset.univ.filter (fun r : Fin H ↦ k.1 ≤ r.1) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; omega
      have hsum0 : (fun ω ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin H ↦ k.1 ≤ r.1),
          P[err r | stageHist s a π Vhat ℓ r.castSucc] ω) = 0 := by
        rw [hfil]; ext ω; simp
      rw [heq0, hsum0]
    | succ n ih =>
      intro k hk
      have hk_lt : k.1 < H := by omega
      let j : Fin H := ⟨k.1, hk_lt⟩
      have hk_eq : k = j.castSucc := Fin.ext rfl
      have ih' := ih j.succ (by simp [j]; omega)
      simp only [Fin.val_succ] at ih'
      let F : Ω → S → ℝ := fun ω y ↦ |estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω y|
      have hF_meas : Measurable[(mFull θStar s a U Vhat ℓ j).prod inferInstance]
          (Function.uncurry F) :=
        @Measurable.comp (Ω × S) ℝ ℝ ((mFull θStar s a U Vhat ℓ j).prod inferInstance) _ _ _ _
          continuous_abs.measurable (measurable_estErr_mFull hPSRL ℓ j (j.1 + 1))
      have hF_bdd : ∃ C : ℝ, ∀ ω y, |F ω y| ≤ C := ⟨(H : ℝ), fun ω y ↦ by
        dsimp only [F]; rw [abs_abs]; exact abs_estErr_le ℓ (j.1 + 1) ω y⟩
      have hmd := condExp_martingaleDiff_stageHist hPSRL ℓ j hF_meas hF_bdd
      let md : Ω → ℝ := fun ω ↦ (∫ y, F ω y ∂((M_lin (fun r ↦ θStar r ω)).transition j
        (s ℓ j.castSucc ω) (a ℓ j ω))) - F ω (s ℓ j.succ ω)
      have hle_pt : (fun ω ↦ |estErr M_lin evalPol θStar θHat π ℓ j.1 ω (s ℓ j.castSucc ω)|) ≤
          err j + (fun ω ↦ |estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω (s ℓ j.succ ω)|) +
            md := by
        intro ω
        simp only [Pi.add_apply, err, md, F, estErr_def, virtualVal_def]
        have heqV : (fun y ↦ evalVal (Vhat ℓ j.castSucc.succ ω) y) =
            valFun (M_lin (fun r ↦ θHat ℓ r ω)) (evalPol (π ℓ ω)) (j.1 + 1) :=
          funext fun y ↦ hPSRL.evalVal_Vhat_eq ℓ j.castSucc.succ ω y
        have he := abs_estimation_error_decomposition
          (M_lin (fun r ↦ θStar r ω)) (M_lin (fun r ↦ θHat ℓ r ω)) (evalPol (π ℓ ω))
          (hPSRL.reward_eq _ _) j (s ℓ j.castSucc ω) (s ℓ j.succ ω)
        rw [← hPSRL.a_eq ℓ j ω] at he
        simpa only [heqV, kernelOp_apply] using he
      have hint_Δ1 := (integrable_estErr_stage hPSRL ℓ (j.1 + 1) j.succ).abs
      have hint_md : Integrable md P :=
        (integrable_kernel_sub_eval_mFull hPSRL ℓ j hF_meas hF_bdd).1.sub
          (integrable_kernel_sub_eval_mFull hPSRL ℓ j hF_meas hF_bdd).2.1
      have hmono := condExp_mono (m := stageHist s a π Vhat ℓ j.castSucc)
        (integrable_estErr_stage hPSRL ℓ j.1 j.castSucc).abs
        (((herr_int j).add hint_Δ1).add hint_md) (Eventually.of_forall hle_pt)
      have htower_Δ1 := (condExp_condExp_of_le (μ := P)
        (f := fun ω ↦ |estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω (s ℓ j.succ ω)|)
        (stageHist_mono s a π Vhat ℓ (Fin.castSucc_le_succ j)) (hPSRL.stageHist_le ℓ j.succ)).symm
      have hmono_ih := condExp_mono (m := stageHist s a π Vhat ℓ j.castSucc)
        integrable_condExp integrable_condExp ih'
      rw [hk_eq]
      change P[fun ω ↦ |estErr M_lin evalPol θStar θHat π ℓ j.1 ω (s ℓ j.castSucc ω)| |
          stageHist s a π Vhat ℓ j.castSucc] ≤ᵐ[P] _
      filter_upwards [hmono,
        condExp_add ((herr_int j).add hint_Δ1) hint_md (stageHist s a π Vhat ℓ j.castSucc),
        condExp_add (herr_int j) hint_Δ1 (stageHist s a π Vhat ℓ j.castSucc),
        hmd, htower_Δ1, hmono_ih,
        condExp_sumTail_step hPSRL ℓ j err] with ω hm hs hs1 h0 htw1 hih hstep
      change P[(err j + fun ω' ↦ |estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω'
          (s ℓ j.succ ω')|) + md | stageHist s a π Vhat ℓ j.castSucc] ω =
        (P[err j + fun ω' ↦ |estErr M_lin evalPol θStar θHat π ℓ (j.1 + 1) ω'
          (s ℓ j.succ ω')| | stageHist s a π Vhat ℓ j.castSucc] +
          P[md | stageHist s a π Vhat ℓ j.castSucc]) ω at hs
      change P[md | stageHist s a π Vhat ℓ j.castSucc] ω = 0 at h0
      rw [hs, Pi.add_apply, hs1, Pi.add_apply, h0, add_zero, htw1] at hm
      refine hm.trans ((add_le_add le_rfl hih).trans_eq ?_)
      simp only [Pi.add_apply, Fin.val_castSucc] at hstep ⊢
      exact hstep
  simpa only [Fin.val_castSucc, filter_ge_eq_Ici h] using hback (H - h.1) h.castSucc rfl

/-- History-conditioned linear error decomposition. -/
theorem condExp_estErr_linear_decomp
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (h : Fin H) :
    P[fun ω ↦ estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω) |
        stageHist s a π Vhat ℓ h.castSucc] =ᵐ[P]
      P[fun ω ↦ ∑ j ∈ Finset.Ici h,
          P[fun ω' ↦ ⟪θHat ℓ j ω' - θStar j ω', valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω'⟫ |
            stageHist s a π Vhat ℓ j.castSucc] ω |
        stageHist s a π Vhat ℓ h.castSucc] := by
  simpa only [kernelOp_diff_eq_inner_valueCorFeatHist hPSRL ℓ] using
    condExp_estErr_decomp hPSRL ℓ h

/-- History-conditioned absolute linear error decomposition. -/
theorem condExp_abs_estErr_linear_decomp
    (hPSRL : IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a)
    [SFinite ν] (ℓ : Fin L) (h : Fin H) :
    P[fun ω ↦ |estErr M_lin evalPol θStar θHat π ℓ h.1 ω (s ℓ h.castSucc ω)| |
        stageHist s a π Vhat ℓ h.castSucc] ≤ᵐ[P]
      P[fun ω ↦ ∑ j ∈ Finset.Ici h,
          P[fun ω' ↦ |⟪θHat ℓ j ω' - θStar j ω', valueCorFeatHist ν φ evalVal Vhat s a ℓ j ω'⟫| |
            stageHist s a π Vhat ℓ j.castSucc] ω |
        stageHist s a π Vhat ℓ h.castSucc] := by
  simpa only [kernelOp_diff_eq_inner_valueCorFeatHist hPSRL ℓ] using
    condExp_abs_estErr_decomp hPSRL ℓ h

end ErrorDecompositions

end Papers.arxiv_2403_11175

end
end
