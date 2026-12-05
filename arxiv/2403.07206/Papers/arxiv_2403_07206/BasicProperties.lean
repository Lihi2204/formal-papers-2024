module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todor D. Todorov, "Non-Standard Version of
   Egorov Algebra of Generalized Functions", arXiv:2403.07206, https://arxiv.org/abs/2403.07206,
   DOI: https://doi.org/10.1007/978-3-031-48579-4-21. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07206.EgorovAlgebra
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Section 3, Theorem 3.2: Basic Properties of $\widehat{{}^*\mathcal{E}}(\Omega)$

This module formalizes Section 3, Theorem 3.2 ("Basic Properties of
$\widehat{{}^*\mathcal{E}}(\Omega)$", items
(i)–(iv)) of Todor D. Todorov, *Non-Standard Version of Egorov Algebra of Generalized Functions*
(`arXiv:2403.07206v1`).

## Main declarations

- `Papers.arxiv_2403_07206.egorovPartialDeriv_mul`,
  `Papers.arxiv_2403_07206.egorovPartialDeriv_comm`,
  `Papers.arxiv_2403_07206.egorovEquivNearstandardRestriction`: Theorem 3.2(i) —
  $\widehat{{}^*\mathcal{E}}(\Omega)$ is a differential algebra over ${}^*\mathbb{C}$, and
  $f + \mathcal{N}(\Omega) \mapsto f\upharpoonright\mu(\Omega)$ is a differential algebra
  isomorphism onto $\{f\upharpoonright\mu(\Omega) : f \in {}^*\mathcal{E}(\Omega)\}$.
- `Papers.arxiv_2403_07206.egorov_grad_eq_zero_iff_mem_range_algebraMap`,
  `Papers.arxiv_2403_07206.egorov_zero_grad_set_eq_range_algebraMap`: Theorem 3.2(ii) —
  ${}^*\mathbb{C} = \{\widehat{f} \in \widehat{{}^*\mathcal{E}}(\Omega) : \nabla\widehat{f} = 0\}$
  for every connected open subset $\Omega \subseteq \mathbb{R}^d$.
- `Papers.arxiv_2403_07206.egorovRestrict_id`,
  `Papers.arxiv_2403_07206.egorovRestrict_comp`,
  `Papers.arxiv_2403_07206.egorovRestrict_egorovPartialDeriv`,
  `Papers.arxiv_2403_07206.egorov_eq_of_openCover`,
  `Papers.arxiv_2403_07206.egorov_existsUnique_gluing`: Theorem 3.2(iii) —
  $\{\widehat{{}^*\mathcal{E}}(\Omega)\}_{\Omega \in \mathcal{T}^d}$ is a sheaf of differential
  algebras on $\mathbb{R}^d$.
- `Papers.arxiv_2403_07206.sigmaEmbedding_injective`,
  `Papers.arxiv_2403_07206.egorovPartialDeriv_sigmaEmbedding`,
  `Papers.arxiv_2403_07206.sigmaEquivRange`,
  `Papers.arxiv_2403_07206.egorovIntegral_sigmaEmbedding`,
  `Papers.arxiv_2403_07206.egorovRestrict_sigmaEmbedding`,
  `Papers.arxiv_2403_07206.mem_range_sigmaEmbedding_of_openCover`: Theorem 3.2(iv) —
  $\sigma[\mathcal{E}(\Omega)]$ is a differential $\mathbb{C}$-subalgebra of
  $\widehat{{}^*\mathcal{E}}(\Omega)$ isomorphic to $\mathcal{E}(\Omega)$, preserves Lebesgue
  integrals on measurable sets with compact closure in $\Omega$, and forms a subsheaf of
  $\{\widehat{{}^*\mathcal{E}}(\Omega)\}_{\Omega \in \mathcal{T}^d}$.
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Manifold Papers.arxiv_2403_07206

universe u

variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Theorem 3.2(i): Differential Algebra Structure and Isomorphism onto Restrictions -/

theorem starSmoothPartialDeriv_mul {Ω : Opens (EucSpace d)} (j : Fin d)
    (f g : StarSmoothMap U Ω) :
    starSmoothPartialDeriv U j (f * g) =
      starSmoothPartialDeriv U j f * g + f * starSmoothPartialDeriv U j g := by
  induction f using Filter.Germ.inductionOn with | h f =>
    induction g using Filter.Germ.inductionOn with | h g =>
      rw [← Filter.Germ.coe_mul, starSmoothPartialDeriv_coe, starSmoothPartialDeriv_coe,
        starSmoothPartialDeriv_coe, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul,
        ← Filter.Germ.coe_add]
      congr 1; funext i; exact smoothPartialDeriv_mul j (f i) (g i)

theorem starSmoothPartialDeriv_comm {Ω : Opens (EucSpace d)} (i j : Fin d)
    (f : StarSmoothMap U Ω) :
    starSmoothPartialDeriv U i (starSmoothPartialDeriv U j f) =
      starSmoothPartialDeriv U j (starSmoothPartialDeriv U i f) := by
  induction f using Filter.Germ.inductionOn with | h f =>
    rw [starSmoothPartialDeriv_coe, starSmoothPartialDeriv_coe,
      starSmoothPartialDeriv_coe, starSmoothPartialDeriv_coe]
    congr 1; funext k; exact smoothPartialDeriv_comm i j (f k)

@[simp]
theorem starSmoothPartialDeriv_algebraMap {Ω : Opens (EucSpace d)} (j : Fin d)
    (c : StarComplex U) :
    starSmoothPartialDeriv U j (algebraMap (StarComplex U) (StarSmoothMap U Ω) c) = 0 := by
  induction c using Filter.Germ.inductionOn with | h c =>
    rw [algebraMap_starComplex_starSmoothMap_coe, starSmoothPartialDeriv_coe,
      ← Filter.Germ.coe_zero]
    congr 1; funext i; exact smoothPartialDeriv_algebraMap j (c i)

@[simp]
theorem starSmoothMultiDeriv_zero {Ω : Opens (EucSpace d)} :
    starSmoothMultiDeriv U (Ω := Ω) (0 : Fin d → ℕ) = LinearMap.id := by
  ext f; induction f using Filter.Germ.inductionOn with | h f =>
    rw [starSmoothMultiDeriv_coe, LinearMap.id_apply]
    congr 1; funext i; exact smoothMultiDeriv_zero_apply (f i)

theorem starSmoothMultiDeriv_add {Ω : Opens (EucSpace d)} (α β : Fin d → ℕ) :
    starSmoothMultiDeriv U (Ω := Ω) (α + β) =
      (starSmoothMultiDeriv U (Ω := Ω) α).comp (starSmoothMultiDeriv U (Ω := Ω) β) := by
  ext f; induction f using Filter.Germ.inductionOn with | h f =>
    rw [starSmoothMultiDeriv_coe, LinearMap.comp_apply, starSmoothMultiDeriv_coe,
      starSmoothMultiDeriv_coe]
    congr 1; funext i; exact smoothMultiDeriv_add_apply α β (f i)

/-- Theorem 3.2(i), Leibniz rule: $\partial_j(\widehat{f}\widehat{g}) =
(\partial_j \widehat{f})\widehat{g} + \widehat{f}(\partial_j \widehat{g})$ in
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem egorovPartialDeriv_mul {Ω : Opens (EucSpace d)} (j : Fin d)
    (f g : EgorovAlgebra U Ω) :
    egorovPartialDeriv U j (f * g) =
      egorovPartialDeriv U j f * g + f * egorovPartialDeriv U j g := by
  rcases mkEgorov_surjective U Ω f with ⟨f, rfl⟩
  rcases mkEgorov_surjective U Ω g with ⟨g, rfl⟩
  rw [← map_mul, egorovPartialDeriv_mk, starSmoothPartialDeriv_mul, map_add, map_mul, map_mul,
    egorovPartialDeriv_mk, egorovPartialDeriv_mk]

/-- Theorem 3.2(i), commutativity of partial derivatives:
$\partial_i(\partial_j \widehat{f}) = \partial_j(\partial_i \widehat{f})$ in
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
theorem egorovPartialDeriv_comm {Ω : Opens (EucSpace d)} (i j : Fin d)
    (f : EgorovAlgebra U Ω) :
    egorovPartialDeriv U i (egorovPartialDeriv U j f) =
      egorovPartialDeriv U j (egorovPartialDeriv U i f) := by
  rcases mkEgorov_surjective U Ω f with ⟨f, rfl⟩
  rw [egorovPartialDeriv_mk, egorovPartialDeriv_mk, starSmoothPartialDeriv_comm,
    ← egorovPartialDeriv_mk, ← egorovPartialDeriv_mk]

/-- Theorem 3.2(i), partial derivatives vanish on ${}^*\mathbb{C}$-constants:
$\partial_j c = 0$ for all $c \in {}^*\mathbb{C}$. -/
@[simp]
theorem egorovPartialDeriv_algebraMap {Ω : Opens (EucSpace d)} (j : Fin d)
    (c : StarComplex U) :
    egorovPartialDeriv U j (algebraMap (StarComplex U) (EgorovAlgebra U Ω) c) = 0 := by
  rw [← AlgHom.commutes (mkEgorov U Ω) c, egorovPartialDeriv_mk,
    starSmoothPartialDeriv_algebraMap, map_zero]

@[simp]
theorem egorovMultiDeriv_zero {Ω : Opens (EucSpace d)} :
    egorovMultiDeriv U (Ω := Ω) (0 : Fin d → ℕ) = LinearMap.id := by
  apply LinearMap.ext; intro f; rcases mkEgorov_surjective U Ω f with ⟨f, rfl⟩
  simp [egorovMultiDeriv_mk]

theorem egorovMultiDeriv_add {Ω : Opens (EucSpace d)} (α β : Fin d → ℕ) :
    egorovMultiDeriv U (Ω := Ω) (α + β) =
      (egorovMultiDeriv U (Ω := Ω) α).comp (egorovMultiDeriv U (Ω := Ω) β) := by
  apply LinearMap.ext; intro f; rcases mkEgorov_surjective U Ω f with ⟨f, rfl⟩
  simp [egorovMultiDeriv_mk, starSmoothMultiDeriv_add]

/-- The evaluation map $f + \mathcal{N}(\Omega) \mapsto f\upharpoonright\mu(\Omega)$ as a
${}^*\mathbb{C}$-algebra homomorphism from $\widehat{{}^*\mathcal{E}}(\Omega)$ to
$\mu(\Omega) \to {}^*\mathbb{C}$ (Theorem 3.2(i)). -/
def egorovEvalAlgHom (Ω : Opens (EucSpace d)) :
    EgorovAlgebra U Ω →ₐ[StarComplex U]
      (nearstandardSet U (Ω : Set (EucSpace d)) → StarComplex U) where
  toFun := egorovEval U
  map_one' := by ext ξ; exact egorovEval_one U ξ
  map_mul' f g := by ext ξ; exact egorovEval_mul U f g ξ
  map_zero' := by ext ξ; exact egorovEval_zero U ξ
  map_add' f g := by ext ξ; exact egorovEval_add U f g ξ
  commutes' c := by ext ξ; exact egorovEval_algebraMap U c ξ

@[simp]
theorem egorovEvalAlgHom_apply {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω)
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    egorovEvalAlgHom U Ω f ξ = egorovEval U f ξ := by rfl

theorem egorovEvalAlgHom_injective (Ω : Opens (EucSpace d)) :
    Function.Injective (egorovEvalAlgHom U Ω) :=
  fun _ _ hfg ↦ egorovAlgebra_ext U fun ξ ↦ congr_fun hfg ξ

/-- The ${}^*\mathbb{C}$-subalgebra
$\{f\upharpoonright\mu(\Omega) : f \in {}^*\mathcal{E}(\Omega)\}$
of functions $\mu(\Omega) \to {}^*\mathbb{C}$ (Theorem 3.2(i)). -/
def nearstandardRestrictionSubalgebra (Ω : Opens (EucSpace d)) :
    Subalgebra (StarComplex U) (nearstandardSet U (Ω : Set (EucSpace d)) → StarComplex U) :=
  (egorovEvalAlgHom U Ω).range

theorem nearstandardRestrictionSubalgebra_def (Ω : Opens (EucSpace d)) :
    nearstandardRestrictionSubalgebra U Ω = (egorovEvalAlgHom U Ω).range := by rfl

@[simp]
theorem mem_nearstandardRestrictionSubalgebra_iff {Ω : Opens (EucSpace d)}
    {g : nearstandardSet U (Ω : Set (EucSpace d)) → StarComplex U} :
    g ∈ nearstandardRestrictionSubalgebra U Ω ↔
      ∃ f : StarSmoothMap U Ω,
        ∀ ξ : nearstandardSet U (Ω : Set (EucSpace d)), g ξ = starSmoothEval U f ξ.1 := by
  rw [nearstandardRestrictionSubalgebra_def, AlgHom.mem_range]
  constructor
  · rintro ⟨f, rfl⟩; rcases mkEgorov_surjective U Ω f with ⟨f, rfl⟩
    exact ⟨f, fun ξ ↦ by simp⟩
  · rintro ⟨f, hf⟩; exact ⟨mkEgorov U Ω f, by ext ξ; simp [hf ξ]⟩

/-- Theorem 3.2(i): The mapping $f + \mathcal{N}(\Omega) \mapsto f\upharpoonright\mu(\Omega)$ is a
${}^*\mathbb{C}$-algebra isomorphism from $\widehat{{}^*\mathcal{E}}(\Omega) =
{}^*\mathcal{E}(\Omega)/\mathcal{N}(\Omega)$ onto
$\{f\upharpoonright\mu(\Omega) : f \in {}^*\mathcal{E}(\Omega)\}$. -/
def egorovEquivNearstandardRestriction (Ω : Opens (EucSpace d)) :
    EgorovAlgebra U Ω ≃ₐ[StarComplex U] nearstandardRestrictionSubalgebra U Ω :=
  AlgEquiv.ofInjective (egorovEvalAlgHom U Ω) (egorovEvalAlgHom_injective U Ω)

@[simp]
theorem egorovEquivNearstandardRestriction_apply {Ω : Opens (EucSpace d)}
    (f : EgorovAlgebra U Ω) (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    (egorovEquivNearstandardRestriction U Ω f :
      nearstandardSet U (Ω : Set (EucSpace d)) → StarComplex U) ξ = egorovEval U f ξ := by rfl

/-- The $j$-th partial derivative on
$\{f\upharpoonright\mu(\Omega) : f \in {}^*\mathcal{E}(\Omega)\}$
transported along `egorovEquivNearstandardRestriction` (Theorem 3.2(i)). -/
def nearstandardRestrictionPartialDeriv {Ω : Opens (EucSpace d)} (j : Fin d) :
    nearstandardRestrictionSubalgebra U Ω →ₗ[StarComplex U]
      nearstandardRestrictionSubalgebra U Ω :=
  (egorovEquivNearstandardRestriction U Ω).toLinearEquiv.conj (egorovPartialDeriv U j)

/-- Theorem 3.2(i): `egorovEquivNearstandardRestriction` intertwines the partial derivatives
$\partial_j$, making it a differential algebra isomorphism. -/
@[simp]
theorem egorovEquivNearstandardRestriction_partialDeriv {Ω : Opens (EucSpace d)} (j : Fin d)
    (f : EgorovAlgebra U Ω) :
    egorovEquivNearstandardRestriction U Ω (egorovPartialDeriv U j f) =
      nearstandardRestrictionPartialDeriv U j (egorovEquivNearstandardRestriction U Ω f) := by
  ext ξ; simp [nearstandardRestrictionPartialDeriv, LinearEquiv.conj_apply]

/-! ### Theorem 3.2(ii): Kernel of the Gradient on Connected Open Sets -/

private theorem eucSpace_eq_sum_single (v : EucSpace d) :
    v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext k; simp [Pi.single_apply]

private theorem exists_ball_starSmoothEval_eq_of_grad_zero {Ω : Opens (EucSpace d)}
    (g : I → SmoothMap Ω ℂ)
    (hgrad : ∀ j : Fin d,
      egorovPartialDeriv U j (mkEgorov U Ω (g : StarSmoothMap U Ω)) = 0)
    {x₀ : EucSpace d} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, Metric.ball x₀ r ⊆ Ω ∧
      ∀ y ∈ Metric.ball x₀ r, ∀ ξ ∈ U.monadSet y,
        starSmoothEval U (g : StarSmoothMap U Ω) ξ =
          starSmoothEval U (g : StarSmoothMap U Ω) (x₀ : StarEuc U d) := by
  rcases Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀ with ⟨ε, hε, hball⟩
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hK_compact : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hK_sub : Metric.closedBall x₀ r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hball_sub : Metric.ball x₀ r ⊆ Ω := Metric.ball_subset_closedBall.trans hK_sub
  have hev_all : ∀ᶠ i in (U : Filter I), ∀ j : Fin d,
      ∀ y ∈ Metric.closedBall x₀ r, (smoothPartialDeriv j (g i)).extend y = 0 := by
    rw [Filter.eventually_all]; intro j
    have hj : ((fun i ↦ smoothPartialDeriv j (g i)) : StarSmoothMap U Ω) ∈
        negligibleIdeal U Ω := by
      have h0 := hgrad j
      rwa [egorovPartialDeriv_mk, mkEgorov_eq_zero_iff, starSmoothPartialDeriv_coe] at h0
    have hK_zero := (mem_negligibleIdeal_iff_forall_compact U).mp hj _ hK_compact hK_sub
    exact (forall_starSet_starSmoothEval_eq_zero_iff U
      (fun i ↦ smoothPartialDeriv j (g i)) (Metric.closedBall x₀ r)).mp hK_zero
  have hev_const : ∀ᶠ i in (U : Filter I),
      ∀ y ∈ Metric.ball x₀ r, (g i).extend y = (g i).extend x₀ := by
    filter_upwards [hev_all] with i hi y hy
    have hdiff : DifferentiableOn ℝ (g i).extend (Metric.ball x₀ r) :=
      ((g i).contDiffOn_extend.mono hball_sub).differentiableOn (by simp)
    have hfderiv : ∀ z ∈ Metric.ball x₀ r,
        fderivWithin ℝ (g i).extend (Metric.ball x₀ r) z = 0 := fun z hz ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]; ext v
      rw [zero_apply, eucSpace_eq_sum_single v, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjz := hi j z (Metric.ball_subset_closedBall hz)
      rw [SmoothMap.extend_apply_of_mem _ (hball_sub hz),
        smoothPartialDeriv_apply_eq_fderiv] at hjz
      rw [ContinuousLinearMap.map_smul, hjz, smul_zero]
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_ball x₀ r) hdiff hfderiv hy
      (Metric.mem_ball_self hr)
  refine ⟨r, hr, hball_sub, fun y hy ξ hξ ↦ ?_⟩
  have hξ_ball : ξ ∈ U.starSet (Metric.ball x₀ r) :=
    Metric.isOpen_ball.monadSet_subset_starSet U hy hξ
  induction ξ using Filter.Germ.inductionOn with | h z =>
    have hz : ∀ᶠ i in (U : Filter I), z i ∈ Metric.ball x₀ r :=
      (U.coe_mem_starSet z).mp hξ_ball
    have hx₀_coe : (x₀ : StarEuc U d) = ((fun _ : I ↦ x₀) : StarEuc U d) := rfl
    rw [starSmoothEval_coe, hx₀_coe, starSmoothEval_coe, Filter.Germ.coe_eq]
    filter_upwards [hev_const, hz] with i hi hzi; exact hi (z i) hzi

/-- Theorem 3.2(ii): On any connected open set $\Omega \subseteq \mathbb{R}^d$, a generalized
function $\widehat{f} \in \widehat{{}^*\mathcal{E}}(\Omega)$ has vanishing gradient
($\partial_j \widehat{f} = 0$ for all $j = 1,\dots,d$) if and only if $\widehat{f}$ is a
${}^*\mathbb{C}$-constant. -/
theorem egorov_grad_eq_zero_iff_mem_range_algebraMap {Ω : Opens (EucSpace d)}
    (hconn : IsConnected (Ω : Set (EucSpace d))) (f : EgorovAlgebra U Ω) :
    (∀ j : Fin d, egorovPartialDeriv U j f = 0) ↔
      f ∈ Set.range (algebraMap (StarComplex U) (EgorovAlgebra U Ω)) := by
  constructor
  · intro hgrad
    rcases mkEgorov_surjective U Ω f with ⟨g, rfl⟩
    induction g using Filter.Germ.inductionOn with | h g =>
      let Φ : Ω → StarComplex U := fun x ↦
        starSmoothEval U (g : StarSmoothMap U Ω) (x.1 : StarEuc U d)
      have hloc : IsLocallyConstant Φ := by
        rw [IsLocallyConstant.iff_eventually_eq]; intro x
        rcases exists_ball_starSmoothEval_eq_of_grad_zero U g hgrad x.2 with
          ⟨r, hr, _, hball_eq⟩
        have hopen : IsOpen (Subtype.val ⁻¹' Metric.ball x.1 r : Set Ω) :=
          Metric.isOpen_ball.preimage continuous_subtype_val
        filter_upwards [hopen.mem_nhds (Metric.mem_ball_self hr)] with y hy
        exact hball_eq y.1 hy (y.1 : StarEuc U d) (U.const_mem_monadSet y.1)
      have : PreconnectedSpace Ω :=
        isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
      rcases hconn.nonempty with ⟨x₀, hx₀⟩
      refine ⟨Φ ⟨x₀, hx₀⟩, ?_⟩
      symm; apply egorovAlgebra_ext U; intro ξ
      rw [egorovEval_algebraMap, egorovEval_mk]
      rcases (mem_nearstandardSet_iff U).mp ξ.2 with ⟨x, hx, hmon⟩
      rcases exists_ball_starSmoothEval_eq_of_grad_zero U g hgrad hx with
        ⟨r, hr, _, hball_eq⟩
      rw [hball_eq x (Metric.mem_ball_self hr) ξ.1 hmon]
      exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩
  · rintro ⟨c, rfl⟩ j; exact egorovPartialDeriv_algebraMap U j c

/-- Theorem 3.2(ii) in set form:
$\{\widehat{f} \in \widehat{{}^*\mathcal{E}}(\Omega) : \nabla\widehat{f} = 0\} = {}^*\mathbb{C}$
for every connected open subset $\Omega \subseteq \mathbb{R}^d$. -/
theorem egorov_zero_grad_set_eq_range_algebraMap {Ω : Opens (EucSpace d)}
    (hconn : IsConnected (Ω : Set (EucSpace d))) :
    {f : EgorovAlgebra U Ω | ∀ j : Fin d, egorovPartialDeriv U j f = 0} =
      Set.range (algebraMap (StarComplex U) (EgorovAlgebra U Ω)) := by
  ext f; exact egorov_grad_eq_zero_iff_mem_range_algebraMap U hconn f

/-! ### Theorem 3.2(iii): Sheaf of Differential Algebras on $\mathbb{R}^d$ -/

@[simp]
theorem egorovRestrict_id (Ω : Opens (EucSpace d)) (f : EgorovAlgebra U Ω) :
    egorovRestrict U (le_refl Ω) f = f := by
  apply egorovAlgebra_ext U; intro ξ; simp

theorem egorovRestrict_comp {Ω₁ Ω₂ Ω₃ : Opens (EucSpace d)}
    (h₁₂ : Ω₁ ≤ Ω₂) (h₂₃ : Ω₂ ≤ Ω₃) (f : EgorovAlgebra U Ω₃) :
    egorovRestrict U h₁₂ (egorovRestrict U h₂₃ f) =
      egorovRestrict U (h₁₂.trans h₂₃) f := by
  apply egorovAlgebra_ext U; intro ξ; simp

theorem starSmoothRestrict_starSmoothPartialDeriv {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) (j : Fin d) (f : StarSmoothMap U Ω₂) :
    starSmoothRestrict U h (starSmoothPartialDeriv U j f) =
      starSmoothPartialDeriv U j (starSmoothRestrict U h f) := by
  induction f using Filter.Germ.inductionOn with | h f =>
    rw [starSmoothPartialDeriv_coe, starSmoothRestrict_coe, starSmoothRestrict_coe,
      starSmoothPartialDeriv_coe]
    congr 1; funext i; exact smoothPartialDeriv_restrict h j (f i)

/-- Theorem 3.2(iii): Restriction maps on $\widehat{{}^*\mathcal{E}}(\Omega)$ commute with
coordinate partial derivatives $\partial_j$. -/
theorem egorovRestrict_egorovPartialDeriv {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) (j : Fin d) (f : EgorovAlgebra U Ω₂) :
    egorovRestrict U h (egorovPartialDeriv U j f) =
      egorovPartialDeriv U j (egorovRestrict U h f) := by
  rcases mkEgorov_surjective U Ω₂ f with ⟨f, rfl⟩
  rw [egorovPartialDeriv_mk, egorovRestrict_mk, egorovRestrict_mk, egorovPartialDeriv_mk,
    starSmoothRestrict_starSmoothPartialDeriv]

private theorem smoothPartialDeriv_pow_restrict {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) (j : Fin d) (n : ℕ) (f : SmoothMap Ω₂ ℂ) :
    SmoothMap.restrictCLM ℂ h (((smoothPartialDeriv (Ω := Ω₂) j) ^ n) f) =
      ((smoothPartialDeriv (Ω := Ω₁) j) ^ n) (SmoothMap.restrictCLM ℂ h f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ', mul_apply_eq_comp]; rw [smoothPartialDeriv_restrict, ih]

private theorem smoothFoldr_restrict {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) (α : Fin d → ℕ) (L : List (Fin d)) (f : SmoothMap Ω₂ ℂ) :
    SmoothMap.restrictCLM ℂ h
        (L.foldr (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω₂) j) ^ (α j)).comp acc)
          LinearMap.id f) =
      L.foldr (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω₁) j) ^ (α j)).comp acc)
        LinearMap.id (SmoothMap.restrictCLM ℂ h f) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply]; rw [smoothPartialDeriv_pow_restrict, ih]

theorem smoothMultiDeriv_restrict {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) (α : Fin d → ℕ) (f : SmoothMap Ω₂ ℂ) :
    SmoothMap.restrictCLM ℂ h (smoothMultiDeriv α f) =
      smoothMultiDeriv α (SmoothMap.restrictCLM ℂ h f) := by
  rw [smoothMultiDeriv_def, smoothMultiDeriv_def]
  exact smoothFoldr_restrict h α (List.finRange d) f

theorem starSmoothRestrict_starSmoothMultiDeriv {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) (α : Fin d → ℕ) (f : StarSmoothMap U Ω₂) :
    starSmoothRestrict U h (starSmoothMultiDeriv U α f) =
      starSmoothMultiDeriv U α (starSmoothRestrict U h f) := by
  induction f using Filter.Germ.inductionOn with | h f =>
    rw [starSmoothMultiDeriv_coe, starSmoothRestrict_coe, starSmoothRestrict_coe,
      starSmoothMultiDeriv_coe]
    congr 1; funext i; exact smoothMultiDeriv_restrict h α (f i)

/-- Theorem 3.2(iii): Restriction maps on $\widehat{{}^*\mathcal{E}}(\Omega)$ commute with
multi-index partial derivatives $\partial^\alpha$. -/
theorem egorovRestrict_egorovMultiDeriv {Ω₁ Ω₂ : Opens (EucSpace d)}
    (h : Ω₁ ≤ Ω₂) (α : Fin d → ℕ) (f : EgorovAlgebra U Ω₂) :
    egorovRestrict U h (egorovMultiDeriv U α f) =
      egorovMultiDeriv U α (egorovRestrict U h f) := by
  rcases mkEgorov_surjective U Ω₂ f with ⟨f, rfl⟩
  rw [egorovMultiDeriv_mk, egorovRestrict_mk, egorovRestrict_mk, egorovMultiDeriv_mk,
    starSmoothRestrict_starSmoothMultiDeriv]

/-- Theorem 3.2(iii), sheaf locality: if $\widehat{f}, \widehat{g} \in
\widehat{{}^*\mathcal{E}}(\Omega)$ agree on an open cover $\{V_a\}_{a \in \iota}$ of $\Omega$,
then $\widehat{f} = \widehat{g}$. -/
theorem egorov_eq_of_openCover {Ω : Opens (EucSpace d)} {ι : Type*}
    (V : ι → Opens (EucSpace d)) (hV : ∀ a, V a ≤ Ω)
    (hcov : (Ω : Set (EucSpace d)) ⊆ ⋃ a, (V a : Set (EucSpace d)))
    {f g : EgorovAlgebra U Ω}
    (hfg : ∀ a, egorovRestrict U (hV a) f = egorovRestrict U (hV a) g) :
    f = g := by
  apply egorovAlgebra_ext U; intro ξ
  rcases (mem_nearstandardSet_iff U).mp ξ.2 with ⟨x, hxΩ, hmon⟩
  rcases Set.mem_iUnion.mp (hcov hxΩ) with ⟨a, hxa⟩
  have hξa : ξ.1 ∈ nearstandardSet U (V a : Set (EucSpace d)) :=
    (mem_nearstandardSet_iff U).mpr ⟨x, hxa, hmon⟩
  simpa only [egorovEval_egorovRestrict] using
    congr_arg (fun k ↦ egorovEval U k ⟨ξ.1, hξa⟩) (hfg a)

private theorem exists_smoothPartitionOfUnity_opens {Ω : Opens (EucSpace d)} {ι : Type*}
    (V : ι → Opens (EucSpace d))
    (hcov : (Ω : Set (EucSpace d)) ⊆ ⋃ a, (V a : Set (EucSpace d))) :
    ∃ ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, EucSpace d) Ω Set.univ,
      ρ.IsSubordinate (fun a ↦ Subtype.val ⁻¹' (V a : Set (EucSpace d))) := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  refine SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EucSpace d) isClosed_univ
    (fun a ↦ Subtype.val ⁻¹' (V a : Set (EucSpace d)))
    (fun a ↦ (V a).isOpen.preimage continuous_subtype_val) fun x _ ↦ ?_
  rcases Set.mem_iUnion.mp (hcov x.2) with ⟨a, hxa⟩
  exact Set.mem_iUnion.mpr ⟨a, hxa⟩

private def glueSmoothMap {Ω : Opens (EucSpace d)} {ι : Type*}
    (V : ι → Opens (EucSpace d))
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, EucSpace d) Ω Set.univ)
    (hρ : ρ.IsSubordinate (fun a ↦ Subtype.val ⁻¹' (V a : Set (EucSpace d))))
    (φ : ∀ a, SmoothMap (V a) ℂ) : SmoothMap Ω ℂ where
  toFun x := ∑ᶠ a, ρ a x • (φ a).extend x.1
  contDiffOn' := by
    let u : Ω → ℂ := fun x ↦ ∑ᶠ a, ρ a x • (φ a).extend x.1
    have hu : ContMDiff 𝓘(ℝ, EucSpace d) 𝓘(ℝ, ℂ) (↑(⊤ : ℕ∞)) u :=
      ρ.contMDiff_finsum_smul fun a x hx ↦
        contMDiffAt_subtype_iff.mpr ((φ a).contDiffAt_extend (hρ a hx)).contMDiffAt
    intro x hx; apply ContDiffAt.contDiffWithinAt; rw [← contMDiffAt_iff_contDiffAt]
    change ContMDiffAt 𝓘(ℝ, EucSpace d) 𝓘(ℝ, ℂ) (↑(⊤ : ℕ∞))
      (Function.extend Subtype.val u (0 : EucSpace d → ℂ)) (⟨x, hx⟩ : Ω).1
    rw [← contMDiffAt_subtype_iff]
    have heq : (fun y : Ω ↦ Function.extend Subtype.val u (0 : EucSpace d → ℂ) y.1) = u := by
      ext y; exact Subtype.val_injective.extend_apply u (0 : EucSpace d → ℂ) y
    rw [heq]; exact hu ⟨x, hx⟩

@[simp]
private theorem glueSmoothMap_apply {Ω : Opens (EucSpace d)} {ι : Type*}
    (V : ι → Opens (EucSpace d))
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, EucSpace d) Ω Set.univ)
    (hρ : ρ.IsSubordinate (fun a ↦ Subtype.val ⁻¹' (V a : Set (EucSpace d))))
    (φ : ∀ a, SmoothMap (V a) ℂ) (x : Ω) :
    glueSmoothMap V ρ hρ φ x = ∑ᶠ a, ρ a x • (φ a).extend x.1 := rfl

private theorem glueSmoothMap_extend_eq_of_forall_mem {Ω : Opens (EucSpace d)} {ι : Type*}
    (V : ι → Opens (EucSpace d))
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, EucSpace d) Ω Set.univ)
    (hρ : ρ.IsSubordinate (fun a ↦ Subtype.val ⁻¹' (V a : Set (EucSpace d))))
    (φ : ∀ a, SmoothMap (V a) ℂ) {y : EucSpace d} (hy : y ∈ Ω)
    {F : Finset ι} (hF : ρ.finsupport ⟨y, hy⟩ ⊆ F) {c : ℂ}
    (hc : ∀ a ∈ F, (φ a).extend y = c) :
    (glueSmoothMap V ρ hρ φ).extend y = c := by
  rw [SmoothMap.extend_apply_of_mem _ hy, glueSmoothMap_apply]
  have hfin := ρ.sum_finsupport_smul_eq_finsum ⟨y, hy⟩ (fun a (z : Ω) ↦ (φ a).extend z.1)
  dsimp only at hfin; rw [← hfin]
  have hsum : ∑ a ∈ ρ.finsupport ⟨y, hy⟩, ρ a ⟨y, hy⟩ • (φ a).extend y =
      ∑ a ∈ F, ρ a ⟨y, hy⟩ • (φ a).extend y := by
    refine Finset.sum_subset hF fun a _ ha ↦ ?_
    have h0 : ρ a ⟨y, hy⟩ = 0 := by simpa [SmoothPartitionOfUnity.mem_finsupport] using ha
    rw [h0, zero_smul]
  have hconst : ∑ a ∈ F, ρ a ⟨y, hy⟩ • (φ a).extend y = ∑ a ∈ F, ρ a ⟨y, hy⟩ • c :=
    Finset.sum_congr rfl fun a ha ↦ by rw [hc a ha]
  rw [hsum, hconst, ← Finset.sum_smul,
    ρ.sum_finsupport' (⟨y, hy⟩ : Ω) (Set.mem_univ (⟨y, hy⟩ : Ω)) hF, one_smul]

/-- Theorem 3.2(iii), sheaf gluing: given an open cover $\{V_a\}_{a \in \iota}$ of $\Omega$ and a
compatible family of generalized functions $\widehat{f}_a \in \widehat{{}^*\mathcal{E}}(V_a)$
satisfying $\widehat{f}_a\upharpoonright(V_a \cap V_b) =
\widehat{f}_b\upharpoonright(V_a \cap V_b)$ for all $a, b \in \iota$, there exists a unique
$\widehat{g} \in \widehat{{}^*\mathcal{E}}(\Omega)$ such that
$\widehat{g}\upharpoonright V_a = \widehat{f}_a$ for all $a \in \iota$. -/
theorem egorov_existsUnique_gluing {Ω : Opens (EucSpace d)} {ι : Type*}
    (V : ι → Opens (EucSpace d)) (hV : ∀ a, V a ≤ Ω)
    (hcov : (Ω : Set (EucSpace d)) ⊆ ⋃ a, (V a : Set (EucSpace d)))
    (f : ∀ a, EgorovAlgebra U (V a))
    (hcompat : ∀ a b,
      egorovRestrict U (inf_le_left : V a ⊓ V b ≤ V a) (f a) =
        egorovRestrict U (inf_le_right : V a ⊓ V b ≤ V b) (f b)) :
    ∃! g : EgorovAlgebra U Ω, ∀ a, egorovRestrict U (hV a) g = f a := by
  rcases exists_smoothPartitionOfUnity_opens V hcov with ⟨ρ, hρ⟩
  have hrep : ∀ a, ∃ ga : I → SmoothMap (V a) ℂ,
      mkEgorov U (V a) (ga : StarSmoothMap U (V a)) = f a := fun a ↦ by
    rcases mkEgorov_surjective U (V a) (f a) with ⟨ga, hga⟩
    induction ga using Filter.Germ.inductionOn with | h ga => exact ⟨ga, hga⟩
  choose g hg using hrep
  let G : I → SmoothMap Ω ℂ := fun i ↦ glueSmoothMap V ρ hρ (fun a ↦ g a i)
  have hG : ∀ b, egorovRestrict U (hV b) (mkEgorov U Ω (G : StarSmoothMap U Ω)) = f b := by
    intro b; rw [← hg b]; apply egorovAlgebra_ext U; rintro ⟨ξ, hξ⟩
    rw [egorovEval_egorovRestrict, egorovEval_mk, egorovEval_mk]
    rcases (mem_nearstandardSet_iff U).mp hξ with ⟨x, hxb, hmon⟩
    let x₀ : Ω := ⟨x, hV b hxb⟩
    let F : Finset ι := ρ.fintsupport x₀
    rcases Metric.mem_nhds_iff.mp (ρ.eventually_finsupport_subset x₀) with ⟨r₁, hr₁, hball₁⟩
    rcases Metric.isOpen_iff.mp Ω.isOpen x x₀.2 with ⟨r₂, hr₂, hball₂⟩
    let r := min r₁ r₂
    have hξ_ball : ξ ∈ U.starSet (Metric.ball x r) :=
      Metric.isOpen_ball.monadSet_subset_starSet U (Metric.mem_ball_self (lt_min hr₁ hr₂)) hmon
    have hcompat_F : ∀ a ∈ F,
        starSmoothEval U (g a : StarSmoothMap U (V a)) ξ =
          starSmoothEval U (g b : StarSmoothMap U (V b)) ξ := fun a ha ↦ by
      have hxa : x ∈ V a := hρ a ((ρ.mem_fintsupport_iff x₀ a).mp ha)
      have hξ_ab : ξ ∈ nearstandardSet U ((V a ⊓ V b : Opens (EucSpace d)) : Set (EucSpace d)) :=
        (mem_nearstandardSet_iff U).mpr ⟨x, ⟨hxa, hxb⟩, hmon⟩
      simpa only [← hg a, ← hg b, egorovEval_egorovRestrict, egorovEval_mk] using
        congr_arg (fun k ↦ egorovEval U k ⟨ξ, hξ_ab⟩) (hcompat a b)
    induction ξ using Filter.Germ.inductionOn with
    | h y =>
      have hy_ball : ∀ᶠ i in (U : Filter I), y i ∈ Metric.ball x r :=
        (U.coe_mem_starSet y).mp hξ_ball
      have hev_F : ∀ᶠ i in (U : Filter I),
          ∀ a ∈ F, (g a i).extend (y i) = (g b i).extend (y i) := by
        rw [Filter.eventually_all_finset]; intro a ha
        have h := hcompat_F a ha
        rw [starSmoothEval_coe, starSmoothEval_coe] at h
        exact Filter.Germ.coe_eq.mp h
      rw [starSmoothEval_coe, starSmoothEval_coe, Filter.Germ.coe_eq]
      filter_upwards [hy_ball, hev_F] with i hyi hFi
      have hyΩ : y i ∈ Ω :=
        hball₂ (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hyi) (min_le_right r₁ r₂)))
      have hsub : ρ.finsupport ⟨y i, hyΩ⟩ ⊆ F :=
        hball₁ (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hyi) (min_le_left r₁ r₂)))
      exact glueSmoothMap_extend_eq_of_forall_mem V ρ hρ (fun a ↦ g a i) hyΩ hsub hFi
  exact ⟨mkEgorov U Ω (G : StarSmoothMap U Ω), hG,
    fun g' hg' ↦ egorov_eq_of_openCover U V hV hcov fun a ↦ by rw [hg' a, hG a]⟩

/-! ### Theorem 3.2(iv): Properties of $\sigma[\mathcal{E}(\Omega)]$ -/

/-- Theorem 3.2(iv): The standard embedding
$\sigma : \mathcal{E}(\Omega) \to \widehat{{}^*\mathcal{E}}(\Omega)$ is injective. -/
theorem sigmaEmbedding_injective (Ω : Opens (EucSpace d)) :
    Function.Injective (sigmaEmbedding U Ω) := by
  intro f g hfg; ext x
  have hx := congr_arg
    (fun k ↦ egorovEval U k ⟨(x.1 : StarEuc U d), const_mem_nearstandardSet U x.2⟩) hfg
  rw [egorovEval_sigmaEmbedding, egorovEval_sigmaEmbedding] at hx
  rcases (Filter.Germ.coe_eq.mp hx).exists with ⟨_, h⟩; exact h

/-- Theorem 3.2(iv): The standard embedding $\sigma$ commutes with coordinate partial derivatives
$\partial_j$. -/
theorem egorovPartialDeriv_sigmaEmbedding {Ω : Opens (EucSpace d)} (j : Fin d)
    (f : SmoothMap Ω ℂ) :
    egorovPartialDeriv U j (sigmaEmbedding U Ω f) =
      sigmaEmbedding U Ω (smoothPartialDeriv j f) := by
  rw [sigmaEmbedding_apply, egorovPartialDeriv_mk, sigmaEmbedding_apply]
  exact congr_arg (mkEgorov U Ω) (starSmoothPartialDeriv_coe U j (fun _ : I ↦ f))

/-- Theorem 3.2(iv): The standard embedding $\sigma$ commutes with multi-index partial derivatives
$\partial^\alpha$. -/
theorem egorovMultiDeriv_sigmaEmbedding {Ω : Opens (EucSpace d)} (α : Fin d → ℕ)
    (f : SmoothMap Ω ℂ) :
    egorovMultiDeriv U α (sigmaEmbedding U Ω f) =
      sigmaEmbedding U Ω (smoothMultiDeriv α f) := by
  rw [sigmaEmbedding_apply, egorovMultiDeriv_mk, sigmaEmbedding_apply]
  exact congr_arg (mkEgorov U Ω) (starSmoothMultiDeriv_coe U α (fun _ : I ↦ f))

/-- Theorem 3.2(iv): $\mathcal{E}(\Omega)$ is isomorphic as a $\mathbb{C}$-algebra to its image
$\sigma[\mathcal{E}(\Omega)] \subseteq \widehat{{}^*\mathcal{E}}(\Omega)$. -/
def sigmaEquivRange (Ω : Opens (EucSpace d)) :
    SmoothMap Ω ℂ ≃ₐ[ℂ] (sigmaEmbedding U Ω).range :=
  AlgEquiv.ofInjective (sigmaEmbedding U Ω) (sigmaEmbedding_injective U Ω)

@[simp]
theorem sigmaEquivRange_apply {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) :
    (sigmaEquivRange U Ω f : EgorovAlgebra U Ω) = sigmaEmbedding U Ω f := by rfl

/-- Theorem 3.2(iv): For every $f \in \mathcal{E}(\Omega)$ and every Lebesgue measurable subset
$X \subseteq \mathbb{R}^d$ with compact closure in $\Omega$,
$\int_X \sigma(f)(x)\,dx = \int_X f(x)\,dx$. -/
theorem egorovIntegral_sigmaEmbedding {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ)
    (X : Set (EucSpace d)) (hX : NullMeasurableSet X volume) (hK : IsCompact (closure X))
    (hKΩ : closure X ⊆ Ω) :
    egorovIntegral U (sigmaEmbedding U Ω f) X hX hK hKΩ =
      ((∫ x in X, f.extend x : ℂ) : StarComplex U) := by
  rw [sigmaEmbedding_apply, egorovIntegral_mk]
  exact starSmoothIntegral_coe U (fun _ : I ↦ f) X

/-- Theorem 3.2(iv): The standard embedding $\sigma$ commutes with restriction maps along open
inclusions $\Omega_1 \subseteq \Omega_2$. -/
theorem egorovRestrict_sigmaEmbedding {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂)
    (f : SmoothMap Ω₂ ℂ) :
    egorovRestrict U h (sigmaEmbedding U Ω₂ f) =
      sigmaEmbedding U Ω₁ (SmoothMap.restrictCLM ℂ h f) := by
  rw [sigmaEmbedding_apply, egorovRestrict_mk, sigmaEmbedding_apply]
  exact congr_arg (mkEgorov U Ω₁) (starSmoothRestrict_coe U h (fun _ : I ↦ f))

/-- Theorem 3.2(iv): The family $\{\sigma[\mathcal{E}(\Omega)]\}_{\Omega \in \mathcal{T}^d}$ is a
subsheaf of $\{\widehat{{}^*\mathcal{E}}(\Omega)\}_{\Omega \in \mathcal{T}^d}$: if
$\widehat{g} \in \widehat{{}^*\mathcal{E}}(\Omega)$ restricts on an open cover
$\{V_a\}_{a \in \iota}$ of $\Omega$ to elements of $\sigma[\mathcal{E}(V_a)]$, then
$\widehat{g} \in \sigma[\mathcal{E}(\Omega)]$. -/
theorem mem_range_sigmaEmbedding_of_openCover {Ω : Opens (EucSpace d)} {ι : Type*}
    (V : ι → Opens (EucSpace d)) (hV : ∀ a, V a ≤ Ω)
    (hcov : (Ω : Set (EucSpace d)) ⊆ ⋃ a, (V a : Set (EucSpace d)))
    {g : EgorovAlgebra U Ω}
    (hg : ∀ a, egorovRestrict U (hV a) g ∈ Set.range (sigmaEmbedding U (V a))) :
    g ∈ Set.range (sigmaEmbedding U Ω) := by
  choose φ hφ using hg
  rcases exists_smoothPartitionOfUnity_opens V hcov with ⟨ρ, hρ⟩
  let Φ : SmoothMap Ω ℂ := glueSmoothMap V ρ hρ φ
  refine ⟨Φ, egorov_eq_of_openCover U V hV hcov fun b ↦ ?_⟩
  rw [egorovRestrict_sigmaEmbedding, ← hφ b]; congr 1; ext x
  let x₀ : Ω := ⟨x.1, hV b x.2⟩
  have hsub : ρ.finsupport x₀ ⊆ ρ.fintsupport x₀ := ρ.finsupport_subset_fintsupport x₀
  have hcompat : ∀ a ∈ ρ.fintsupport x₀, (φ a).extend x.1 = (φ b).extend x.1 := fun a ha ↦ by
    have hxa : x.1 ∈ V a := hρ a ((ρ.mem_fintsupport_iff x₀ a).mp ha)
    have hsigma :
        sigmaEmbedding U (V a ⊓ V b)
          (SmoothMap.restrictCLM ℂ (inf_le_left : V a ⊓ V b ≤ V a) (φ a)) =
          sigmaEmbedding U (V a ⊓ V b)
            (SmoothMap.restrictCLM ℂ (inf_le_right : V a ⊓ V b ≤ V b) (φ b)) := by
      rw [← egorovRestrict_sigmaEmbedding, ← egorovRestrict_sigmaEmbedding, hφ a, hφ b,
        egorovRestrict_comp, egorovRestrict_comp]
    have hrest := sigmaEmbedding_injective U (V a ⊓ V b) hsigma
    have hval := congr_arg (fun k : SmoothMap (V a ⊓ V b) ℂ ↦ k ⟨x.1, ⟨hxa, x.2⟩⟩) hrest
    simpa only [SmoothMap.restrictCLM_apply, SmoothMap.extend_apply_of_mem _ hxa,
      SmoothMap.extend_apply_of_mem _ x.2] using hval
  have hΦ := glueSmoothMap_extend_eq_of_forall_mem V ρ hρ φ x₀.2 hsub hcompat
  rw [SmoothMap.restrictCLM_apply, ← Φ.extend_apply_of_mem x₀.2, hΦ,
    SmoothMap.extend_apply_of_mem _ x.2]

end Papers.arxiv_2403_07206
