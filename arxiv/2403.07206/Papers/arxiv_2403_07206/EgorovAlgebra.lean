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

public import Papers.arxiv_2403_07206.Defs

/-!
# Section 3, Definition 3.1: Non-Standard Version of Egorov Algebra

This module formalizes Section 3, Definition 3.1 ("Non-Standard Version of Egorov Algebra",
items 1–9) of Todor D. Todorov,
*Non-Standard Version of Egorov Algebra of Generalized Functions* (`arXiv:2403.07206v1`).

## Main declarations

- `Papers.arxiv_2403_07206.negligibleIdeal`, `Papers.arxiv_2403_07206.EgorovAlgebra`:
  the differential ideal $\mathcal{N}(\Omega) = \{f \in {}^*\mathcal{E}(\Omega) :
  f\upharpoonright\mu(\Omega) = 0\}$ and quotient algebra
  $\widehat{{}^*\mathcal{E}}(\Omega) = {}^*\mathcal{E}(\Omega) / \mathcal{N}(\Omega)$
  (Definition 3.1(1)–(2)).
- `Papers.arxiv_2403_07206.egorovPartialDeriv`, `Papers.arxiv_2403_07206.egorovMultiDeriv`:
  coordinate and multi-index partial derivatives $\partial_j$ and $\partial^\alpha$ on
  $\widehat{{}^*\mathcal{E}}(\Omega)$ (Definition 3.1(2)).
- `Papers.arxiv_2403_07206.mkEgorov`, `Papers.arxiv_2403_07206.hatSet`,
  `Papers.arxiv_2403_07206.egorovEval`: quotient map $f \mapsto \widehat{f}$, subset image
  $\widehat{\mathcal{S}}$, and evaluation $\widehat{f} : \mu(\Omega) \to {}^*\mathbb{C}$
  (Definition 3.1(3)–(4)).
- `Papers.arxiv_2403_07206.egorovRestrict`, `Papers.arxiv_2403_07206.EgorovVanishesOn`,
  `Papers.arxiv_2403_07206.egorovSupport`: restriction $\widehat{f}\upharpoonright\mathcal{O}$,
  vanishing on open subsets, and support $\mathrm{supp}(\widehat{f})$ (Definition 3.1(5)).
- `Papers.arxiv_2403_07206.egorovIntegral`, `Papers.arxiv_2403_07206.egorovPairing`,
  `Papers.arxiv_2403_07206.WeaklyEqual`, `Papers.arxiv_2403_07206.sigmaEmbedding`:
  Lebesgue integral $\int_X \widehat{f}(x)\,dx$, pairing $\langle \widehat{f}, \varphi \rangle$,
  weak equality $\widehat{f} \cong \widehat{g}$, and standard embedding
  $\sigma : \mathcal{E}(\Omega) \to \widehat{{}^*\mathcal{E}}(\Omega)$
  (Definition 3.1(6)–(9)).
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Papers.arxiv_2403_07206

universe u

variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Section 3, Definition 3.1: Non-Standard Version of Egorov Algebra -/

/-- The $j$-th partial derivative $\partial_j$ lifted to ${}^*\mathcal{E}(\Omega)$. -/
def starSmoothPartialDeriv {Ω : Opens (EucSpace d)} (j : Fin d) :
    StarSmoothMap U Ω →ₗ[StarComplex U] StarSmoothMap U Ω where
  toFun := Filter.Germ.map (smoothPartialDeriv (Ω := Ω) j)
  map_add' f g := by
    induction f using Filter.Germ.inductionOn with
    | h f =>
      induction g using Filter.Germ.inductionOn with
      | h g =>
        change ((fun i ↦ smoothPartialDeriv j (f i + g i)) : StarSmoothMap U Ω) =
          ((fun i ↦ smoothPartialDeriv j (f i)) : StarSmoothMap U Ω) +
            ((fun i ↦ smoothPartialDeriv j (g i)) : StarSmoothMap U Ω)
        rw [← Filter.Germ.coe_add]
        congr 1; funext i; exact map_add (smoothPartialDeriv j) (f i) (g i)
  map_smul' c f := by
    induction c using Filter.Germ.inductionOn with
    | h c =>
      induction f using Filter.Germ.inductionOn with
      | h f =>
        change ((fun i ↦ smoothPartialDeriv j (algebraMap ℂ (SmoothMap Ω ℂ) (c i) * f i)) :
            StarSmoothMap U Ω) =
          ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (c i) * smoothPartialDeriv j (f i)) :
            StarSmoothMap U Ω)
        congr 1; funext i
        rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

theorem starSmoothPartialDeriv_def {Ω : Opens (EucSpace d)} (j : Fin d)
    (f : StarSmoothMap U Ω) :
    starSmoothPartialDeriv U j f = Filter.Germ.map (smoothPartialDeriv (Ω := Ω) j) f := by
  rfl

@[simp]
theorem starSmoothPartialDeriv_coe {Ω : Opens (EucSpace d)} (j : Fin d)
    (f : I → SmoothMap Ω ℂ) :
    starSmoothPartialDeriv U j (f : StarSmoothMap U Ω) =
      ((fun i ↦ smoothPartialDeriv j (f i)) : StarSmoothMap U Ω) := by
  rfl

/-- Multi-index partial derivative $\partial^\alpha$ lifted to ${}^*\mathcal{E}(\Omega)$. -/
def starSmoothMultiDeriv {Ω : Opens (EucSpace d)} (α : Fin d → ℕ) :
    StarSmoothMap U Ω →ₗ[StarComplex U] StarSmoothMap U Ω where
  toFun := Filter.Germ.map (smoothMultiDeriv (Ω := Ω) α)
  map_add' f g := by
    induction f using Filter.Germ.inductionOn with
    | h f =>
      induction g using Filter.Germ.inductionOn with
      | h g =>
        change ((fun i ↦ smoothMultiDeriv α (f i + g i)) : StarSmoothMap U Ω) =
          ((fun i ↦ smoothMultiDeriv α (f i)) : StarSmoothMap U Ω) +
            ((fun i ↦ smoothMultiDeriv α (g i)) : StarSmoothMap U Ω)
        rw [← Filter.Germ.coe_add]
        congr 1; funext i; exact map_add (smoothMultiDeriv α) (f i) (g i)
  map_smul' c f := by
    induction c using Filter.Germ.inductionOn with
    | h c =>
      induction f using Filter.Germ.inductionOn with
      | h f =>
        change ((fun i ↦ smoothMultiDeriv α (algebraMap ℂ (SmoothMap Ω ℂ) (c i) * f i)) :
            StarSmoothMap U Ω) =
          ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (c i) * smoothMultiDeriv α (f i)) :
            StarSmoothMap U Ω)
        congr 1; funext i
        rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

theorem starSmoothMultiDeriv_def {Ω : Opens (EucSpace d)} (α : Fin d → ℕ)
    (f : StarSmoothMap U Ω) :
    starSmoothMultiDeriv U α f = Filter.Germ.map (smoothMultiDeriv (Ω := Ω) α) f := by
  rfl

@[simp]
theorem starSmoothMultiDeriv_coe {Ω : Opens (EucSpace d)} (α : Fin d → ℕ)
    (f : I → SmoothMap Ω ℂ) :
    starSmoothMultiDeriv U α (f : StarSmoothMap U Ω) =
      ((fun i ↦ smoothMultiDeriv α (f i)) : StarSmoothMap U Ω) := by
  rfl

/-- Definition 3.1(1): The ideal $\mathcal{N}(\Omega) = \{f \in {}^*\mathcal{E}(\Omega) :
f\upharpoonright\mu(\Omega) = 0\}$. -/
def negligibleIdeal (Ω : Opens (EucSpace d)) : Ideal (StarSmoothMap U Ω) where
  carrier := {f : StarSmoothMap U Ω |
    ∀ ξ ∈ nearstandardSet U (Ω : Set (EucSpace d)), starSmoothEval U f ξ = 0}
  add_mem' {f g} hf hg ξ hξ := by
    rw [starSmoothEval_add, hf ξ hξ, hg ξ hξ, add_zero]
  zero_mem' ξ _ := starSmoothEval_zero U ξ
  smul_mem' c {f} hf ξ hξ := by
    change starSmoothEval U (c * f) ξ = 0
    rw [starSmoothEval_mul, hf ξ hξ, mul_zero]

theorem negligibleIdeal_def (Ω : Opens (EucSpace d)) :
    (negligibleIdeal U Ω : Set (StarSmoothMap U Ω)) =
      {f : StarSmoothMap U Ω |
        ∀ ξ ∈ nearstandardSet U (Ω : Set (EucSpace d)), starSmoothEval U f ξ = 0} := by
  rfl

@[simp]
theorem mem_negligibleIdeal_iff {Ω : Opens (EucSpace d)} {f : StarSmoothMap U Ω} :
    f ∈ negligibleIdeal U Ω ↔
      ∀ ξ ∈ nearstandardSet U (Ω : Set (EucSpace d)), starSmoothEval U f ξ = 0 :=
  Iff.rfl

theorem mem_negligibleIdeal_iff_forall_compact {Ω : Opens (EucSpace d)}
    {f : StarSmoothMap U Ω} :
    f ∈ negligibleIdeal U Ω ↔
      ∀ K : Set (EucSpace d), IsCompact K → K ⊆ Ω →
        ∀ ξ ∈ U.starSet K, starSmoothEval U f ξ = 0 :=
  vanishesOnNearstandard_iff_forall_compact U Ω f

/-- The ideal $\mathcal{N}(\Omega)$ is stable under every partial derivative $\partial_j$, making
$\mathcal{N}(\Omega)$ a differential ideal of ${}^*\mathcal{E}(\Omega)$. -/
theorem starSmoothPartialDeriv_mem_negligibleIdeal {Ω : Opens (EucSpace d)} (j : Fin d)
    {f : StarSmoothMap U Ω} (hf : f ∈ negligibleIdeal U Ω) :
    starSmoothPartialDeriv U j f ∈ negligibleIdeal U Ω := by
  induction f using Filter.Germ.inductionOn with
  | h f =>
    rw [mem_negligibleIdeal_iff]
    rintro ξ hξ
    rcases (mem_nearstandardSet_iff U).mp hξ with ⟨x, hxΩ, hmon⟩
    rcases Metric.isOpen_iff.mp Ω.isOpen x hxΩ with ⟨ε, hε, hball⟩
    have hK_compact : IsCompact (Metric.closedBall x (ε / 2)) :=
      isCompact_closedBall x (ε / 2)
    have hK_sub : Metric.closedBall x (ε / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hK_zero : ∀ ξ' ∈ U.starSet (Metric.closedBall x (ε / 2)),
        starSmoothEval U (f : StarSmoothMap U Ω) ξ' = 0 :=
      (mem_negligibleIdeal_iff_forall_compact U).mp hf _ hK_compact hK_sub
    have hev : ∀ᶠ i in (U : Filter I), ∀ y ∈ Metric.closedBall x (ε / 2), (f i).extend y = 0 :=
      (forall_starSet_starSmoothEval_eq_zero_iff U f _).mp hK_zero
    have hev_deriv : ∀ᶠ i in (U : Filter I),
        ∀ y ∈ Metric.ball x (ε / 2), (smoothPartialDeriv j (f i)).extend y = 0 := by
      filter_upwards [hev] with i hi y hy
      have hyΩ : y ∈ Ω := hK_sub (Metric.ball_subset_closedBall hy)
      rw [SmoothMap.extend_apply_of_mem _ hyΩ, smoothPartialDeriv_apply_eq_fderiv]
      have hloc : (f i).extend =ᶠ[𝓝 y] (0 : EucSpace d → ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        exact hi z (Metric.ball_subset_closedBall hz)
      rw [hloc.fderiv_eq]
      simp
    have hx_open : x ∈ Metric.ball x (ε / 2) := Metric.mem_ball_self (half_pos hε)
    have hξ_ball : ξ ∈ U.starSet (Metric.ball x (ε / 2)) :=
      Metric.isOpen_ball.monadSet_subset_starSet U hx_open hmon
    exact (forall_starSet_starSmoothEval_eq_zero_iff U
      (fun i ↦ smoothPartialDeriv j (f i)) (Metric.ball x (ε / 2))).mpr hev_deriv ξ hξ_ball

private theorem starSmoothPartialDeriv_pow_mem_negligibleIdeal {Ω : Opens (EucSpace d)}
    (j : Fin d) (n : ℕ) {f : I → SmoothMap Ω ℂ}
    (hf : (f : StarSmoothMap U Ω) ∈ negligibleIdeal U Ω) :
    ((fun i ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ n) (f i)) : StarSmoothMap U Ω) ∈
      negligibleIdeal U Ω := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have h := starSmoothPartialDeriv_mem_negligibleIdeal U j ih
    simpa only [pow_succ', mul_apply_eq_comp, starSmoothPartialDeriv_coe] using h

private theorem starSmoothFoldr_mem_negligibleIdeal {Ω : Opens (EucSpace d)}
    (α : Fin d → ℕ) (L : List (Fin d)) {f : I → SmoothMap Ω ℂ}
    (hf : (f : StarSmoothMap U Ω) ∈ negligibleIdeal U Ω) :
    ((fun i ↦ L.foldr (fun j acc ↦ ((smoothPartialDeriv (Ω := Ω) j) ^ (α j)).comp acc)
      LinearMap.id (f i)) : StarSmoothMap U Ω) ∈ negligibleIdeal U Ω := by
  induction L with
  | nil => exact hf
  | cons j L ih =>
    simpa only [List.foldr_cons, LinearMap.comp_apply] using
      starSmoothPartialDeriv_pow_mem_negligibleIdeal U j (α j) ih

theorem starSmoothMultiDeriv_mem_negligibleIdeal {Ω : Opens (EucSpace d)} (α : Fin d → ℕ)
    {f : StarSmoothMap U Ω} (hf : f ∈ negligibleIdeal U Ω) :
    starSmoothMultiDeriv U α f ∈ negligibleIdeal U Ω := by
  induction f using Filter.Germ.inductionOn with
  | h f =>
    rw [starSmoothMultiDeriv_coe, smoothMultiDeriv_def]
    exact starSmoothFoldr_mem_negligibleIdeal U α (List.finRange d) hf

/-- Definition 3.1(1)–(2): The non-standard Egorov algebra
$\widehat{{}^*\mathcal{E}}(\Omega) = {}^*\mathcal{E}(\Omega) / \mathcal{N}(\Omega)$. -/
abbrev EgorovAlgebra (Ω : Opens (EucSpace d)) : Type u :=
  StarSmoothMap U Ω ⧸ negligibleIdeal U Ω

/-- Definition 3.1(3): The quotient projection $f \mapsto \widehat{f} = f + \mathcal{N}(\Omega)$
as a ${}^*\mathbb{C}$-algebra homomorphism ${}^*\mathcal{E}(\Omega) \to
\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def mkEgorov (Ω : Opens (EucSpace d)) :
    StarSmoothMap U Ω →ₐ[StarComplex U] EgorovAlgebra U Ω :=
  Ideal.Quotient.mkₐ (StarComplex U) (negligibleIdeal U Ω)

theorem mkEgorov_def (Ω : Opens (EucSpace d)) (f : StarSmoothMap U Ω) :
    mkEgorov U Ω f = Ideal.Quotient.mk (negligibleIdeal U Ω) f := by
  rfl

theorem mkEgorov_surjective (Ω : Opens (EucSpace d)) :
    Function.Surjective (mkEgorov U Ω) :=
  Ideal.Quotient.mk_surjective

@[simp]
theorem mkEgorov_eq_zero_iff {Ω : Opens (EucSpace d)} {f : StarSmoothMap U Ω} :
    mkEgorov U Ω f = 0 ↔ f ∈ negligibleIdeal U Ω :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mkEgorov_eq_iff {Ω : Opens (EucSpace d)} {f g : StarSmoothMap U Ω} :
    mkEgorov U Ω f = mkEgorov U Ω g ↔
      ∀ ξ ∈ nearstandardSet U (Ω : Set (EucSpace d)),
        starSmoothEval U f ξ = starSmoothEval U g ξ := by
  rw [mkEgorov_def, mkEgorov_def, Ideal.Quotient.eq, mem_negligibleIdeal_iff]
  simp [starSmoothEval_sub, sub_eq_zero]

/-- Definition 3.1(3): For $\mathcal{S} \subseteq {}^*\mathcal{E}(\Omega)$,
$\widehat{\mathcal{S}} = \{\widehat{f} : f \in \mathcal{S}\}$. -/
def hatSet {Ω : Opens (EucSpace d)} (S : Set (StarSmoothMap U Ω)) : Set (EgorovAlgebra U Ω) :=
  mkEgorov U Ω '' S

theorem hatSet_def {Ω : Opens (EucSpace d)} (S : Set (StarSmoothMap U Ω)) :
    hatSet U S = mkEgorov U Ω '' S := by
  rfl

@[simp]
theorem hatSet_univ (Ω : Opens (EucSpace d)) :
    hatSet U (Set.univ : Set (StarSmoothMap U Ω)) = Set.univ :=
  Set.image_univ_of_surjective (mkEgorov_surjective U Ω)

@[simp]
theorem hatSet_negligibleIdeal (Ω : Opens (EucSpace d)) :
    hatSet U (negligibleIdeal U Ω : Set (StarSmoothMap U Ω)) = {0} := by
  ext x
  simp only [hatSet, Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (mkEgorov_eq_zero_iff U).mpr hf
  · rintro rfl
    exact ⟨0, (negligibleIdeal U Ω).zero_mem, map_zero _⟩

/-- Definition 3.1(2): The $j$-th partial derivative $\partial_j$ on the quotient Egorov algebra
$\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def egorovPartialDeriv {Ω : Opens (EucSpace d)} (j : Fin d) :
    EgorovAlgebra U Ω →ₗ[StarComplex U] EgorovAlgebra U Ω where
  toFun f :=
    Quotient.liftOn' f (fun g ↦ mkEgorov U Ω (starSmoothPartialDeriv U j g)) fun g₁ g₂ h ↦ by
      have hmem : g₁ - g₂ ∈ negligibleIdeal U Ω :=
        (Submodule.quotientRel_def (negligibleIdeal U Ω)).mp h
      rw [← sub_eq_zero, ← map_sub, ← map_sub, mkEgorov_eq_zero_iff]
      exact starSmoothPartialDeriv_mem_negligibleIdeal U j hmem
  map_add' f₁ f₂ := by
    rcases mkEgorov_surjective U Ω f₁ with ⟨g₁, rfl⟩
    rcases mkEgorov_surjective U Ω f₂ with ⟨g₂, rfl⟩
    change mkEgorov U Ω (starSmoothPartialDeriv U j (g₁ + g₂)) =
      mkEgorov U Ω (starSmoothPartialDeriv U j g₁) +
        mkEgorov U Ω (starSmoothPartialDeriv U j g₂)
    rw [map_add, map_add]
  map_smul' c f := by
    rcases mkEgorov_surjective U Ω f with ⟨g, rfl⟩
    change mkEgorov U Ω (starSmoothPartialDeriv U j (c • g)) =
      mkEgorov U Ω (c • starSmoothPartialDeriv U j g)
    rw [map_smul]

@[simp]
theorem egorovPartialDeriv_mk {Ω : Opens (EucSpace d)} (j : Fin d) (f : StarSmoothMap U Ω) :
    egorovPartialDeriv U j (mkEgorov U Ω f) = mkEgorov U Ω (starSmoothPartialDeriv U j f) := by
  rfl

/-- Definition 3.1(2): Multi-index partial derivative $\partial^\alpha$ on the quotient Egorov
algebra $\widehat{{}^*\mathcal{E}}(\Omega)$. -/
def egorovMultiDeriv {Ω : Opens (EucSpace d)} (α : Fin d → ℕ) :
    EgorovAlgebra U Ω →ₗ[StarComplex U] EgorovAlgebra U Ω where
  toFun f :=
    Quotient.liftOn' f (fun g ↦ mkEgorov U Ω (starSmoothMultiDeriv U α g)) fun g₁ g₂ h ↦ by
      have hmem : g₁ - g₂ ∈ negligibleIdeal U Ω :=
        (Submodule.quotientRel_def (negligibleIdeal U Ω)).mp h
      rw [← sub_eq_zero, ← map_sub, ← map_sub, mkEgorov_eq_zero_iff]
      exact starSmoothMultiDeriv_mem_negligibleIdeal U α hmem
  map_add' f₁ f₂ := by
    rcases mkEgorov_surjective U Ω f₁ with ⟨g₁, rfl⟩
    rcases mkEgorov_surjective U Ω f₂ with ⟨g₂, rfl⟩
    change mkEgorov U Ω (starSmoothMultiDeriv U α (g₁ + g₂)) =
      mkEgorov U Ω (starSmoothMultiDeriv U α g₁) +
        mkEgorov U Ω (starSmoothMultiDeriv U α g₂)
    rw [map_add, map_add]
  map_smul' c f := by
    rcases mkEgorov_surjective U Ω f with ⟨g, rfl⟩
    change mkEgorov U Ω (starSmoothMultiDeriv U α (c • g)) =
      mkEgorov U Ω (c • starSmoothMultiDeriv U α g)
    rw [map_smul]

@[simp]
theorem egorovMultiDeriv_mk {Ω : Opens (EucSpace d)} (α : Fin d → ℕ) (f : StarSmoothMap U Ω) :
    egorovMultiDeriv U α (mkEgorov U Ω f) = mkEgorov U Ω (starSmoothMultiDeriv U α f) := by
  rfl

/-- Definition 3.1(3)–(4): Evaluation of a generalized function
$\widehat{f} \in \widehat{{}^*\mathcal{E}}(\Omega)$ at a near-standard point
$\xi \in \mu(\Omega)$. -/
def egorovEval {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω)
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) : StarComplex U :=
  Quotient.liftOn' f (fun g ↦ starSmoothEval U g ξ.1) fun g₁ g₂ h ↦ by
    have hmem : g₁ - g₂ ∈ negligibleIdeal U Ω :=
      (Submodule.quotientRel_def (negligibleIdeal U Ω)).mp h
    exact sub_eq_zero.mp (by simpa [starSmoothEval_sub] using hmem ξ.1 ξ.2)

@[simp]
theorem egorovEval_mk {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω)
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    egorovEval U (mkEgorov U Ω f) ξ = starSmoothEval U f ξ.1 := by
  rfl

@[simp]
theorem egorovEval_zero {Ω : Opens (EucSpace d)}
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    egorovEval U (0 : EgorovAlgebra U Ω) ξ = 0 :=
  starSmoothEval_zero U ξ.1

@[simp]
theorem egorovEval_one {Ω : Opens (EucSpace d)}
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    egorovEval U (1 : EgorovAlgebra U Ω) ξ = 1 :=
  starSmoothEval_one U (nearstandardSet_open_subset_starOpen U Ω ξ.2)

@[simp]
theorem egorovEval_add {Ω : Opens (EucSpace d)} (f g : EgorovAlgebra U Ω)
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    egorovEval U (f + g) ξ = egorovEval U f ξ + egorovEval U g ξ := by
  rcases mkEgorov_surjective U Ω f with ⟨f, rfl⟩
  rcases mkEgorov_surjective U Ω g with ⟨g, rfl⟩
  exact starSmoothEval_add U f g ξ.1

@[simp]
theorem egorovEval_mul {Ω : Opens (EucSpace d)} (f g : EgorovAlgebra U Ω)
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    egorovEval U (f * g) ξ = egorovEval U f ξ * egorovEval U g ξ := by
  rcases mkEgorov_surjective U Ω f with ⟨f, rfl⟩
  rcases mkEgorov_surjective U Ω g with ⟨g, rfl⟩
  exact starSmoothEval_mul U f g ξ.1

@[simp]
theorem egorovEval_algebraMap {Ω : Opens (EucSpace d)} (c : StarComplex U)
    (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    egorovEval U (algebraMap (StarComplex U) (EgorovAlgebra U Ω) c) ξ = c :=
  starSmoothEval_algebraMap U c (nearstandardSet_open_subset_starOpen U Ω ξ.2)

@[ext]
theorem egorovAlgebra_ext {Ω : Opens (EucSpace d)} {f g : EgorovAlgebra U Ω}
    (h : ∀ ξ : nearstandardSet U (Ω : Set (EucSpace d)),
      egorovEval U f ξ = egorovEval U g ξ) :
    f = g := by
  rcases mkEgorov_surjective U Ω f with ⟨f, rfl⟩
  rcases mkEgorov_surjective U Ω g with ⟨g, rfl⟩
  exact (mkEgorov_eq_iff U).mpr fun ξ hξ ↦ h ⟨ξ, hξ⟩

/-- Definition 3.1(5): Restriction of generalized functions in ${}^*\mathcal{E}(\Omega)$ along
an open inclusion $\mathcal{O} \subseteq \Omega$. -/
def starSmoothRestrict {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂) :
    StarSmoothMap U Ω₂ →ₐ[StarComplex U] StarSmoothMap U Ω₁ where
  toFun := Filter.Germ.map (SmoothMap.restrictCLM ℂ (F := ℂ) h)
  map_one' := by
    change ((fun _ : I ↦ SmoothMap.restrictCLM ℂ h (1 : SmoothMap Ω₂ ℂ)) :
      StarSmoothMap U Ω₁) = ((fun _ : I ↦ (1 : SmoothMap Ω₁ ℂ)) : StarSmoothMap U Ω₁)
    congr 1; ext i x; simp
  map_mul' f g := by
    induction f using Filter.Germ.inductionOn with
    | h f =>
      induction g using Filter.Germ.inductionOn with
      | h g =>
        change ((fun i ↦ SmoothMap.restrictCLM ℂ h (f i * g i)) : StarSmoothMap U Ω₁) =
          ((fun i ↦ SmoothMap.restrictCLM ℂ h (f i) * SmoothMap.restrictCLM ℂ h (g i)) :
            StarSmoothMap U Ω₁)
        congr 1; ext i x; simp
  map_zero' := by
    change ((fun _ : I ↦ SmoothMap.restrictCLM ℂ h (0 : SmoothMap Ω₂ ℂ)) :
      StarSmoothMap U Ω₁) = ((fun _ : I ↦ (0 : SmoothMap Ω₁ ℂ)) : StarSmoothMap U Ω₁)
    congr 1; ext i x; simp
  map_add' f g := by
    induction f using Filter.Germ.inductionOn with
    | h f =>
      induction g using Filter.Germ.inductionOn with
      | h g =>
        change ((fun i ↦ SmoothMap.restrictCLM ℂ h (f i + g i)) : StarSmoothMap U Ω₁) =
          ((fun i ↦ SmoothMap.restrictCLM ℂ h (f i) + SmoothMap.restrictCLM ℂ h (g i)) :
            StarSmoothMap U Ω₁)
        congr 1; ext i x; simp
  commutes' c := by
    induction c using Filter.Germ.inductionOn with
    | h c =>
      change ((fun i ↦ SmoothMap.restrictCLM ℂ h (algebraMap ℂ (SmoothMap Ω₂ ℂ) (c i))) :
        StarSmoothMap U Ω₁) =
        ((fun i ↦ algebraMap ℂ (SmoothMap Ω₁ ℂ) (c i)) : StarSmoothMap U Ω₁)
      congr 1; ext i x; simp [SmoothMap.algebraMap_apply]

@[simp]
theorem starSmoothRestrict_coe {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂)
    (f : I → SmoothMap Ω₂ ℂ) :
    starSmoothRestrict U h (f : StarSmoothMap U Ω₂) =
      ((fun i ↦ SmoothMap.restrictCLM ℂ h (f i)) : StarSmoothMap U Ω₁) := by
  rfl

@[simp]
theorem starSmoothEval_starSmoothRestrict {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂)
    (f : StarSmoothMap U Ω₂) {ξ : StarEuc U d} (hξ : ξ ∈ starOpen U Ω₁) :
    starSmoothEval U (starSmoothRestrict U h f) ξ = starSmoothEval U f ξ := by
  induction f using Filter.Germ.inductionOn with
  | h f =>
    induction ξ using Filter.Germ.inductionOn with
    | h x =>
      rw [starOpen_def] at hξ
      have hx : ∀ᶠ i in (U : Filter I), x i ∈ Ω₁ := (U.coe_mem_starSet x).mp hξ
      rw [starSmoothRestrict_coe, starSmoothEval_coe, starSmoothEval_coe, Filter.Germ.coe_eq]
      filter_upwards [hx] with i hi
      rw [SmoothMap.extend_apply_of_mem _ hi, SmoothMap.restrictCLM_apply,
        SmoothMap.extend_apply_of_mem _ (h hi)]

/-- Definition 3.1(5): Restriction $\widehat{f}\upharpoonright\mathcal{O} \in
\widehat{{}^*\mathcal{E}}(\mathcal{O})$ defined by $\widehat{f}\upharpoonright\mathcal{O} =
\widehat{f\upharpoonright{}^*\mathcal{O}}$ for an open subset $\mathcal{O} \subseteq \Omega$. -/
def egorovRestrict {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂) :
    EgorovAlgebra U Ω₂ →ₐ[StarComplex U] EgorovAlgebra U Ω₁ :=
  Ideal.Quotient.liftₐ (negligibleIdeal U Ω₂)
    ((mkEgorov U Ω₁).comp (starSmoothRestrict U h))
    fun f hf ↦ by
      rw [AlgHom.comp_apply, mkEgorov_eq_zero_iff, mem_negligibleIdeal_iff]
      intro ξ hξ
      rw [starSmoothEval_starSmoothRestrict U h f
        (nearstandardSet_open_subset_starOpen U Ω₁ hξ)]
      exact hf ξ (nearstandardSet_mono U h hξ)

@[simp]
theorem egorovRestrict_mk {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂) (f : StarSmoothMap U Ω₂) :
    egorovRestrict U h (mkEgorov U Ω₂ f) = mkEgorov U Ω₁ (starSmoothRestrict U h f) := by
  rfl

@[simp]
theorem egorovEval_egorovRestrict {Ω₁ Ω₂ : Opens (EucSpace d)} (h : Ω₁ ≤ Ω₂)
    (f : EgorovAlgebra U Ω₂) (ξ : nearstandardSet U (Ω₁ : Set (EucSpace d))) :
    egorovEval U (egorovRestrict U h f) ξ =
      egorovEval U f ⟨ξ.1, nearstandardSet_mono U h ξ.2⟩ := by
  rcases mkEgorov_surjective U Ω₂ f with ⟨f, rfl⟩
  exact starSmoothEval_starSmoothRestrict U h f
    (nearstandardSet_open_subset_starOpen U Ω₁ ξ.2)

/-- Definition 3.1(5): A generalized function $\widehat{f} \in \widehat{{}^*\mathcal{E}}(\Omega)$
vanishes on an open subset $\mathcal{O} \subseteq \Omega$ if
$\widehat{f}\upharpoonright\mathcal{O} = 0$ in $\widehat{{}^*\mathcal{E}}(\mathcal{O})$. -/
def EgorovVanishesOn {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω)
    (O : Opens (EucSpace d)) (hO : O ≤ Ω) : Prop :=
  egorovRestrict U hO f = 0

theorem egorovVanishesOn_def {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω)
    (O : Opens (EucSpace d)) (hO : O ≤ Ω) :
    EgorovVanishesOn U f O hO = (egorovRestrict U hO f = 0) := by
  rfl

@[simp]
theorem egorovVanishesOn_iff {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω)
    (O : Opens (EucSpace d)) (hO : O ≤ Ω) :
    EgorovVanishesOn U f O hO ↔ egorovRestrict U hO f = 0 :=
  Iff.rfl

/-- Definition 3.1(5): The support $\mathrm{supp}(\widehat{f})$ of
$\widehat{f} \in \widehat{{}^*\mathcal{E}}(\Omega)$ is the complement in $\Omega$ of the largest
open subset of $\Omega$ on which $\widehat{f}$ vanishes. -/
def egorovSupport {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω) : Set (EucSpace d) :=
  (Ω : Set (EucSpace d)) \
    ⋃ (O : Opens (EucSpace d)) (hO : O ≤ Ω) (_ : EgorovVanishesOn U f O hO),
      (O : Set (EucSpace d))

theorem egorovSupport_def {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω) :
    egorovSupport U f =
      (Ω : Set (EucSpace d)) \
        ⋃ (O : Opens (EucSpace d)) (hO : O ≤ Ω) (_ : EgorovVanishesOn U f O hO),
          (O : Set (EucSpace d)) := by
  rfl

/-- Non-standard integral $\int_{{}^*X} f(\xi)\,d\xi \in {}^*\mathbb{C}$ of
$f \in {}^*\mathcal{E}(\Omega)$ over a set $X \subseteq \mathbb{R}^d$. -/
def starSmoothIntegral {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω)
    (X : Set (EucSpace d)) : StarComplex U :=
  Filter.Germ.map (fun g : SmoothMap Ω ℂ ↦ ∫ x in X, g.extend x) f

theorem starSmoothIntegral_def {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω)
    (X : Set (EucSpace d)) :
    starSmoothIntegral U f X =
      Filter.Germ.map (fun g : SmoothMap Ω ℂ ↦ ∫ x in X, g.extend x) f := by
  rfl

@[simp]
theorem starSmoothIntegral_coe {Ω : Opens (EucSpace d)} (f : I → SmoothMap Ω ℂ)
    (X : Set (EucSpace d)) :
    starSmoothIntegral U (f : StarSmoothMap U Ω) X =
      ((fun i ↦ ∫ x in X, (f i).extend x) : StarComplex U) := by
  rfl

/-- Definition 3.1(6): Lebesgue integral $\int_X \widehat{f}(x)\,dx = \int_{{}^*X} f(\xi)\,d\xi$
of $\widehat{f} \in \widehat{{}^*\mathcal{E}}(\Omega)$ over a Lebesgue measurable subset
$X \subseteq \mathbb{R}^d$ whose closure is a compact subset of $\Omega$. -/
def egorovIntegral {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω)
    (X : Set (EucSpace d)) (hX : NullMeasurableSet X volume) (hK : IsCompact (closure X))
    (hKΩ : closure X ⊆ Ω) : StarComplex U :=
  Quotient.liftOn' f (fun g ↦ starSmoothIntegral U g X) fun g₁ g₂ h ↦ by
    have hmem : g₁ - g₂ ∈ negligibleIdeal U Ω :=
      (Submodule.quotientRel_def (negligibleIdeal U Ω)).mp h
    induction g₁ using Filter.Germ.inductionOn with
    | h g₁ =>
      induction g₂ using Filter.Germ.inductionOn with
      | h g₂ =>
        have hK_zero : ∀ ξ ∈ U.starSet (closure X),
            starSmoothEval U ((fun i ↦ g₁ i - g₂ i) : StarSmoothMap U Ω) ξ = 0 :=
          (mem_negligibleIdeal_iff_forall_compact U).mp hmem (closure X) hK hKΩ
        have hev : ∀ᶠ i in (U : Filter I), ∀ x ∈ closure X, (g₁ i - g₂ i).extend x = 0 :=
          (forall_starSet_starSmoothEval_eq_zero_iff U (fun i ↦ g₁ i - g₂ i) (closure X)).mp hK_zero
        change ((fun i ↦ ∫ x in X, (g₁ i).extend x) : StarComplex U) =
          ((fun i ↦ ∫ x in X, (g₂ i).extend x) : StarComplex U)
        rw [Filter.Germ.coe_eq]
        filter_upwards [hev] with i hi
        refine MeasureTheory.setIntegral_congr_fun₀ hX fun x hx ↦ ?_
        have hsub := hi x (subset_closure hx)
        rw [SmoothMap.extend_sub] at hsub
        exact sub_eq_zero.mp hsub

@[simp]
theorem egorovIntegral_mk {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω)
    (X : Set (EucSpace d)) (hX : NullMeasurableSet X volume) (hK : IsCompact (closure X))
    (hKΩ : closure X ⊆ Ω) :
    egorovIntegral U (mkEgorov U Ω f) X hX hK hKΩ = starSmoothIntegral U f X := by
  rfl

/-- Non-standard pairing $\int_{{}^*\Omega} f(\xi)\,{}^*\varphi(\xi)\,d\xi \in {}^*\mathbb{C}$
for $f \in {}^*\mathcal{E}(\Omega)$ and $\varphi \in \mathcal{D}(\Omega)$. -/
def starSmoothPairing {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω) (φ : 𝓓(Ω, ℂ)) :
    StarComplex U :=
  Filter.Germ.map (fun g : SmoothMap Ω ℂ ↦ ∫ x, g.extend x * φ x) f

theorem starSmoothPairing_def {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω) (φ : 𝓓(Ω, ℂ)) :
    starSmoothPairing U f φ =
      Filter.Germ.map (fun g : SmoothMap Ω ℂ ↦ ∫ x, g.extend x * φ x) f := by
  rfl

@[simp]
theorem starSmoothPairing_coe {Ω : Opens (EucSpace d)} (f : I → SmoothMap Ω ℂ) (φ : 𝓓(Ω, ℂ)) :
    starSmoothPairing U (f : StarSmoothMap U Ω) φ =
      ((fun i ↦ ∫ x, (f i).extend x * φ x) : StarComplex U) := by
  rfl

/-- Definition 3.1(7): The pairing $\langle \widehat{f}, \varphi \rangle =
\int_{{}^*\Omega} f(\xi)\,{}^*\varphi(\xi)\,d\xi$ between $\widehat{{}^*\mathcal{E}}(\Omega)$ and
$\mathcal{D}(\Omega)$. -/
def egorovPairing {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω) (φ : 𝓓(Ω, ℂ)) :
    StarComplex U :=
  Quotient.liftOn' f (fun g ↦ starSmoothPairing U g φ) fun g₁ g₂ h ↦ by
    have hmem : g₁ - g₂ ∈ negligibleIdeal U Ω :=
      (Submodule.quotientRel_def (negligibleIdeal U Ω)).mp h
    induction g₁ using Filter.Germ.inductionOn with
    | h g₁ =>
      induction g₂ using Filter.Germ.inductionOn with
      | h g₂ =>
        have hK : IsCompact (tsupport (φ : EucSpace d → ℂ)) := φ.hasCompactSupport
        have hKΩ : tsupport (φ : EucSpace d → ℂ) ⊆ Ω := φ.tsupport_subset
        have hK_zero : ∀ ξ ∈ U.starSet (tsupport (φ : EucSpace d → ℂ)),
            starSmoothEval U ((fun i ↦ g₁ i - g₂ i) : StarSmoothMap U Ω) ξ = 0 :=
          (mem_negligibleIdeal_iff_forall_compact U).mp hmem _ hK hKΩ
        have hev : ∀ᶠ i in (U : Filter I),
            ∀ x ∈ tsupport (φ : EucSpace d → ℂ), (g₁ i - g₂ i).extend x = 0 :=
          (forall_starSet_starSmoothEval_eq_zero_iff U (fun i ↦ g₁ i - g₂ i) _).mp hK_zero
        change ((fun i ↦ ∫ x, (g₁ i).extend x * φ x) : StarComplex U) =
          ((fun i ↦ ∫ x, (g₂ i).extend x * φ x) : StarComplex U)
        rw [Filter.Germ.coe_eq]
        filter_upwards [hev] with i hi
        congr 1; ext x
        by_cases hx : x ∈ tsupport (φ : EucSpace d → ℂ)
        · have hsub := hi x hx
          rw [SmoothMap.extend_sub] at hsub
          rw [sub_eq_zero.mp hsub]
        · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [hφ0]

@[simp]
theorem egorovPairing_mk {Ω : Opens (EucSpace d)} (f : StarSmoothMap U Ω) (φ : 𝓓(Ω, ℂ)) :
    egorovPairing U (mkEgorov U Ω f) φ = starSmoothPairing U f φ := by
  rfl

/-- Definition 3.1(8): Two generalized functions $\widehat{f}, \widehat{g} \in
\widehat{{}^*\mathcal{E}}(\Omega)$ are weakly equal or associated ($\widehat{f} \cong
\widehat{g}$) if $\langle \widehat{f}, \varphi \rangle = \langle \widehat{g}, \varphi \rangle$
for all $\varphi \in \mathcal{D}(\Omega)$. -/
def WeaklyEqual {Ω : Opens (EucSpace d)} (f g : EgorovAlgebra U Ω) : Prop :=
  ∀ φ : 𝓓(Ω, ℂ), egorovPairing U f φ = egorovPairing U g φ

theorem weaklyEqual_def {Ω : Opens (EucSpace d)} (f g : EgorovAlgebra U Ω) :
    WeaklyEqual U f g = (∀ φ : 𝓓(Ω, ℂ), egorovPairing U f φ = egorovPairing U g φ) := by
  rfl

@[simp]
theorem weaklyEqual_iff {Ω : Opens (EucSpace d)} (f g : EgorovAlgebra U Ω) :
    WeaklyEqual U f g ↔ ∀ φ : 𝓓(Ω, ℂ), egorovPairing U f φ = egorovPairing U g φ :=
  Iff.rfl

@[refl]
theorem WeaklyEqual.refl {Ω : Opens (EucSpace d)} (f : EgorovAlgebra U Ω) :
    WeaklyEqual U f f :=
  fun _ ↦ rfl

@[symm]
theorem WeaklyEqual.symm {Ω : Opens (EucSpace d)} {f g : EgorovAlgebra U Ω}
    (h : WeaklyEqual U f g) : WeaklyEqual U g f :=
  fun φ ↦ (h φ).symm

@[trans]
theorem WeaklyEqual.trans {Ω : Opens (EucSpace d)} {f g k : EgorovAlgebra U Ω}
    (h₁ : WeaklyEqual U f g) (h₂ : WeaklyEqual U g k) : WeaklyEqual U f k :=
  fun φ ↦ (h₁ φ).trans (h₂ φ)

/-- The canonical embedding $f \mapsto {}^*f$ of $\mathcal{E}(\Omega)$ into
${}^*\mathcal{E}(\Omega)$ as a $\mathbb{C}$-algebra homomorphism. -/
def starSmoothOfStandard (Ω : Opens (EucSpace d)) :
    SmoothMap Ω ℂ →ₐ[ℂ] StarSmoothMap U Ω where
  toFun f := (f : StarSmoothMap U Ω)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem starSmoothOfStandard_apply (Ω : Opens (EucSpace d)) (f : SmoothMap Ω ℂ) :
    starSmoothOfStandard U Ω f = (f : StarSmoothMap U Ω) := by
  rfl

/-- Definition 3.1(9): The standard embedding $\sigma : \mathcal{E}(\Omega) \to
\widehat{{}^*\mathcal{E}}(\Omega)$ defined by $\sigma(f) = \widehat{{}^*f}$. -/
def sigmaEmbedding (Ω : Opens (EucSpace d)) :
    SmoothMap Ω ℂ →ₐ[ℂ] EgorovAlgebra U Ω where
  toFun f := mkEgorov U Ω (f : StarSmoothMap U Ω)
  map_one' := map_one (mkEgorov U Ω)
  map_mul' f g := map_mul (mkEgorov U Ω) (f : StarSmoothMap U Ω) (g : StarSmoothMap U Ω)
  map_zero' := map_zero (mkEgorov U Ω)
  map_add' f g := map_add (mkEgorov U Ω) (f : StarSmoothMap U Ω) (g : StarSmoothMap U Ω)
  commutes' _ := rfl

theorem sigmaEmbedding_def (Ω : Opens (EucSpace d)) (f : SmoothMap Ω ℂ) :
    sigmaEmbedding U Ω f = mkEgorov U Ω (f : StarSmoothMap U Ω) := by
  rfl

@[simp]
theorem sigmaEmbedding_apply (Ω : Opens (EucSpace d)) (f : SmoothMap Ω ℂ) :
    sigmaEmbedding U Ω f = mkEgorov U Ω (f : StarSmoothMap U Ω) := by
  rfl

theorem egorovEval_sigmaEmbedding {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ) (x : Ω) :
    egorovEval U (sigmaEmbedding U Ω f) ⟨(x.1 : StarEuc U d), const_mem_nearstandardSet U x.2⟩ =
      (f x : StarComplex U) := by
  simp

theorem egorovPairing_sigmaEmbedding {Ω : Opens (EucSpace d)} (f : SmoothMap Ω ℂ)
    (φ : 𝓓(Ω, ℂ)) :
    egorovPairing U (sigmaEmbedding U Ω f) φ =
      ((∫ x, f.extend x * φ x : ℂ) : StarComplex U) := by
  rfl

end Papers.arxiv_2403_07206
