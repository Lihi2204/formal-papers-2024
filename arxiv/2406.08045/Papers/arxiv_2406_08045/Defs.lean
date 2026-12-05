module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Bocchi, Massimo Ferri, Patrizio
   Frosini, "A novel approach to graph distinction through GENEOs and permutants",
   arXiv:2406.08045 (v1), https://arxiv.org/abs/2406.08045, DOI:
   https://doi.org/10.1038/s41598-025-90152-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# GENEOs, Permutants, and Natural Pseudo-Distance

Core definitions and general operator theorems from the first subsection of Methods in
Bocchi, Ferri, and Frosini (`arXiv:2406.08045v1`), formalized on Mathlib's bounded continuous
function spaces `X →ᵇ ℝ` endowed with the supremum (`L∞`) norm.

## Main declarations

- `pullbackAction`, `compDiscrete`: right pullback of bounded functions along group actions and
  maps between discrete spaces.
- `IsGeneo`: Group Equivariant Non-Expansive Operator (`def:geneo`).
- `IsGeneo.id`, `IsGeneo.comp`, `supNormObserver`, `supNormObserver_isGeneo`,
  `IsGeneo.finsetSup`: identity, composition, supremum-norm observer, and finite maximum closure
  of GENEOs.
- `IsPermutant`: generalized permutant with respect to a group homomorphism (`def:genperm`).
- `permutantOperator`, `permutantOperator_isGeneo`: GENEO induced by a non-empty permutant
  (`prop:geneogenperm`, `eqn:geneogenperm`).
- `naturalPseudoDist`: natural pseudo-distance associated to a subgroup (`def:natdist`,
  `eqn:natsdist`).

## Source correspondence

- `def:geneo` (`sections/methods.tex:9-16`)
- `def:genperm` (`sections/methods.tex:20-23`)
- `prop:geneogenperm`, `eqn:geneogenperm` (`sections/methods.tex:27-35`)
- `def:natdist`, `eqn:natsdist` (`sections/methods.tex:45-52`)
-/

public section

namespace Papers.arxiv_2406_08045

open BoundedContinuousFunction

section Pullback

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Right pullback of a bounded function `φ : X →ᵇ ℝ` along a map `h : Y → X`,
corresponding to `φ ∘ h` on discrete domains. -/
@[expose]
noncomputable def compDiscrete [DiscreteTopology Y] (φ : X →ᵇ ℝ) (h : Y → X) : Y →ᵇ ℝ :=
  mkOfDiscrete (fun y ↦ φ (h y)) (2 * ‖φ‖) fun y₁ y₂ ↦ by
    calc
      dist (φ (h y₁)) (φ (h y₂)) ≤ ‖φ (h y₁)‖ + ‖φ (h y₂)‖ := dist_le_norm_add_norm _ _
      _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (norm_coe_le_norm φ (h y₁)) (norm_coe_le_norm φ (h y₂))
      _ = 2 * ‖φ‖ := (two_mul _).symm

theorem compDiscrete_def [DiscreteTopology Y] (φ : X →ᵇ ℝ) (h : Y → X) :
    compDiscrete φ h = mkOfDiscrete (fun y ↦ φ (h y)) (2 * ‖φ‖) (fun y₁ y₂ ↦ by
      calc
        dist (φ (h y₁)) (φ (h y₂)) ≤ ‖φ (h y₁)‖ + ‖φ (h y₂)‖ := dist_le_norm_add_norm _ _
        _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (norm_coe_le_norm φ (h y₁)) (norm_coe_le_norm φ (h y₂))
        _ = 2 * ‖φ‖ := (two_mul _).symm) := rfl

@[simp]
theorem compDiscrete_apply [DiscreteTopology Y] (φ : X →ᵇ ℝ) (h : Y → X) (y : Y) :
    compDiscrete φ h y = φ (h y) := rfl

@[simp]
theorem compDiscrete_zero [DiscreteTopology Y] (h : Y → X) :
    compDiscrete (0 : X →ᵇ ℝ) h = 0 := by
  ext y
  rfl

@[simp]
theorem compDiscrete_add [DiscreteTopology Y] (φ₁ φ₂ : X →ᵇ ℝ) (h : Y → X) :
    compDiscrete (φ₁ + φ₂) h = compDiscrete φ₁ h + compDiscrete φ₂ h := by
  ext y
  rfl

@[simp]
theorem compDiscrete_sub [DiscreteTopology Y] (φ₁ φ₂ : X →ᵇ ℝ) (h : Y → X) :
    compDiscrete (φ₁ - φ₂) h = compDiscrete φ₁ h - compDiscrete φ₂ h := by
  ext y
  rfl

@[simp]
theorem compDiscrete_smul [DiscreteTopology Y] (c : ℝ) (φ : X →ᵇ ℝ) (h : Y → X) :
    compDiscrete (c • φ) h = c • compDiscrete φ h := by
  ext y
  rfl

theorem norm_compDiscrete_le [DiscreteTopology Y] (φ : X →ᵇ ℝ) (h : Y → X) :
    ‖compDiscrete φ h‖ ≤ ‖φ‖ := by
  rw [norm_le (norm_nonneg φ)]
  intro y
  exact norm_coe_le_norm φ (h y)

/-- Right pullback of `φ : X →ᵇ ℝ` by an element `g : G` acting on `X`, corresponding to
`φ ∘ g`. -/
@[expose]
noncomputable def pullbackAction [DiscreteTopology X] {G : Type*} [Group G] [MulAction G X]
    (g : G) (φ : X →ᵇ ℝ) : X →ᵇ ℝ :=
  compDiscrete φ (fun x ↦ g • x)

theorem pullbackAction_def [DiscreteTopology X] {G : Type*} [Group G] [MulAction G X]
    (g : G) (φ : X →ᵇ ℝ) :
    pullbackAction g φ = compDiscrete φ (fun x ↦ g • x) := rfl

@[simp]
theorem pullbackAction_apply [DiscreteTopology X] {G : Type*} [Group G] [MulAction G X]
    (g : G) (φ : X →ᵇ ℝ) (x : X) :
    pullbackAction g φ x = φ (g • x) := rfl

@[simp]
theorem pullbackAction_one [DiscreteTopology X] {G : Type*} [Group G] [MulAction G X]
    (φ : X →ᵇ ℝ) :
    pullbackAction (1 : G) φ = φ := by
  ext x
  simp

theorem pullbackAction_mul [DiscreteTopology X] {G : Type*} [Group G] [MulAction G X]
    (g₁ g₂ : G) (φ : X →ᵇ ℝ) :
    pullbackAction (g₁ * g₂) φ = pullbackAction g₂ (pullbackAction g₁ φ) := by
  ext x
  simp [mul_smul]

@[simp]
theorem pullbackAction_sub [DiscreteTopology X] {G : Type*} [Group G] [MulAction G X]
    (g : G) (φ₁ φ₂ : X →ᵇ ℝ) :
    pullbackAction g (φ₁ - φ₂) = pullbackAction g φ₁ - pullbackAction g φ₂ := by
  ext x
  rfl

@[simp]
theorem norm_pullbackAction [DiscreteTopology X] {G : Type*} [Group G] [MulAction G X]
    (g : G) (φ : X →ᵇ ℝ) :
    ‖pullbackAction g φ‖ = ‖φ‖ := by
  apply le_antisymm
  · exact norm_compDiscrete_le φ (fun x ↦ g • x)
  · rw [norm_le (norm_nonneg _)]
    intro x
    have hx : φ x = pullbackAction g φ (g⁻¹ • x) := by simp
    rw [hx]
    exact norm_coe_le_norm (pullbackAction g φ) (g⁻¹ • x)

/-- A subset `Φ ⊆ X →ᵇ ℝ` is preserved under the right pullback action of `G`. -/
@[expose]
def IsActionInvariant [DiscreteTopology X] (G : Type*) [Group G] [MulAction G X]
    (Φ : Set (X →ᵇ ℝ)) : Prop :=
  ∀ g : G, ∀ φ ∈ Φ, pullbackAction g φ ∈ Φ

end Pullback

section Geneo

variable {X Y Z : Type*}
  [TopologicalSpace X] [DiscreteTopology X]
  [TopologicalSpace Y] [DiscreteTopology Y]
  [TopologicalSpace Z] [DiscreteTopology Z]
  {G K L : Type*} [Group G] [Group K] [Group L]
  [MulAction G X] [MulAction K Y] [MulAction L Z]

/-- A Group Equivariant Non-Expansive Operator (GENEO) from `(Φ, G)` to `(Ψ, K)` with respect
to a group homomorphism `T : G →* K` (`def:geneo`). -/
structure IsGeneo (Φ : Set (X →ᵇ ℝ)) (Ψ : Set (Y →ᵇ ℝ)) (T : G →* K)
    (F : (X →ᵇ ℝ) → (Y →ᵇ ℝ)) : Prop where
  /-- `F` maps the domain subset `Φ` into the codomain subset `Ψ`. -/
  maps_to : ∀ φ ∈ Φ, F φ ∈ Ψ
  /-- Equivariance: `F(φ ∘ g) = F(φ) ∘ T(g)` for all `φ ∈ Φ` and `g ∈ G`. -/
  equivariant : ∀ g : G, ∀ φ ∈ Φ, F (pullbackAction g φ) = pullbackAction (T g) (F φ)
  /-- Non-expansiveness in the `L∞` norm on `Φ`. -/
  nonexpansive : ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, ‖F φ₁ - F φ₂‖ ≤ ‖φ₁ - φ₂‖

/-- The identity operator on `(Φ, G)` is a GENEO with respect to `MonoidHom.id G`. -/
theorem IsGeneo.id (Φ : Set (X →ᵇ ℝ)) :
    IsGeneo (G := G) (K := G) Φ Φ (MonoidHom.id G) id where
  maps_to _ hφ := hφ
  equivariant _ _ _ := rfl
  nonexpansive _ _ _ _ := le_rfl

/-- Composition of two GENEOs is a GENEO with respect to the composed homomorphism. -/
theorem IsGeneo.comp {Φ : Set (X →ᵇ ℝ)} {Ψ : Set (Y →ᵇ ℝ)} {Ξ : Set (Z →ᵇ ℝ)}
    {T₁ : G →* K} {T₂ : K →* L}
    {F₁ : (X →ᵇ ℝ) → (Y →ᵇ ℝ)} {F₂ : (Y →ᵇ ℝ) → (Z →ᵇ ℝ)}
    (hF₁ : IsGeneo Φ Ψ T₁ F₁) (hF₂ : IsGeneo Ψ Ξ T₂ F₂) :
    IsGeneo Φ Ξ (T₂.comp T₁) (F₂ ∘ F₁) where
  maps_to φ hφ := hF₂.maps_to (F₁ φ) (hF₁.maps_to φ hφ)
  equivariant g φ hφ := by
    simp only [Function.comp_apply, MonoidHom.comp_apply]
    rw [hF₁.equivariant g φ hφ, hF₂.equivariant (T₁ g) (F₁ φ) (hF₁.maps_to φ hφ)]
  nonexpansive φ₁ hφ₁ φ₂ hφ₂ :=
    (hF₂.nonexpansive (F₁ φ₁) (hF₁.maps_to φ₁ hφ₁) (F₁ φ₂) (hF₁.maps_to φ₂ hφ₂)).trans
      (hF₁.nonexpansive φ₁ hφ₁ φ₂ hφ₂)

/-- The supremum-norm observer `ψ ↦ ‖ψ‖` viewed as an operator into bounded functions on the
singleton `Unit`, used in the construction of the aggregated GENEO (`sections/methods.tex:225`). -/
@[expose]
noncomputable def supNormObserver (ψ : Y →ᵇ ℝ) : Unit →ᵇ ℝ :=
  const Unit ‖ψ‖

omit [DiscreteTopology Y] in
@[simp]
theorem supNormObserver_apply (ψ : Y →ᵇ ℝ) (u : Unit) :
    supNormObserver ψ u = ‖ψ‖ := rfl

/-- `supNormObserver` is a GENEO from `(Ψ, K)` to `(Set.univ, Unit)` with respect to the
trivial homomorphism `1 : K →* Unit`. -/
theorem supNormObserver_isGeneo (Ψ : Set (Y →ᵇ ℝ)) :
    IsGeneo (G := K) (K := Unit) Ψ Set.univ 1 supNormObserver where
  maps_to _ _ := Set.mem_univ _
  equivariant k ψ _ := by
    ext u
    simp
  nonexpansive ψ₁ _ ψ₂ _ := by
    rw [norm_le (norm_nonneg (ψ₁ - ψ₂))]
    intro u
    simp only [sub_apply, supNormObserver_apply, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le ψ₁ ψ₂

/-- Pointwise maximum over a non-empty finite family of real-valued functions on a singleton
`Unit`, preserving the GENEO property (`sections/methods.tex:227-228`). -/
theorem IsGeneo.finsetSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (Φ : Set (X →ᵇ ℝ)) (T : G →* K) (F : ι → (X →ᵇ ℝ) → Unit →ᵇ ℝ)
    (hF : ∀ i ∈ s, IsGeneo Φ Set.univ T (F i)) :
    IsGeneo Φ Set.univ T (fun φ ↦ const Unit (s.sup' hs fun i ↦ F i φ ())) where
  maps_to _ _ := Set.mem_univ _
  equivariant g φ hφ := by
    ext u
    simp only [pullbackAction_apply, const_apply]
    exact Finset.sup'_congr hs rfl fun i hi ↦
      DFunLike.congr_fun ((hF i hi).equivariant g φ hφ) ()
  nonexpansive φ₁ hφ₁ φ₂ hφ₂ := by
    rw [norm_le (norm_nonneg (φ₁ - φ₂))]
    intro u
    simp only [sub_apply, const_apply, Real.norm_eq_abs, abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
      intro i hi
      have hle : F i φ₁ () - F i φ₂ () ≤ ‖φ₁ - φ₂‖ := by
        have h1 : |F i φ₁ () - F i φ₂ ()| ≤ ‖F i φ₁ - F i φ₂‖ :=
          norm_coe_le_norm (F i φ₁ - F i φ₂) ()
        exact (le_abs_self _).trans (h1.trans ((hF i hi).nonexpansive φ₁ hφ₁ φ₂ hφ₂))
      have h2 : F i φ₂ () ≤ s.sup' hs fun j ↦ F j φ₂ () := Finset.le_sup' (fun j ↦ F j φ₂ ()) hi
      linarith
    · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
      intro i hi
      have hle : F i φ₂ () - F i φ₁ () ≤ ‖φ₁ - φ₂‖ := by
        have h1 : |F i φ₂ () - F i φ₁ ()| ≤ ‖F i φ₂ - F i φ₁‖ :=
          norm_coe_le_norm (F i φ₂ - F i φ₁) ()
        rw [norm_sub_rev] at h1
        exact (le_abs_self _).trans (h1.trans ((hF i hi).nonexpansive φ₁ hφ₁ φ₂ hφ₂))
      have h2 : F i φ₁ () ≤ s.sup' hs fun j ↦ F j φ₁ () := Finset.le_sup' (fun j ↦ F j φ₁ ()) hi
      linarith

end Geneo

section Permutant

variable {X Y : Type*}
  [TopologicalSpace X] [DiscreteTopology X]
  [TopologicalSpace Y] [DiscreteTopology Y]
  {G K : Type*} [Group G] [Group K]
  [MulAction G X] [MulAction K Y]

/-- A finite set `H` of maps `Y → X` is a (generalized) permutant with respect to a group
homomorphism `T : G →* K` if for every `g : G` and `h ∈ H`, the conjugated map
`y ↦ g • h (T g⁻¹ • y)` belongs to `H` (`def:genperm`). -/
@[expose]
def IsPermutant (T : G →* K) (H : Finset (Y → X)) : Prop :=
  ∀ g : G, ∀ h ∈ H, (fun y ↦ g • h (T g⁻¹ • y)) ∈ H

/-- The operator `F_H(φ) = (1 / C) • ∑ h ∈ H, φ ∘ h` induced by a finite set `H` of maps
`Y → X` and normalizing constant `C` (`eqn:geneogenperm`). -/
@[expose]
noncomputable def permutantOperator (H : Finset (Y → X)) (C : ℝ) (φ : X →ᵇ ℝ) : Y →ᵇ ℝ :=
  (1 / C) • ∑ h ∈ H, compDiscrete φ h

omit [DiscreteTopology X] in
theorem permutantOperator_def (H : Finset (Y → X)) (C : ℝ) (φ : X →ᵇ ℝ) :
    permutantOperator H C φ = (1 / C) • ∑ h ∈ H, compDiscrete φ h := rfl

omit [DiscreteTopology X] in
@[simp]
theorem permutantOperator_apply (H : Finset (Y → X)) (C : ℝ) (φ : X →ᵇ ℝ) (y : Y) :
    permutantOperator H C φ y = (1 / C) * ∑ h ∈ H, φ (h y) := by
  simp [permutantOperator, smul_apply, sum_apply]

/-- If `H` is a non-empty permutant for `T : G →* K`, `C ≥ |H|`, and `F_H` maps `Φ` into `Ψ`,
then `F_H` is a GENEO from `(Φ, G)` to `(Ψ, K)` (`prop:geneogenperm`). -/
theorem permutantOperator_isGeneo
    {Φ : Set (X →ᵇ ℝ)} {Ψ : Set (Y →ᵇ ℝ)} {T : G →* K}
    {H : Finset (Y → X)} {C : ℝ}
    (hH_ne : H.Nonempty) (hH : IsPermutant T H)
    (hC : (H.card : ℝ) ≤ C)
    (hmaps : ∀ φ ∈ Φ, permutantOperator H C φ ∈ Ψ) :
    IsGeneo Φ Ψ T (permutantOperator H C) where
  maps_to := hmaps
  equivariant g φ _ := by
    ext y
    simp only [permutantOperator_apply, pullbackAction_apply]
    congr 1
    refine Finset.sum_bij (fun h _ ↦ fun z ↦ g • h (T g⁻¹ • z)) ?_ ?_ ?_ ?_
    · intro h hh
      exact hH g h hh
    · intro h₁ _ h₂ _ heq
      funext z
      have hz := congr_fun heq (T g • z)
      exact MulAction.injective g (by simpa using hz)
    · intro h' hh'
      refine ⟨fun z ↦ g⁻¹ • h' (T g • z), ?_, ?_⟩
      · simpa using hH g⁻¹ h' hh'
      · funext z
        simp
    · intro h _
      simp
  nonexpansive φ₁ _ φ₂ _ := by
    have hcard_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH_ne.card_pos
    have hC_pos : 0 < C := lt_of_lt_of_le hcard_pos hC
    rw [norm_le (norm_nonneg (φ₁ - φ₂))]
    intro y
    simp only [sub_apply, permutantOperator_apply, Real.norm_eq_abs]
    have hdiff : (1 / C) * ∑ h ∈ H, φ₁ (h y) - (1 / C) * ∑ h ∈ H, φ₂ (h y) =
        (1 / C) * ∑ h ∈ H, (φ₁ - φ₂) (h y) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hC_pos)]
    calc
      (1 / C) * |∑ h ∈ H, (φ₁ - φ₂) (h y)|
        ≤ (1 / C) * ∑ h ∈ H, |(φ₁ - φ₂) (h y)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / C) * ∑ _h ∈ H, ‖φ₁ - φ₂‖ := by
          gcongr with h _
          exact norm_coe_le_norm (φ₁ - φ₂) (h y)
      _ = ((H.card : ℝ) / C) * ‖φ₁ - φ₂‖ := by
          simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          ring
      _ ≤ 1 * ‖φ₁ - φ₂‖ := by
          gcongr
          exact (div_le_one hC_pos).mpr hC
      _ = ‖φ₁ - φ₂‖ := one_mul _

end Permutant

section NaturalPseudoDist

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
  {G : Type*} [Group G] [MulAction G X]

/-- The natural pseudo-distance `d_L(φ₁, φ₂) = inf_{g ∈ L} ‖φ₁ - φ₂ ∘ g‖_∞` associated to a
subgroup `L ≤ G` (`def:natdist`, `eqn:natsdist`). -/
@[expose]
noncomputable def naturalPseudoDist (L : Subgroup G) (φ₁ φ₂ : X →ᵇ ℝ) : ℝ :=
  sInf (Set.range fun g : L ↦ ‖φ₁ - pullbackAction (g : G) φ₂‖)

theorem naturalPseudoDist_def (L : Subgroup G) (φ₁ φ₂ : X →ᵇ ℝ) :
    naturalPseudoDist L φ₁ φ₂ =
      sInf (Set.range fun g : L ↦ ‖φ₁ - pullbackAction (g : G) φ₂‖) := rfl

theorem naturalPseudoDist_nonneg (L : Subgroup G) (φ₁ φ₂ : X →ᵇ ℝ) :
    0 ≤ naturalPseudoDist L φ₁ φ₂ := by
  apply Real.sInf_nonneg
  rintro _ ⟨g, rfl⟩
  exact norm_nonneg _

theorem naturalPseudoDist_le_norm_sub_action (L : Subgroup G) (φ₁ φ₂ : X →ᵇ ℝ) (g : L) :
    naturalPseudoDist L φ₁ φ₂ ≤ ‖φ₁ - pullbackAction (g : G) φ₂‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact norm_nonneg _
  · exact ⟨g, rfl⟩

theorem naturalPseudoDist_le_norm_sub (L : Subgroup G) (φ₁ φ₂ : X →ᵇ ℝ) :
    naturalPseudoDist L φ₁ φ₂ ≤ ‖φ₁ - φ₂‖ := by
  have h := naturalPseudoDist_le_norm_sub_action L φ₁ φ₂ 1
  simpa using h

theorem naturalPseudoDist_self (L : Subgroup G) (φ : X →ᵇ ℝ) :
    naturalPseudoDist L φ φ = 0 :=
  le_antisymm (by simpa using naturalPseudoDist_le_norm_sub L φ φ)
    (naturalPseudoDist_nonneg L φ φ)

theorem naturalPseudoDist_symm (L : Subgroup G) (φ₁ φ₂ : X →ᵇ ℝ) :
    naturalPseudoDist L φ₁ φ₂ = naturalPseudoDist L φ₂ φ₁ := by
  suffices h : ∀ ψ₁ ψ₂ : X →ᵇ ℝ, naturalPseudoDist L ψ₁ ψ₂ ≤ naturalPseudoDist L ψ₂ ψ₁ from
    le_antisymm (h φ₁ φ₂) (h φ₂ φ₁)
  intro ψ₁ ψ₂
  refine le_csInf ⟨‖ψ₂ - ψ₁‖, ⟨1, by simp⟩⟩ ?_
  rintro _ ⟨g, rfl⟩
  have hle := naturalPseudoDist_le_norm_sub_action L ψ₁ ψ₂ g⁻¹
  have hnorm : ‖ψ₁ - pullbackAction ((g⁻¹ : L) : G) ψ₂‖ = ‖ψ₂ - pullbackAction (g : G) ψ₁‖ := by
    have hact : pullbackAction (g : G) (ψ₁ - pullbackAction ((g⁻¹ : L) : G) ψ₂) =
        pullbackAction (g : G) ψ₁ - ψ₂ := by
      ext x
      simp [← mul_smul]
    calc
      ‖ψ₁ - pullbackAction ((g⁻¹ : L) : G) ψ₂‖
        = ‖pullbackAction (g : G) (ψ₁ - pullbackAction ((g⁻¹ : L) : G) ψ₂)‖ :=
          (norm_pullbackAction (g : G) _).symm
      _ = ‖pullbackAction (g : G) ψ₁ - ψ₂‖ := by rw [hact]
      _ = ‖ψ₂ - pullbackAction (g : G) ψ₁‖ := norm_sub_rev _ _
  exact hle.trans_eq hnorm

theorem naturalPseudoDist_triangle (L : Subgroup G) (φ₁ φ₂ φ₃ : X →ᵇ ℝ) :
    naturalPseudoDist L φ₁ φ₃ ≤ naturalPseudoDist L φ₁ φ₂ + naturalPseudoDist L φ₂ φ₃ := by
  rw [← sub_le_iff_le_add']
  refine le_csInf ⟨‖φ₂ - φ₃‖, ⟨1, by simp⟩⟩ ?_
  rintro _ ⟨g₂, rfl⟩
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine le_csInf ⟨‖φ₁ - φ₂‖, ⟨1, by simp⟩⟩ ?_
  rintro _ ⟨g₁, rfl⟩
  rw [sub_le_iff_le_add]
  have hle := naturalPseudoDist_le_norm_sub_action L φ₁ φ₃ (g₂ * g₁)
  have hact : pullbackAction ((g₂ * g₁ : L) : G) φ₃ =
      pullbackAction (g₁ : G) (pullbackAction (g₂ : G) φ₃) := by
    ext x
    simp [mul_smul]
  have htri : ‖φ₁ - pullbackAction ((g₂ * g₁ : L) : G) φ₃‖ ≤
      ‖φ₁ - pullbackAction (g₁ : G) φ₂‖ + ‖φ₂ - pullbackAction (g₂ : G) φ₃‖ := by
    rw [hact]
    calc
      ‖φ₁ - pullbackAction (g₁ : G) (pullbackAction (g₂ : G) φ₃)‖
        ≤ ‖φ₁ - pullbackAction (g₁ : G) φ₂‖ +
            ‖pullbackAction (g₁ : G) φ₂ - pullbackAction (g₁ : G) (pullbackAction (g₂ : G) φ₃)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖φ₁ - pullbackAction (g₁ : G) φ₂‖ +
            ‖pullbackAction (g₁ : G) (φ₂ - pullbackAction (g₂ : G) φ₃)‖ := by
          rw [pullbackAction_sub]
      _ = ‖φ₁ - pullbackAction (g₁ : G) φ₂‖ + ‖φ₂ - pullbackAction (g₂ : G) φ₃‖ := by
          rw [norm_pullbackAction]
  exact hle.trans htri

end NaturalPseudoDist

end Papers.arxiv_2406_08045
