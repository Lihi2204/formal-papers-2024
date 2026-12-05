module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiu Sun, Qianwen Zhu, "Non-abelian
   extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences",
   arXiv:2404.02752, https://arxiv.org/abs/2404.02752. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02752.AutomorphismInducibility

/-!
# Wells Exact Sequences for Relative Rota–Baxter Lie Algebras

This module formalizes Section 5 of `arXiv:2404.02752` (`Ws.tex:1167-1315`) under standard Lean
axioms only: the pointed non-abelian Wells map `W` (`wellsMapOfSection`, `wellsMap`), Theorem
`Wm3` on the four-term pointed exact sequence for `Aut_B^A(E) → Aut_B(E) → Aut(A) × Aut(B) →
ℋ²_nab(𝒜, ℬ)` (`autRelativeSub`, `wells_exact_wellsMapOfSection`,
`wells_exact_wellsMap_eq_extensionClass`), the abelian group / `R`-submodule of non-abelian
`1`-cocycles `𝒵¹_nab(𝒜, ℬ)` (`nonAbelianOneCocycle`), Proposition `Wm4` identifying
`Ker K ≃ 𝒵¹_nab(𝒜, ℬ)` (`kerAutInduceHom`, `kerAutInduceEquivOneCocycle`), Theorem `Wm5`
(`wells_nonAbelian_exact_seq`, `wells_nonAbelian_exact_seq_of_projective`), and the abelian
specialization (`nonAbelianOneCocycle_eq_oneCocycle`, `abelianWellsMapOfSection`,
`wells_abelian_exact_seq`, `abelianWellsMap`, `wells_abelian_exact_seq_of_projective`).

## Source correspondence

In `Ws.tex`:
* `W1` (`Ws.tex:1181-1189`): `wellsMapOfSection`, `wellsMapOfSection_eq_of_section`,
  `wellsMap`, `wellsMap_eq_wellsMapOfSection`.
* `Thm Wm3` (`Ws.tex:1191-1212`): `autRelativeSub`, `autRelativeSub_incl_injective`,
  `autRelativeSub_incl_range`, `wells_exact_wellsMapOfSection`,
  `wells_exact_wellsMap_eq_extensionClass`, `wells_exact_ker_autInduceHom`.
* `W5` (`Ws.tex:1224-1232`): `nonAbelianOneCocycle`, `mem_nonAbelianOneCocycle_iff`,
  `mem_nonAbelianOneCocycle_iff_eqs`, `nonAbelianOneCocycle_eq_of_equiv`.
* `Prop Wm4`, `W6`–`W8` (`Ws.tex:1233-1288`): `kerAutInduceHom`, `kerAutInduceHom_apply_fst`,
  `kerAutInduceHom_apply_snd`, `kerAutInduceEquivOneCocycle`, `nonAbelianOneCocycleToAutSub`.
* `Thm Wm5` (`Ws.tex:1290-1302`): `wells_nonAbelian_exact_seq`,
  `wells_nonAbelian_exact_seq_of_projective`.
* `Ws.tex:1306-1315`: `nonAbelianOneCocycle_eq_oneCocycle`, `abelianAutInduceHomOfSection`,
  `abelianWellsMapOfSection`, `abelianWellsMapOfSection_eq_zero_iff`, `wells_abelian_exact_seq`,
  `abelianRep`, `abelianAutInduceHom`, `abelianWellsMap`, `abelianWellsMap_eq_zero_iff`,
  `wells_abelian_exact_seq_of_projective`.

## Formalization Notes

* `Ws.tex:1183-1187` (`W1`): the paper defines `W(α, β)` by subtracting the reference
  `2`-cocycle inside `ℋ²_nab(𝒜, ℬ)`. In the non-abelian setting, `NonAbelianSecondCohomology`
  is a pointed set with basepoint `[ℰ] = E.extensionClass` rather than an abelian group, and
  componentwise differences of non-abelian `2`-cocycles generally fail the derivation and cocycle
  identities `(L2)`–`(L9)`. We formalize `W` as the pointed Wells map
  `p ↦ NonAbelianSecondCohomology.act p.1 p.2 E.extensionClass` (and section-based
  `nonAbelianSecondCohomologyMk ((cocycleOfSection E sec).act p.1 p.2)`), whose fiber over the
  distinguished class `E.extensionClass` equals `Set.range (autInduceHom E)`.
-/

public section

namespace Papers.arxiv_2404_02752

open LieAlgebra.RelRotaBaxter LieAlgebra.RelRotaBaxter.Cohomology

section PointedWellsMap

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- Section-based pointed non-abelian Wells map, sending `(α, β)` to the cohomology class of
`(cocycleOfSection E sec).act α β` in `NonAbelianSecondCohomology T S`. -/
noncomputable def wellsMapOfSection [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : Equiv T T × Equiv S S) : NonAbelianSecondCohomology T S :=
  nonAbelianSecondCohomologyMk ((cocycleOfSection E sec).act p.1 p.2)

theorem wellsMapOfSection_def [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : Equiv T T × Equiv S S) :
    wellsMapOfSection E sec p =
      nonAbelianSecondCohomologyMk ((cocycleOfSection E sec).act p.1 p.2) := by
  rfl

/-- Independence of `wellsMapOfSection` with respect to the choice of linear section. -/
theorem wellsMapOfSection_eq_of_section [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E) (p : Equiv T T × Equiv S S) :
    wellsMapOfSection E sec₁ p = wellsMapOfSection E sec₂ p := by
  rw [wellsMapOfSection_def, wellsMapOfSection_def, nonAbelianSecondCohomologyMk_eq_iff]
  exact NonAbelianTwoCocycle.act_equiv_of_equiv (cocycleOfSection_equiv E sec₁ sec₂) p.1 p.2

/-- Pointed non-abelian Wells map `W : Aut(A) × Aut(B) → ℋ²_nab(𝒜, ℬ)` over projective modules
(in particular, over any field), acting on `E.extensionClass`. -/
noncomputable def wellsMap [Module.Projective R A] [Module.Projective R V] [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) (p : Equiv T T × Equiv S S) :
    NonAbelianSecondCohomology T S :=
  NonAbelianSecondCohomology.act p.1 p.2 E.extensionClass

theorem wellsMap_def [Module.Projective R A] [Module.Projective R V] [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) (p : Equiv T T × Equiv S S) :
    wellsMap E p = NonAbelianSecondCohomology.act p.1 p.2 E.extensionClass := by
  rfl

/-- Agreement of `wellsMap` with `wellsMapOfSection` for any linear section. -/
theorem wellsMap_eq_wellsMapOfSection [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) (sec : ExtensionSection E) (p : Equiv T T × Equiv S S) :
    wellsMap E p = wellsMapOfSection E sec p := by
  rw [wellsMap_def, wellsMapOfSection_def, E.extensionClass_eq_mk_cocycleOfSection sec,
    NonAbelianSecondCohomology.act_mk]

@[simp]
theorem wellsMap_one [Module.Projective R A] [Module.Projective R V] [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) :
    wellsMap E 1 = E.extensionClass := by
  rw [wellsMap_def, Prod.fst_one, Prod.snd_one, NonAbelianSecondCohomology.act_one]

end PointedWellsMap

section TheoremWm3

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- The subgroup `Aut_B^A(E) = ker K` of automorphisms of `E` inducing the identity on both `𝒜`
and `ℬ`. -/
noncomputable def autRelativeSub (E : NonAbelianExtension T S) : Subgroup (autSub E) :=
  (autInduceHom E).ker

theorem autRelativeSub_def (E : NonAbelianExtension T S) :
    autRelativeSub E = (autInduceHom E).ker := by
  rfl

@[simp]
theorem mem_autRelativeSub_iff (E : NonAbelianExtension T S) (γ : autSub E) :
    γ ∈ autRelativeSub E ↔ autInduceHom E γ = 1 :=
  Iff.rfl

theorem autRelativeSub_incl_injective (E : NonAbelianExtension T S) :
    Function.Injective (autRelativeSub E).subtype :=
  Subgroup.subtype_injective _

theorem autRelativeSub_incl_range (E : NonAbelianExtension T S) :
    (autRelativeSub E).subtype.range = (autInduceHom E).ker := by
  rw [Subgroup.range_subtype, autRelativeSub_def]

/-- Exactness at `Aut(A) × Aut(B)` for the section-based pointed Wells map. -/
theorem wells_exact_wellsMapOfSection [LieModule R A V] [LieModule.IsRelRotaBaxterOp T]
    [LieModule.IsRelRotaBaxterOp S] (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : Equiv T T × Equiv S S) :
    p ∈ Set.range (autInduceHom E) ↔
      wellsMapOfSection E sec p = nonAbelianSecondCohomologyMk (cocycleOfSection E sec) := by
  have hp : p = (p.1, p.2) := rfl
  rw [wellsMapOfSection_def, nonAbelianSecondCohomologyMk_eq_iff,
    ← isInduciblePair_iff_equiv_act E sec p.1 p.2, isInduciblePair_def, ← hp]

/-- Exactness at `Aut(A) × Aut(B)` over projective `R`-modules `A` and `V`:
`Im K = W⁻¹(E.extensionClass)`. -/
theorem wells_exact_wellsMap_eq_extensionClass [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) (p : Equiv T T × Equiv S S) :
    p ∈ Set.range (autInduceHom E) ↔ wellsMap E p = E.extensionClass := by
  have hp : p = (p.1, p.2) := rfl
  rw [wellsMap_def, ← isInduciblePair_iff_act_extensionClass E p.1 p.2, isInduciblePair_def, ← hp]

/-- Full pointed exactness of
`1 → Aut_B^A(E) → Aut_B(E) → Aut(A) × Aut(B) → ℋ²_nab(𝒜, ℬ)` over projective modules. -/
theorem wells_exact_ker_autInduceHom [Module.Projective R A] [Module.Projective R V]
    [LieModule R A V] [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) :
    Function.Injective (autRelativeSub E).subtype ∧
      (autRelativeSub E).subtype.range = (autInduceHom E).ker ∧
      ∀ p : Equiv T T × Equiv S S,
        p ∈ Set.range (autInduceHom E) ↔ wellsMap E p = E.extensionClass :=
  ⟨autRelativeSub_incl_injective E, autRelativeSub_incl_range E,
    wells_exact_wellsMap_eq_extensionClass E⟩

end TheoremWm3

section NonAbelianOneCocycles

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  [LieModule R B M] {T : V →ₗ[R] A} {S : M →ₗ[R] B}

/-- The `R`-submodule `𝒵¹_nab(𝒜, ℬ)` of non-abelian `1`-cocycles associated to a non-abelian
`2`-cocycle `c`. Because `[φ.1 x, a] = 0` and `[φ.1 x, m] = 0` kill all quadratic brackets,
`𝒵¹_nab(𝒜, ℬ)` is an `R`-submodule of `OneCochain R A V B M`. -/
def nonAbelianOneCocycle (c : NonAbelianTwoCocycle T S) :
    Submodule R (OneCochain R A V B M) where
  carrier :=
    { φ | (∀ x y : A, c.rhoB x (φ.1 y) - c.rhoB y (φ.1 x) = φ.1 ⁅x, y⁆) ∧
          (∀ (x : A) (a : B), ⁅φ.1 x, a⁆ = 0) ∧
          (∀ (x : A) (m : M), ⁅φ.1 x, m⁆ = 0) ∧
          (∀ (a : B) (v : V), ⁅a, φ.2 v⁆ = 0) ∧
          (∀ (x : A) (v : V), c.mu v (φ.1 x) + φ.2 ⁅x, v⁆ = c.rhoM x (φ.2 v)) ∧
          (∀ v : V, φ.1 (T v) = S (φ.2 v)) }
  zero_mem' :=
    ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
     fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' {φ ψ} hφ hψ :=
    ⟨fun x y ↦ by
      simp only [Prod.fst_add, LinearMap.add_apply, map_add]
      have h1 := hφ.1 x y; have h2 := hψ.1 x y
      rw [← h1, ← h2]; abel,
     fun x a ↦ by simp [add_lie, hφ.2.1 x a, hψ.2.1 x a],
     fun x m ↦ by simp [add_lie, hφ.2.2.1 x m, hψ.2.2.1 x m],
     fun a v ↦ by simp [lie_add, hφ.2.2.2.1 a v, hψ.2.2.2.1 a v],
     fun x v ↦ by
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
      have h1 := hφ.2.2.2.2.1 x v; have h2 := hψ.2.2.2.2.1 x v
      rw [← h1, ← h2]; abel,
     fun v ↦ by simp [hφ.2.2.2.2.2 v, hψ.2.2.2.2.2 v]⟩
  smul_mem' r {φ} hφ :=
    ⟨fun x y ↦ by
      change c.rhoB x (r • φ.1 y) - c.rhoB y (r • φ.1 x) = r • φ.1 ⁅x, y⁆
      simp only [map_smul, ← smul_sub, hφ.1 x y],
     fun x a ↦ by change ⁅r • φ.1 x, a⁆ = 0; simp [smul_lie, hφ.2.1 x a],
     fun x m ↦ by change ⁅r • φ.1 x, m⁆ = 0; simp [smul_lie, hφ.2.2.1 x m],
     fun a v ↦ by change ⁅a, r • φ.2 v⁆ = 0; simp [lie_smul, hφ.2.2.2.1 a v],
     fun x v ↦ by
      change c.mu v (r • φ.1 x) + r • φ.2 ⁅x, v⁆ = c.rhoM x (r • φ.2 v)
      simp only [map_smul, ← smul_add, hφ.2.2.2.2.1 x v],
     fun v ↦ by change r • φ.1 (T v) = S (r • φ.2 v); simp [hφ.2.2.2.2.2 v]⟩

@[simp]
theorem mem_nonAbelianOneCocycle_iff (c : NonAbelianTwoCocycle T S)
    {φ : OneCochain R A V B M} :
    φ ∈ nonAbelianOneCocycle c ↔
      (∀ x y : A, c.rhoB x (φ.1 y) - c.rhoB y (φ.1 x) = φ.1 ⁅x, y⁆) ∧
      (∀ (x : A) (a : B), ⁅φ.1 x, a⁆ = 0) ∧
      (∀ (x : A) (m : M), ⁅φ.1 x, m⁆ = 0) ∧
      (∀ (a : B) (v : V), ⁅a, φ.2 v⁆ = 0) ∧
      (∀ (x : A) (v : V), c.mu v (φ.1 x) + φ.2 ⁅x, v⁆ = c.rhoM x (φ.2 v)) ∧
      (∀ v : V, φ.1 (T v) = S (φ.2 v)) :=
  Iff.rfl

/-- Exact equivalence between `nonAbelianOneCocycle c` and the quadratic non-abelian `1`-cocycle
equations containing `⁅φ.1 x, φ.1 y⁆` and `⁅φ.1 x, φ.2 v⁆`. -/
theorem mem_nonAbelianOneCocycle_iff_eqs (c : NonAbelianTwoCocycle T S)
    {φ : OneCochain R A V B M} :
    φ ∈ nonAbelianOneCocycle c ↔
      (∀ x y : A, c.rhoB y (φ.1 x) + φ.1 ⁅x, y⁆ = c.rhoB x (φ.1 y) + ⁅φ.1 x, φ.1 y⁆) ∧
      (∀ (x : A) (a : B), ⁅φ.1 x, a⁆ = 0) ∧
      (∀ (x : A) (m : M), ⁅φ.1 x, m⁆ = 0) ∧
      (∀ (a : B) (v : V), ⁅a, φ.2 v⁆ = 0) ∧
      (∀ (x : A) (v : V), ⁅φ.1 x, φ.2 v⁆ + c.rhoM x (φ.2 v) = φ.2 ⁅x, v⁆ + c.mu v (φ.1 x)) ∧
      (∀ v : V, S (φ.2 v) = φ.1 (T v)) := by
  rw [mem_nonAbelianOneCocycle_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x y ↦ ?_, h2, h3, h4, fun x v ↦ ?_, fun v ↦ (h6 v).symm⟩
    · rw [h2 x (φ.1 y), add_zero, ← h1 x y]; abel
    · rw [h3 x (φ.2 v), zero_add, ← h5 x v]; abel
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x y ↦ ?_, h2, h3, h4, fun x v ↦ ?_, fun v ↦ (h6 v).symm⟩
    · have h := h1 x y
      rw [h2 x (φ.1 y), add_zero] at h
      rw [← h]; abel
    · have h := h5 x v
      rw [h3 x (φ.2 v), zero_add] at h
      rw [h]; abel

private lemma mem_nonAbelianOneCocycle_of_equiv {c c' : NonAbelianTwoCocycle T S}
    (h : c.Equiv c') {φ : OneCochain R A V B M} (hφ : φ ∈ nonAbelianOneCocycle c) :
    φ ∈ nonAbelianOneCocycle c' := by
  rw [mem_nonAbelianOneCocycle_iff] at hφ ⊢
  rw [NonAbelianTwoCocycle.equiv_def] at h
  rcases hφ with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases h with ⟨ζ, η, h'⟩
  rcases (NonAbelianTwoCocycle.isEquivBy_def c c' ζ η).mp h' with
    ⟨_, hrhoB, hrhoM, hmu, _, _⟩
  refine ⟨fun x y ↦ ?_, h2, h3, h4, fun x v ↦ ?_, h6⟩
  · have hb1 : c.rhoB x (φ.1 y) = c'.rhoB x (φ.1 y) := by
      have hk := hrhoB x (φ.1 y)
      rw [← lie_skew (ζ x) (φ.1 y), h2 y (ζ x), neg_zero] at hk
      exact sub_eq_zero.mp hk
    have hb2 : c.rhoB y (φ.1 x) = c'.rhoB y (φ.1 x) := by
      have hk := hrhoB y (φ.1 x)
      rw [← lie_skew (ζ y) (φ.1 x), h2 x (ζ y), neg_zero] at hk
      exact sub_eq_zero.mp hk
    rw [← hb1, ← hb2, h1 x y]
  · have hm : c.rhoM x (φ.2 v) = c'.rhoM x (φ.2 v) := by
      have hk := hrhoM x (φ.2 v)
      rw [h4 (ζ x) v] at hk
      exact sub_eq_zero.mp hk
    have hmu' : c.mu v (φ.1 x) = c'.mu v (φ.1 x) := by
      have hk := hmu v (φ.1 x)
      rw [h3 x (η v), neg_zero] at hk
      exact sub_eq_zero.mp hk
    rw [← hm, ← hmu', h5 x v]

/-- Equivalent non-abelian `2`-cocycles have the exact same non-abelian `1`-cocycle submodule. -/
theorem nonAbelianOneCocycle_eq_of_equiv {c c' : NonAbelianTwoCocycle T S} (h : c.Equiv c') :
    nonAbelianOneCocycle c = nonAbelianOneCocycle c' :=
  Submodule.ext fun _ ↦
    ⟨mem_nonAbelianOneCocycle_of_equiv h, mem_nonAbelianOneCocycle_of_equiv h.symm⟩

theorem nonAbelianOneCocycle_cocycleOfSection_eq [LieModule R A V]
    [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]
    (E : NonAbelianExtension T S) (sec₁ sec₂ : ExtensionSection E) :
    nonAbelianOneCocycle (cocycleOfSection E sec₁) =
      nonAbelianOneCocycle (cocycleOfSection E sec₂) :=
  nonAbelianOneCocycle_eq_of_equiv (cocycleOfSection_equiv E sec₁ sec₂)

end NonAbelianOneCocycles

section PropositionWm4

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  [LieModule R A V] [LieModule R B M] {T : V →ₗ[R] A} {S : M →ₗ[R] B}
  [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]

private noncomputable def kerZeta (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : (autInduceHom E).ker) : A →ₗ[R] B :=
  sec.coordB.comp (γ.1.1.toLieEquiv.toLinearEquiv.toLinearMap.comp sec.secA)

private noncomputable def kerEta (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : (autInduceHom E).ker) : V →ₗ[R] M :=
  sec.coordM.comp (γ.1.1.toLinearEquiv.toLinearMap.comp sec.secV)

omit [LieModule R A V] [LieModule R B M] [LieModule.IsRelRotaBaxterOp T]
  [LieModule.IsRelRotaBaxterOp S] in
private lemma inclA_kerZeta (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : (autInduceHom E).ker) (x : A) :
    E.inclA (kerZeta E sec γ x) = γ.1.1.toLieEquiv (sec.secA x) - sec.secA x := by
  have hA := ((autInduceHom_eq_one_iff E γ.1).mp γ.2).1
  simp only [kerZeta, LinearMap.comp_apply, LieEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_toLinearMap, sec.inclA_coordB, hA, sec.projA_secA]

omit [LieModule R A V] [LieModule R B M] [LieModule.IsRelRotaBaxterOp T]
  [LieModule.IsRelRotaBaxterOp S] in
private lemma inclV_kerEta (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : (autInduceHom E).ker) (v : V) :
    E.inclV (kerEta E sec γ v) = γ.1.1.toLinearEquiv (sec.secV v) - sec.secV v := by
  have hV := ((autInduceHom_eq_one_iff E γ.1).mp γ.2).2.1
  simp only [kerEta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, sec.inclV_coordM, hV,
    sec.projV_secV]

private lemma kerPair_mem_nonAbelianOneCocycle (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (γ : (autInduceHom E).ker) :
    (kerZeta E sec γ, kerEta E sec γ) ∈ nonAbelianOneCocycle (cocycleOfSection E sec) := by
  obtain ⟨_, _, hiA, hiV⟩ := (autInduceHom_eq_one_iff E γ.1).mp γ.2
  have h2 : ∀ (x : A) (a : B), ⁅kerZeta E sec γ x, a⁆ = 0 := fun x a ↦ E.inclA_injective <| by
    rw [LieHom.map_lie, inclA_kerZeta, sub_lie]
    have hterm : ⁅γ.1.1.toLieEquiv (sec.secA x), E.inclA a⁆ =
        E.inclA ((cocycleOfSection E sec).rhoB x a) := by
      rw [← hiA a, ← LieEquiv.map_lie, ← inclA_cocycleOfSection_rhoB E sec x a, hiA]
    rw [hterm, inclA_cocycleOfSection_rhoB, sub_self, map_zero]
  have h3 : ∀ (x : A) (m : M), ⁅kerZeta E sec γ x, m⁆ = 0 := fun x m ↦ E.inclV_injective <| by
    rw [NonAbelianExtension.inclV_bracket_inclA_inclV, inclA_kerZeta, sub_lie]
    have hterm : ⁅γ.1.1.toLieEquiv (sec.secA x), E.inclV m⁆ =
        E.inclV ((cocycleOfSection E sec).rhoM x m) := by
      rw [← hiV m, ← γ.1.1.map_lie_mod, ← inclV_cocycleOfSection_rhoM E sec x m, hiV]
    rw [hterm, inclV_cocycleOfSection_rhoM, sub_self, map_zero]
  have h4 : ∀ (a : B) (v : V), ⁅a, kerEta E sec γ v⁆ = 0 := fun a v ↦ E.inclV_injective <| by
    rw [NonAbelianExtension.inclV_bracket_inclA_inclV, inclV_kerEta, lie_sub]
    have hterm : ⁅E.inclA a, sec.secV v⁆ = -E.inclV ((cocycleOfSection E sec).mu v a) := by
      rw [inclV_cocycleOfSection_mu, neg_neg]
    have hterm1 : ⁅E.inclA a, γ.1.1.toLinearEquiv (sec.secV v)⁆ =
        -E.inclV ((cocycleOfSection E sec).mu v a) := by
      rw [← hiA a, ← γ.1.1.map_lie_mod, hterm, map_neg, hiV]
    rw [hterm1, hterm, sub_self, map_zero]
  rw [mem_nonAbelianOneCocycle_iff]
  refine ⟨fun x y ↦ E.inclA_injective ?_, h2, h3, h4, fun x v ↦ E.inclV_injective ?_,
    fun v ↦ E.inclA_injective ?_⟩
  · have hbr := congrArg γ.1.1.toLieEquiv
      (show ⁅sec.secA x, sec.secA y⁆ =
          E.inclA ((cocycleOfSection E sec).omega x y) + sec.secA ⁅x, y⁆ by
        rw [inclA_cocycleOfSection_omega, sub_add_cancel])
    rw [LieEquiv.map_lie, map_add, hiA] at hbr
    have h1 : ⁅γ.1.1.toLieEquiv (sec.secA x), γ.1.1.toLieEquiv (sec.secA y)⁆ =
        ⁅sec.secA x + E.inclA (kerZeta E sec γ x),
          sec.secA y + E.inclA (kerZeta E sec γ y)⁆ := by
      rw [inclA_kerZeta, inclA_kerZeta, add_sub_cancel, add_sub_cancel]
    rw [h1, add_lie, lie_add, lie_add, ← inclA_cocycleOfSection_rhoB, ← LieHom.map_lie,
      h2 x (kerZeta E sec γ y), map_zero, add_zero, ← lie_skew (E.inclA (kerZeta E sec γ x)),
      ← inclA_cocycleOfSection_rhoB] at hbr
    dsimp only
    rw [map_sub, inclA_kerZeta]
    calc E.inclA ((cocycleOfSection E sec).rhoB x (kerZeta E sec γ y)) -
          E.inclA ((cocycleOfSection E sec).rhoB y (kerZeta E sec γ x))
        = (E.inclA ((cocycleOfSection E sec).omega x y) + γ.1.1.toLieEquiv (sec.secA ⁅x, y⁆)) -
            ⁅sec.secA x, sec.secA y⁆ := by
            rw [← hbr]; abel
      _ = (E.inclA ((cocycleOfSection E sec).omega x y) + γ.1.1.toLieEquiv (sec.secA ⁅x, y⁆)) -
            (E.inclA ((cocycleOfSection E sec).omega x y) + sec.secA ⁅x, y⁆) := by
            rw [inclA_cocycleOfSection_omega, sub_add_cancel]
      _ = γ.1.1.toLieEquiv (sec.secA ⁅x, y⁆) - sec.secA ⁅x, y⁆ := by abel
  · have hbr := congrArg γ.1.1.toLinearEquiv
      (show ⁅sec.secA x, sec.secV v⁆ =
          E.inclV ((cocycleOfSection E sec).varpi x v) + sec.secV ⁅x, v⁆ by
        rw [inclV_cocycleOfSection_varpi, sub_add_cancel])
    rw [γ.1.1.map_lie_mod, map_add, hiV] at hbr
    have h1 : ⁅γ.1.1.toLieEquiv (sec.secA x), γ.1.1.toLinearEquiv (sec.secV v)⁆ =
        ⁅sec.secA x + E.inclA (kerZeta E sec γ x),
          sec.secV v + E.inclV (kerEta E sec γ v)⁆ := by
      rw [inclA_kerZeta, inclV_kerEta, add_sub_cancel, add_sub_cancel]
    rw [h1, add_lie, lie_add, lie_add, ← inclV_cocycleOfSection_rhoM,
      ← NonAbelianExtension.inclV_bracket_inclA_inclV, h3 x (kerEta E sec γ v), map_zero,
      add_zero, show ⁅E.inclA (kerZeta E sec γ x), sec.secV v⁆ =
          -E.inclV ((cocycleOfSection E sec).mu v (kerZeta E sec γ x)) by
        rw [inclV_cocycleOfSection_mu, neg_neg]] at hbr
    rw [map_add]
    change E.inclV ((cocycleOfSection E sec).mu v (kerZeta E sec γ x)) +
        E.inclV (kerEta E sec γ ⁅x, v⁆) =
      E.inclV ((cocycleOfSection E sec).rhoM x (kerEta E sec γ v))
    rw [inclV_kerEta]
    calc E.inclV ((cocycleOfSection E sec).mu v (kerZeta E sec γ x)) +
          (γ.1.1.toLinearEquiv (sec.secV ⁅x, v⁆) - sec.secV ⁅x, v⁆)
        = (E.inclV ((cocycleOfSection E sec).varpi x v) +
              γ.1.1.toLinearEquiv (sec.secV ⁅x, v⁆)) -
            ((E.inclV ((cocycleOfSection E sec).varpi x v) + sec.secV ⁅x, v⁆) +
              -E.inclV ((cocycleOfSection E sec).mu v (kerZeta E sec γ x))) := by
            abel
      _ = (E.inclV ((cocycleOfSection E sec).varpi x v) +
              γ.1.1.toLinearEquiv (sec.secV ⁅x, v⁆)) -
            (⁅sec.secA x, sec.secV v⁆ +
              -E.inclV ((cocycleOfSection E sec).mu v (kerZeta E sec γ x))) := by
            rw [inclV_cocycleOfSection_varpi, sub_add_cancel]
      _ = E.inclV ((cocycleOfSection E sec).rhoM x (kerEta E sec γ v)) := by
            rw [← hbr]; abel
  · have hop := congrArg γ.1.1.toLieEquiv
      (show E.op (sec.secV v) = E.inclA ((cocycleOfSection E sec).chi v) + sec.secA (T v) by
        rw [inclA_cocycleOfSection_chi, sub_add_cancel])
    rw [← γ.1.1.map_op, map_add, hiA] at hop
    change E.inclA (kerZeta E sec γ (T v)) = E.inclA (S (kerEta E sec γ v))
    rw [← E.op_inclV, inclV_kerEta, map_sub, hop, inclA_kerZeta, inclA_cocycleOfSection_chi]
    abel

/-- Forward homomorphism `Ker K →* 𝒵¹_nab(𝒜, ℬ)` sending `γ ∈ (autInduceHom E).ker` to
`(x ↦ coordB (γ₁ (secA x)), v ↦ coordM (γ₂ (secV v)))` in `Multiplicative`. -/
noncomputable def kerAutInduceHom (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    (autInduceHom E).ker →* Multiplicative (nonAbelianOneCocycle (cocycleOfSection E sec)) where
  toFun γ := Multiplicative.ofAdd ⟨(kerZeta E sec γ, kerEta E sec γ),
    kerPair_mem_nonAbelianOneCocycle E sec γ⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext x
    · exact E.inclA_injective (by simp [inclA_kerZeta])
    · exact E.inclV_injective (by simp [inclV_kerEta])
  map_mul' γ₁ γ₂ := by
    apply Multiplicative.toAdd.injective
    have hiA := ((autInduceHom_eq_one_iff E γ₁.1).mp γ₁.2).2.2.1
    have hiV := ((autInduceHom_eq_one_iff E γ₁.1).mp γ₁.2).2.2.2
    ext x
    · apply E.inclA_injective
      change E.inclA (kerZeta E sec (γ₁ * γ₂) x) =
        E.inclA (kerZeta E sec γ₁ x + kerZeta E sec γ₂ x)
      have hmul : (γ₁ * γ₂).1.1.toLieEquiv (sec.secA x) =
          γ₁.1.1.toLieEquiv (E.inclA (kerZeta E sec γ₂ x) + sec.secA x) := by
        rw [inclA_kerZeta, sub_add_cancel, Subgroup.coe_mul, Subgroup.coe_mul,
          Equiv.mul_toLieEquiv]
      rw [map_add, inclA_kerZeta, hmul, map_add, hiA, inclA_kerZeta, inclA_kerZeta]
      abel
    · apply E.inclV_injective
      change E.inclV (kerEta E sec (γ₁ * γ₂) x) =
        E.inclV (kerEta E sec γ₁ x + kerEta E sec γ₂ x)
      have hmul : (γ₁ * γ₂).1.1.toLinearEquiv (sec.secV x) =
          γ₁.1.1.toLinearEquiv (E.inclV (kerEta E sec γ₂ x) + sec.secV x) := by
        rw [inclV_kerEta, sub_add_cancel, Subgroup.coe_mul, Subgroup.coe_mul,
          Equiv.mul_toLinearEquiv]
      rw [map_add, inclV_kerEta, hmul, map_add, hiV, inclV_kerEta, inclV_kerEta]
      abel

theorem kerAutInduceHom_apply_fst (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : (autInduceHom E).ker) (x : A) :
    E.inclA ((Multiplicative.toAdd (kerAutInduceHom E sec γ)).1.1 x) =
      γ.1.1.toLieEquiv (sec.secA x) - sec.secA x :=
  inclA_kerZeta E sec γ x

theorem kerAutInduceHom_apply_snd (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (γ : (autInduceHom E).ker) (v : V) :
    E.inclV ((Multiplicative.toAdd (kerAutInduceHom E sec γ)).1.2 v) =
      γ.1.1.toLinearEquiv (sec.secV v) - sec.secV v :=
  inclV_kerEta E sec γ v

private noncomputable def oneCocycleEquiv (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (φ : nonAbelianOneCocycle (cocycleOfSection E sec)) :
    Equiv E.op E.op :=
  let c := cocycleOfSection E sec
  have hmem := (mem_nonAbelianOneCocycle_iff c).mp φ.2
  { toLieEquiv :=
      { toFun := fun u ↦ u + E.inclA (φ.1.1 (E.projA u))
        invFun := fun u ↦ u - E.inclA (φ.1.1 (E.projA u))
        left_inv := fun u ↦ by simp
        right_inv := fun u ↦ by simp
        map_add' := fun u₁ u₂ ↦ by simp only [map_add]; abel
        map_smul' := fun r u ↦ by simp only [map_smul, RingHom.id_apply, smul_add]
        map_lie' := fun {u₁ u₂} ↦ by
          have hbr : ∀ (u : E.EAlg) (x : A),
              ⁅u, E.inclA (φ.1.1 x)⁆ = E.inclA (c.rhoB (E.projA u) (φ.1.1 x)) := fun u x ↦ by
            conv_lhs => rw [← sec.inclA_coordB_add_secA u]
            rw [add_lie, ← E.inclA.map_lie, ← lie_skew (sec.coordB u) (φ.1.1 x),
              hmem.2.1 x (sec.coordB u), neg_zero, map_zero, zero_add,
              inclA_cocycleOfSection_rhoB]
          simp only [add_lie, lie_add]
          rw [E.projA.map_lie, hbr u₁ (E.projA u₂),
            ← lie_skew (E.inclA (φ.1.1 (E.projA u₁))) u₂, hbr u₂ (E.projA u₁),
            ← E.inclA.map_lie, hmem.2.1 (E.projA u₁) (φ.1.1 (E.projA u₂)), map_zero,
            ← hmem.1 (E.projA u₁) (E.projA u₂), map_sub]
          abel }
    toLinearEquiv :=
      { toFun := fun w ↦ w + E.inclV (φ.1.2 (E.projV w))
        invFun := fun w ↦ w - E.inclV (φ.1.2 (E.projV w))
        left_inv := fun w ↦ by simp
        right_inv := fun w ↦ by simp
        map_add' := fun w₁ w₂ ↦ by simp only [map_add]; abel
        map_smul' := fun r w ↦ by simp only [map_smul, RingHom.id_apply, smul_add] }
    map_op' := fun w ↦ by
      change E.op (w + E.inclV (φ.1.2 (E.projV w))) =
        E.op w + E.inclA (φ.1.1 (E.projA (E.op w)))
      rw [map_add, E.op_inclV, E.projA_op, hmem.2.2.2.2.2 (E.projV w)]
    map_lie_mod' := fun u w ↦ by
      change ⁅u, w⁆ + E.inclV (φ.1.2 (E.projV ⁅u, w⁆)) =
        ⁅u + E.inclA (φ.1.1 (E.projA u)), w + E.inclV (φ.1.2 (E.projV w))⁆
      have huw1 : ⁅u, E.inclV (φ.1.2 (E.projV w))⁆ =
          E.inclV (c.rhoM (E.projA u) (φ.1.2 (E.projV w))) := by
        conv_lhs => rw [← sec.inclA_coordB_add_secA u]
        rw [add_lie, ← NonAbelianExtension.inclV_bracket_inclA_inclV,
          hmem.2.2.2.1 (sec.coordB u) (E.projV w), map_zero, zero_add,
          inclV_cocycleOfSection_rhoM]
      have huw2 : ⁅E.inclA (φ.1.1 (E.projA u)), w⁆ =
          -E.inclV (c.mu (E.projV w) (φ.1.1 (E.projA u))) := by
        conv_lhs => rw [← sec.inclV_coordM_add_secV w]
        rw [lie_add, ← NonAbelianExtension.inclV_bracket_inclA_inclV,
          hmem.2.2.1 (E.projA u) (sec.coordM w), map_zero, zero_add,
          inclV_cocycleOfSection_mu, neg_neg]
      have huw3 : ⁅E.inclA (φ.1.1 (E.projA u)), E.inclV (φ.1.2 (E.projV w))⁆ = 0 := by
        rw [← NonAbelianExtension.inclV_bracket_inclA_inclV,
          hmem.2.2.1 (E.projA u) (φ.1.2 (E.projV w)), map_zero]
      rw [add_lie, lie_add, lie_add, huw1, huw2, huw3, E.projV_bracket]
      have h5 := hmem.2.2.2.2.1 (E.projA u) (E.projV w)
      have h5' : φ.1.2 ⁅E.projA u, E.projV w⁆ =
          c.rhoM (E.projA u) (φ.1.2 (E.projV w)) - c.mu (E.projV w) (φ.1.1 (E.projA u)) :=
        eq_sub_of_add_eq' h5
      rw [h5', map_sub]
      abel }

private lemma oneCocycleEquiv_toLieEquiv_apply (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (φ : nonAbelianOneCocycle (cocycleOfSection E sec))
    (u : E.EAlg) :
    (oneCocycleEquiv E sec φ).toLieEquiv u = u + E.inclA (φ.1.1 (E.projA u)) := rfl

private lemma oneCocycleEquiv_toLinearEquiv_apply (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (φ : nonAbelianOneCocycle (cocycleOfSection E sec))
    (w : E.EMod) :
    (oneCocycleEquiv E sec φ).toLinearEquiv w = w + E.inclV (φ.1.2 (E.projV w)) := rfl

private lemma oneCocycleEquiv_mem_ker (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (φ : nonAbelianOneCocycle (cocycleOfSection E sec)) :
    ∃ hsub : oneCocycleEquiv E sec φ ∈ autSub E,
      (⟨oneCocycleEquiv E sec φ, hsub⟩ : autSub E) ∈ (autInduceHom E).ker := by
  have hsub : oneCocycleEquiv E sec φ ∈ autSub E := (mem_autSub_iff E _).mpr
    ⟨fun a ↦ ⟨a, by rw [oneCocycleEquiv_toLieEquiv_apply]; simp⟩,
     fun b ↦ ⟨b, by rw [oneCocycleEquiv_toLieEquiv_apply]; simp⟩,
     fun m ↦ ⟨m, by rw [oneCocycleEquiv_toLinearEquiv_apply]; simp⟩,
     fun n ↦ ⟨n, by rw [oneCocycleEquiv_toLinearEquiv_apply]; simp⟩⟩
  refine ⟨hsub, (autInduceHom_eq_one_iff E ⟨_, hsub⟩).mpr ⟨fun x ↦ ?_, fun v ↦ ?_,
    fun a ↦ ?_, fun m ↦ ?_⟩⟩
  · change E.projA ((oneCocycleEquiv E sec φ).toLieEquiv x) = E.projA x
    rw [oneCocycleEquiv_toLieEquiv_apply]; simp
  · change E.projV ((oneCocycleEquiv E sec φ).toLinearEquiv v) = E.projV v
    rw [oneCocycleEquiv_toLinearEquiv_apply]; simp
  · change (oneCocycleEquiv E sec φ).toLieEquiv (E.inclA a) = E.inclA a
    rw [oneCocycleEquiv_toLieEquiv_apply]; simp
  · change (oneCocycleEquiv E sec φ).toLinearEquiv (E.inclV m) = E.inclV m
    rw [oneCocycleEquiv_toLinearEquiv_apply]; simp

/-- Group isomorphism `Multiplicative (𝒵¹_nab(𝒜, ℬ)) ≃* Ker K`. -/
noncomputable def kerAutInduceEquivOneCocycle (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    Multiplicative (nonAbelianOneCocycle (cocycleOfSection E sec)) ≃* (autInduceHom E).ker where
  toFun φ := ⟨⟨oneCocycleEquiv E sec (Multiplicative.toAdd φ),
    (oneCocycleEquiv_mem_ker E sec (Multiplicative.toAdd φ)).1⟩,
    (oneCocycleEquiv_mem_ker E sec (Multiplicative.toAdd φ)).2⟩
  invFun := kerAutInduceHom E sec
  left_inv φ := by
    apply Multiplicative.toAdd.injective
    ext x
    · apply E.inclA_injective
      rw [kerAutInduceHom_apply_fst]
      change (oneCocycleEquiv E sec (Multiplicative.toAdd φ)).toLieEquiv (sec.secA x) -
          sec.secA x = E.inclA ((Multiplicative.toAdd φ).1.1 x)
      rw [oneCocycleEquiv_toLieEquiv_apply, sec.projA_secA, add_sub_cancel_left]
    · apply E.inclV_injective
      rw [kerAutInduceHom_apply_snd]
      change (oneCocycleEquiv E sec (Multiplicative.toAdd φ)).toLinearEquiv (sec.secV x) -
          sec.secV x = E.inclV ((Multiplicative.toAdd φ).1.2 x)
      rw [oneCocycleEquiv_toLinearEquiv_apply, sec.projV_secV, add_sub_cancel_left]
  right_inv γ := by
    obtain ⟨_, _, hiA, hiV⟩ := (autInduceHom_eq_one_iff E γ.1).mp γ.2
    ext u
    · change (oneCocycleEquiv E sec
          (Multiplicative.toAdd (kerAutInduceHom E sec γ))).toLieEquiv u =
        γ.1.1.toLieEquiv u
      rw [oneCocycleEquiv_toLieEquiv_apply, kerAutInduceHom_apply_fst]
      have hu := sec.inclA_coordB_add_secA u
      calc u + (γ.1.1.toLieEquiv (sec.secA (E.projA u)) - sec.secA (E.projA u))
          = (E.inclA (sec.coordB u) + sec.secA (E.projA u)) +
              (γ.1.1.toLieEquiv (sec.secA (E.projA u)) - sec.secA (E.projA u)) := by
              nth_rw 1 [← hu]
        _ = γ.1.1.toLieEquiv (E.inclA (sec.coordB u)) +
              γ.1.1.toLieEquiv (sec.secA (E.projA u)) := by rw [hiA]; abel
        _ = γ.1.1.toLieEquiv u := by rw [← map_add, hu]
    · change (oneCocycleEquiv E sec
          (Multiplicative.toAdd (kerAutInduceHom E sec γ))).toLinearEquiv u =
        γ.1.1.toLinearEquiv u
      rw [oneCocycleEquiv_toLinearEquiv_apply, kerAutInduceHom_apply_snd]
      have hu := sec.inclV_coordM_add_secV u
      calc u + (γ.1.1.toLinearEquiv (sec.secV (E.projV u)) - sec.secV (E.projV u))
          = (E.inclV (sec.coordM u) + sec.secV (E.projV u)) +
              (γ.1.1.toLinearEquiv (sec.secV (E.projV u)) - sec.secV (E.projV u)) := by
              nth_rw 1 [← hu]
        _ = γ.1.1.toLinearEquiv (E.inclV (sec.coordM u)) +
              γ.1.1.toLinearEquiv (sec.secV (E.projV u)) := by rw [hiV]; abel
        _ = γ.1.1.toLinearEquiv u := by rw [← map_add, hu]
  map_mul' φ₁ φ₂ := by
    ext u
    · dsimp only
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.mul_toLieEquiv,
        oneCocycleEquiv_toLieEquiv_apply, oneCocycleEquiv_toLieEquiv_apply,
        oneCocycleEquiv_toLieEquiv_apply, toAdd_mul, Submodule.coe_add, Prod.fst_add,
        LinearMap.add_apply, map_add, map_add, E.projA_inclA, add_zero]
      abel
    · dsimp only
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.mul_toLinearEquiv,
        oneCocycleEquiv_toLinearEquiv_apply, oneCocycleEquiv_toLinearEquiv_apply,
        oneCocycleEquiv_toLinearEquiv_apply, toAdd_mul, Submodule.coe_add, Prod.snd_add,
        LinearMap.add_apply, map_add, map_add, E.projV_inclV, add_zero]
      abel

@[simp]
theorem kerAutInduceEquivOneCocycle_symm_apply (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (γ : (autInduceHom E).ker) :
    (kerAutInduceEquivOneCocycle E sec).symm γ = kerAutInduceHom E sec γ := by
  rfl

theorem kerAutInduceEquivOneCocycle_apply_toLieEquiv (E : NonAbelianExtension T S)
    (sec : ExtensionSection E)
    (φ : Multiplicative (nonAbelianOneCocycle (cocycleOfSection E sec))) (u : E.EAlg) :
    (kerAutInduceEquivOneCocycle E sec φ).1.1.toLieEquiv u =
      u + E.inclA ((Multiplicative.toAdd φ).1.1 (E.projA u)) := by
  rfl

theorem kerAutInduceEquivOneCocycle_apply_toLinearEquiv (E : NonAbelianExtension T S)
    (sec : ExtensionSection E)
    (φ : Multiplicative (nonAbelianOneCocycle (cocycleOfSection E sec))) (w : E.EMod) :
    (kerAutInduceEquivOneCocycle E sec φ).1.1.toLinearEquiv w =
      w + E.inclV ((Multiplicative.toAdd φ).1.2 (E.projV w)) := by
  rfl

/-- Canonical embedding `Multiplicative (𝒵¹_nab(𝒜, ℬ)) →* Aut_B(E)`. -/
noncomputable def nonAbelianOneCocycleToAutSub (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    Multiplicative (nonAbelianOneCocycle (cocycleOfSection E sec)) →* autSub E :=
  (autInduceHom E).ker.subtype.comp (kerAutInduceEquivOneCocycle E sec).toMonoidHom

theorem nonAbelianOneCocycleToAutSub_injective (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    Function.Injective (nonAbelianOneCocycleToAutSub E sec) :=
  (Subgroup.subtype_injective _).comp (kerAutInduceEquivOneCocycle E sec).injective

theorem nonAbelianOneCocycleToAutSub_range (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    (nonAbelianOneCocycleToAutSub E sec).range = (autInduceHom E).ker := by
  ext γ
  simp only [MonoidHom.mem_range, nonAbelianOneCocycleToAutSub, MonoidHom.coe_comp,
    Subgroup.coe_subtype, Function.comp_apply, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨φ, rfl⟩; exact ((kerAutInduceEquivOneCocycle E sec) φ).2
  · intro hγ
    exact ⟨(kerAutInduceEquivOneCocycle E sec).symm ⟨γ, hγ⟩,
      congrArg Subtype.val ((kerAutInduceEquivOneCocycle E sec).apply_symm_apply ⟨γ, hγ⟩)⟩

theorem nonAbelianOneCocycleToAutSub_apply_toLieEquiv (E : NonAbelianExtension T S)
    (sec : ExtensionSection E)
    (φ : Multiplicative (nonAbelianOneCocycle (cocycleOfSection E sec))) (u : E.EAlg) :
    (nonAbelianOneCocycleToAutSub E sec φ).1.toLieEquiv u =
      u + E.inclA ((Multiplicative.toAdd φ).1.1 (E.projA u)) := by
  rfl

theorem nonAbelianOneCocycleToAutSub_apply_toLinearEquiv (E : NonAbelianExtension T S)
    (sec : ExtensionSection E)
    (φ : Multiplicative (nonAbelianOneCocycle (cocycleOfSection E sec))) (w : E.EMod) :
    (nonAbelianOneCocycleToAutSub E sec φ).1.toLinearEquiv w =
      w + E.inclV ((Multiplicative.toAdd φ).1.2 (E.projV w)) := by
  rfl

end PropositionWm4

section TheoremWm5

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  [LieModule R A V] [LieModule R B M] {T : V →ₗ[R] A} {S : M →ₗ[R] B}
  [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]

/-- Section-based exactness of the four-term non-abelian Wells sequence
`0 → 𝒵¹_nab(𝒜, ℬ) → Aut_B(E) → Aut(A) × Aut(B) → ℋ²_nab(𝒜, ℬ)`. -/
theorem wells_nonAbelian_exact_seq (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    Function.Injective (nonAbelianOneCocycleToAutSub E sec) ∧
      (nonAbelianOneCocycleToAutSub E sec).range = (autInduceHom E).ker ∧
      ∀ p : Equiv T T × Equiv S S,
        p ∈ Set.range (autInduceHom E) ↔
          wellsMapOfSection E sec p = nonAbelianSecondCohomologyMk (cocycleOfSection E sec) :=
  ⟨nonAbelianOneCocycleToAutSub_injective E sec, nonAbelianOneCocycleToAutSub_range E sec,
    wells_exact_wellsMapOfSection E sec⟩

/-- Exactness of the four-term non-abelian Wells sequence over projective `R`-modules `A` and `V`
using `E.extensionClass`. -/
theorem wells_nonAbelian_exact_seq_of_projective [Module.Projective R A]
    [Module.Projective R V] (E : NonAbelianExtension T S) :
    ∃ sec : ExtensionSection E,
      Function.Injective (nonAbelianOneCocycleToAutSub E sec) ∧
        (nonAbelianOneCocycleToAutSub E sec).range = (autInduceHom E).ker ∧
        ∀ p : Equiv T T × Equiv S S,
          p ∈ Set.range (autInduceHom E) ↔ wellsMap E p = E.extensionClass := by
  obtain ⟨sec⟩ := E.exists_section_of_projective
  exact ⟨sec, nonAbelianOneCocycleToAutSub_injective E sec,
    nonAbelianOneCocycleToAutSub_range E sec, wells_exact_wellsMap_eq_extensionClass E⟩

end TheoremWm5

section AbelianSpecialization

variable {R A V B M : Type*} [CommRing R]
  [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
  [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M] [LieRingModule B M]
  [LieModule R A V] [LieModule R B M] {T : V →ₗ[R] A} {S : M →ₗ[R] B}
  [IsLieAbelian B] [LieModule.IsTrivial B M]

/-- When `(B, M, S)` is abelian, `nonAbelianOneCocycle c` equals `oneCocycle c.toRep`. -/
theorem nonAbelianOneCocycle_eq_oneCocycle (c : NonAbelianTwoCocycle T S) :
    nonAbelianOneCocycle c = oneCocycle c.toRep := by
  ext φ
  rw [mem_nonAbelianOneCocycle_iff, mem_oneCocycle_iff]
  simp [trivial_lie_zero]

private def oneCocycleEquivNonAbelian (c : NonAbelianTwoCocycle T S) :
    Multiplicative (oneCocycle c.toRep) ≃* Multiplicative (nonAbelianOneCocycle c) :=
  AddEquiv.toMultiplicative
    { toFun := fun φ ↦ ⟨φ.1, (nonAbelianOneCocycle_eq_oneCocycle c).symm ▸ φ.2⟩
      invFun := fun φ ↦ ⟨φ.1, (nonAbelianOneCocycle_eq_oneCocycle c) ▸ φ.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }

private def oneCocycleCast {rep₁ rep₂ : Rep T S} (h : rep₁ = rep₂) :
    Multiplicative (oneCocycle rep₁) ≃* Multiplicative (oneCocycle rep₂) :=
  h ▸ MulEquiv.refl (Multiplicative (oneCocycle rep₁))

private def twoCocycleCast [LieModule.IsRelRotaBaxterOp T] {rep₁ rep₂ : Rep T S}
    (h : rep₁ = rep₂) : twoCocycle rep₁ ≃ₗ[R] twoCocycle rep₂ :=
  h ▸ LinearEquiv.refl R (twoCocycle rep₁)

private def secondCohomologyCast [LieModule.IsRelRotaBaxterOp T] {rep₁ rep₂ : Rep T S}
    (h : rep₁ = rep₂) : secondCohomology rep₁ ≃ₗ[R] secondCohomology rep₂ :=
  h ▸ LinearEquiv.refl R (secondCohomology rep₁)

omit [LieModule R B M] [LieRingModule B M] [IsLieAbelian B] [LieModule.IsTrivial B M] in
private lemma secondCohomologyCast_mk [LieModule.IsRelRotaBaxterOp T] {rep₁ rep₂ : Rep T S}
    (h : rep₁ = rep₂) (f : twoCocycle rep₁) :
    secondCohomologyCast h (secondCohomologyMk rep₁ f) =
      secondCohomologyMk rep₂ (twoCocycleCast h f) := by
  subst h; rfl

omit [LieModule R B M] [IsLieAbelian B] [LieModule.IsTrivial B M] in
private lemma twoCocycleCast_act [LieModule.IsRelRotaBaxterOp T] {rep₁ rep₂ : Rep T S}
    (h : rep₁ = rep₂) {α : Equiv T T} {β : Equiv S S}
    (hp : (α, β) ∈ compatibleAutPairs rep₁) (f : twoCocycle rep₁) :
    twoCocycleCast h (twoCocycleAct α β hp f) =
      twoCocycleAct α β (h ▸ hp) (twoCocycleCast h f) := by
  subst h; rfl

omit [LieModule R B M] [LieRingModule B M] [IsLieAbelian B] [LieModule.IsTrivial B M] in
private lemma coe_twoCocycleCast [LieModule.IsRelRotaBaxterOp T] {rep₁ rep₂ : Rep T S}
    (h : rep₁ = rep₂) (f : twoCocycle rep₁) :
    ((twoCocycleCast h f : twoCocycle rep₂) : TwoCochain R A V B M) =
      (f : TwoCochain R A V B M) := by
  subst h; rfl

omit [LieModule R B M] [LieRingModule B M] [IsLieAbelian B] [LieModule.IsTrivial B M] in
private lemma sigma_mk_secondCohomologyCast [LieModule.IsRelRotaBaxterOp T]
    {rep₁ rep₂ : Rep T S} (h : rep₁ = rep₂) (q : secondCohomology rep₁) :
    (⟨rep₁, q⟩ : Σ r : Rep T S, secondCohomology r) = ⟨rep₂, secondCohomologyCast h q⟩ := by
  subst h; rfl

section AbelianExact

variable [LieModule.IsRelRotaBaxterOp T] [LieModule.IsRelRotaBaxterOp S]

/-- Inclusion `𝒵¹(𝒜, ℬ) →* Aut_B(E)` for an abelian extension with section `sec`. -/
noncomputable def abelianOneCocycleToAutSub (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    Multiplicative (oneCocycle (cocycleOfSection E sec).toRep) →* autSub E :=
  (nonAbelianOneCocycleToAutSub E sec).comp
    (oneCocycleEquivNonAbelian (cocycleOfSection E sec)).toMonoidHom

theorem abelianOneCocycleToAutSub_injective (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    Function.Injective (abelianOneCocycleToAutSub E sec) :=
  (nonAbelianOneCocycleToAutSub_injective E sec).comp
    (oneCocycleEquivNonAbelian (cocycleOfSection E sec)).injective

theorem abelianOneCocycleToAutSub_range (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    (abelianOneCocycleToAutSub E sec).range = (autInduceHom E).ker := by
  ext γ
  simp only [MonoidHom.mem_range, abelianOneCocycleToAutSub, MonoidHom.coe_comp,
    Function.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← nonAbelianOneCocycleToAutSub_range E sec, MonoidHom.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨φ, rfl⟩; exact ⟨(oneCocycleEquivNonAbelian (cocycleOfSection E sec)).symm φ, by simp⟩

omit [LieModule R B M] in
private lemma autInduceHom_mem_compatibleAutPairs (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (γ : autSub E) :
    autInduceHom E γ ∈ compatibleAutPairs (cocycleOfSection E sec).toRep := by
  have hind : IsInduciblePair E (autInduceHom E γ).1 (autInduceHom E γ).2 :=
    (isInduciblePair_def E _ _).mpr ⟨γ, rfl⟩
  obtain ⟨ζ, η, h⟩ := (isInduciblePair_abelian_iff E sec _ _).mp hind
  obtain ⟨_, _, _, h4, h5, h6⟩ := (isAbelianInducibleCondition_def _ _ _ _ _ _).mp h
  exact (mem_compatibleAutPairs_iff _ _).mpr ⟨h4, h5, h6⟩

omit [LieModule R B M] in
/-- Restricted homomorphism `K : Aut_B(E) →* C_{(μ, ρ_B, ρ_M)}` for an abelian extension with
section `sec`. -/
noncomputable def abelianAutInduceHomOfSection (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    autSub E →* compatibleAutPairs (cocycleOfSection E sec).toRep :=
  (autInduceHom E).codRestrict (compatibleAutPairs (cocycleOfSection E sec).toRep)
    (autInduceHom_mem_compatibleAutPairs E sec)

omit [LieModule R B M] in
theorem abelianAutInduceHomOfSection_ker (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) :
    (abelianAutInduceHomOfSection E sec).ker = (autInduceHom E).ker :=
  MonoidHom.ker_codRestrict _ _ _

omit [LieModule R B M] in
theorem mem_range_abelianAutInduceHomOfSection_iff (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : compatibleAutPairs (cocycleOfSection E sec).toRep) :
    p ∈ Set.range (abelianAutInduceHomOfSection E sec) ↔ p.1 ∈ Set.range (autInduceHom E) := by
  constructor
  · rintro ⟨γ, rfl⟩; exact ⟨γ, rfl⟩
  · rintro ⟨γ, hγ⟩; exact ⟨γ, Subtype.ext hγ⟩

omit [LieModule R B M] in
/-- Section-based abelian Wells map `C_{(μ, ρ_B, ρ_M)} → ℋ²(𝒜, ℬ)`. -/
noncomputable def abelianWellsMapOfSection (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : compatibleAutPairs (cocycleOfSection E sec).toRep) :
    secondCohomology (cocycleOfSection E sec).toRep :=
  secondCohomologyMk (cocycleOfSection E sec).toRep
    (twoCocycleAct p.1.1 p.1.2 p.2 (cocycleOfSection E sec).toTwoCocycle -
      (cocycleOfSection E sec).toTwoCocycle)

omit [LieModule R B M] in
theorem abelianWellsMapOfSection_def (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : compatibleAutPairs (cocycleOfSection E sec).toRep) :
    abelianWellsMapOfSection E sec p =
      secondCohomologyMk (cocycleOfSection E sec).toRep
        (twoCocycleAct p.1.1 p.1.2 p.2 (cocycleOfSection E sec).toTwoCocycle -
          (cocycleOfSection E sec).toTwoCocycle) := by
  rfl

omit [LieModule R B M] in
theorem abelianWellsMapOfSection_eq_zero_iff (E : NonAbelianExtension T S)
    (sec : ExtensionSection E) (p : compatibleAutPairs (cocycleOfSection E sec).toRep) :
    p.1 ∈ Set.range (autInduceHom E) ↔ abelianWellsMapOfSection E sec p = 0 := by
  have hp : p.1 = (p.1.1, p.1.2) := rfl
  rw [abelianWellsMapOfSection_def, map_sub, sub_eq_zero,
    ← isInduciblePair_compatible_iff E sec p.2, isInduciblePair_def, ← hp]

/-- Abelian Wells exact sequence over any commutative ring `R` with section `sec`:
`0 → 𝒵¹(𝒜, ℬ) → Aut_B(E) → C_{(μ, ρ_B, ρ_M)} → ℋ²(𝒜, ℬ)`. -/
theorem wells_abelian_exact_seq (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    Function.Injective (abelianOneCocycleToAutSub E sec) ∧
      (abelianOneCocycleToAutSub E sec).range = (abelianAutInduceHomOfSection E sec).ker ∧
      ∀ p : compatibleAutPairs (cocycleOfSection E sec).toRep,
        p ∈ Set.range (abelianAutInduceHomOfSection E sec) ↔
          abelianWellsMapOfSection E sec p = 0 :=
  ⟨abelianOneCocycleToAutSub_injective E sec,
   by rw [abelianOneCocycleToAutSub_range, abelianAutInduceHomOfSection_ker],
   fun p ↦ (mem_range_abelianAutInduceHomOfSection_iff E sec p).trans
     (abelianWellsMapOfSection_eq_zero_iff E sec p)⟩

omit [LieModule R B M] in
/-- Canonical section-independent representation `Rep T S` extracted from `E.extensionClass`
for an abelian extension over projective `R`-modules `A` and `V`. -/
noncomputable def abelianRep [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) : Rep T S :=
  (nonAbelianSecondCohomologyEquivSigma E.extensionClass).1

omit [LieModule R B M] in
theorem abelianRep_eq_toRep [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) (sec : ExtensionSection E) :
    abelianRep E = (cocycleOfSection E sec).toRep := by
  rw [abelianRep, E.extensionClass_eq_mk_cocycleOfSection sec,
    nonAbelianSecondCohomologyEquivSigma_mk]

/-- Inclusion `𝒵¹(𝒜, ℬ) →* Aut_B(E)` for an abelian extension over projective `R`-modules
`A` and `V`. -/
noncomputable def abelianOneCocycleToAutSubOfProjective [Module.Projective R A]
    [Module.Projective R V] (E : NonAbelianExtension T S) :
    Multiplicative (oneCocycle (abelianRep E)) →* autSub E :=
  let sec₀ := Classical.choice E.exists_section_of_projective
  (abelianOneCocycleToAutSub E sec₀).comp
    (oneCocycleCast (abelianRep_eq_toRep E sec₀)).toMonoidHom

omit [LieModule R B M] in
/-- Restriction homomorphism `Aut_B(E) →* C_{(μ, ρ_B, ρ_M)}` for an abelian extension over
projective `R`-modules `A` and `V`. -/
noncomputable def abelianAutInduceHom [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) :
    autSub E →* compatibleAutPairs (abelianRep E) :=
  let sec₀ := Classical.choice E.exists_section_of_projective
  (autInduceHom E).codRestrict (compatibleAutPairs (abelianRep E)) fun γ ↦
    (abelianRep_eq_toRep E sec₀).symm ▸ autInduceHom_mem_compatibleAutPairs E sec₀ γ

omit [LieModule R B M] in
/-- Section-independent abelian Wells map `C_{(μ, ρ_B, ρ_M)} → ℋ²(𝒜, ℬ)` over projective
`R`-modules `A` and `V`. -/
noncomputable def abelianWellsMap [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) (p : compatibleAutPairs (abelianRep E)) :
    secondCohomology (abelianRep E) :=
  let sec₀ := Classical.choice E.exists_section_of_projective
  secondCohomologyCast (abelianRep_eq_toRep E sec₀).symm
    (abelianWellsMapOfSection E sec₀ ⟨p.1, (abelianRep_eq_toRep E sec₀) ▸ p.2⟩)

omit [LieModule R B M] in
theorem abelianWellsMap_eq_zero_iff [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) (p : compatibleAutPairs (abelianRep E)) :
    p.1 ∈ Set.range (autInduceHom E) ↔ abelianWellsMap E p = 0 := by
  dsimp only [abelianWellsMap]
  rw [(secondCohomologyCast _).map_eq_zero_iff]
  exact abelianWellsMapOfSection_eq_zero_iff E _ ⟨p.1, (abelianRep_eq_toRep E _) ▸ p.2⟩

omit [LieModule R B M] in
private lemma diff_cocycleOfSection_eq_d12 (E : NonAbelianExtension T S)
    (sec₁ sec₂ : ExtensionSection E)
    {rep : Rep T S} (h₁ : (cocycleOfSection E sec₁).toRep = rep)
    (h₂ : (cocycleOfSection E sec₂).toRep = rep) :
    twoCocycleCast h₁ (cocycleOfSection E sec₁).toTwoCocycle -
        twoCocycleCast h₂ (cocycleOfSection E sec₂).toTwoCocycle =
      d12Cocycle rep (sectionDiffA E sec₁ sec₂, sectionDiffV E sec₁ sec₂) := by
  rcases (NonAbelianTwoCocycle.isEquivBy_def _ _ _ _).mp
      (cocycleOfSection_isEquivBy E sec₁ sec₂) with ⟨h1, _, _, _, h5, h6⟩
  refine Subtype.ext <| Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_))
    (Prod.ext (LinearMap.ext fun x ↦ LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun v ↦ ?_))
  · have hxy := h1 x y
    have hx' : (cocycleOfSection E sec₂).rhoB x (sectionDiffA E sec₁ sec₂ y) =
        rep.rhoB x (sectionDiffA E sec₁ sec₂ y) := by
      rw [← h₂, NonAbelianTwoCocycle.toRep_rhoB]
    have hy' : (cocycleOfSection E sec₂).rhoB y (sectionDiffA E sec₁ sec₂ x) =
        rep.rhoB y (sectionDiffA E sec₁ sec₂ x) := by
      rw [← h₂, NonAbelianTwoCocycle.toRep_rhoB]
    simp only [trivial_lie_zero, add_zero] at hxy
    rw [Submodule.coe_sub, coe_twoCocycleCast, coe_twoCocycleCast, coe_d12Cocycle]
    have hlhs : ((cocycleOfSection E sec₁).toTwoCocycle : TwoCochain R A V B M).1 x y -
        ((cocycleOfSection E sec₂).toTwoCocycle : TwoCochain R A V B M).1 x y =
        (d12 rep (sectionDiffA E sec₁ sec₂, sectionDiffV E sec₁ sec₂)).1 x y := by
      rw [NonAbelianTwoCocycle.coe_toTwoCocycle, NonAbelianTwoCocycle.coe_toTwoCocycle,
        NonAbelianTwoCocycle.toTwoCochain_fst, NonAbelianTwoCocycle.toTwoCochain_fst,
        d12_fst_apply, ← hx', ← hy']
      exact hxy
    exact hlhs
  · have hxv := h6 x v
    have hm' : (cocycleOfSection E sec₂).rhoM x (sectionDiffV E sec₁ sec₂ v) =
        rep.rhoM x (sectionDiffV E sec₁ sec₂ v) := by
      rw [← h₂, NonAbelianTwoCocycle.toRep_rhoM]
    have hmu' : (cocycleOfSection E sec₂).mu v (sectionDiffA E sec₁ sec₂ x) =
        rep.mu v (sectionDiffA E sec₁ sec₂ x) := by
      rw [← h₂, NonAbelianTwoCocycle.toRep_mu]
    simp only [trivial_lie_zero, add_zero] at hxv
    simp only [Submodule.coe_sub, coe_twoCocycleCast, coe_d12Cocycle, Prod.snd_sub, Prod.fst_sub,
      LinearMap.sub_apply, NonAbelianTwoCocycle.coe_toTwoCocycle,
      NonAbelianTwoCocycle.toTwoCochain_snd_fst]
    rw [d12_snd_fst_apply, ← hm', ← hmu', hxv]
    abel
  · have hv := h5 v
    simp only [Submodule.coe_sub, coe_twoCocycleCast, coe_d12Cocycle, Prod.snd_sub,
      LinearMap.sub_apply, NonAbelianTwoCocycle.coe_toTwoCocycle,
      NonAbelianTwoCocycle.toTwoCochain_snd_snd]
    rw [d12_snd_snd_apply, hv]
    abel

omit [LieModule R B M] in
/-- Section independence of `abelianWellsMap` relative to any linear section `sec`. -/
theorem abelianWellsMap_eq_of_section [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) (sec : ExtensionSection E)
    (p : compatibleAutPairs (abelianRep E)) :
    (⟨abelianRep E, abelianWellsMap E p⟩ : Σ rep : Rep T S, secondCohomology rep) =
      ⟨(cocycleOfSection E sec).toRep,
        abelianWellsMapOfSection E sec ⟨p.1, (abelianRep_eq_toRep E sec) ▸ p.2⟩⟩ := by
  let sec₀ := Classical.choice E.exists_section_of_projective
  have h₀ : (cocycleOfSection E sec₀).toRep = abelianRep E := (abelianRep_eq_toRep E sec₀).symm
  have h₁ : (cocycleOfSection E sec).toRep = abelianRep E := (abelianRep_eq_toRep E sec).symm
  conv_rhs => rw [sigma_mk_secondCohomologyCast h₁]
  refine congrArg (fun q ↦ (⟨abelianRep E, q⟩ : Σ r : Rep T S, secondCohomology r)) ?_
  dsimp only [abelianWellsMap, abelianWellsMapOfSection]
  simp only [secondCohomologyCast_mk, map_sub, twoCocycleCast_act]
  rw [← map_sub (secondCohomologyMk (abelianRep E)),
    ← map_sub (secondCohomologyMk (abelianRep E)), secondCohomologyMk_eq_iff]
  let φ : OneCochain R A V B M := (sectionDiffA E sec₀ sec, sectionDiffV E sec₀ sec)
  let φ' : OneCochain R A V B M :=
    (p.1.2.toLieEquiv.toLinearEquiv.toLinearMap.comp
        (φ.1.comp p.1.1.toLieEquiv.symm.toLinearEquiv.toLinearMap),
      p.1.2.toLinearEquiv.toLinearMap.comp (φ.2.comp p.1.1.toLinearEquiv.symm.toLinearMap))
  refine ⟨φ' - φ, ?_⟩
  have hdiff := diff_cocycleOfSection_eq_d12 E sec₀ sec h₀ h₁
  calc (twoCocycleAct p.1.1 p.1.2 p.2
          (twoCocycleCast h₀ (cocycleOfSection E sec₀).toTwoCocycle) -
          twoCocycleCast h₀ (cocycleOfSection E sec₀).toTwoCocycle) -
        (twoCocycleAct p.1.1 p.1.2 p.2
          (twoCocycleCast h₁ (cocycleOfSection E sec).toTwoCocycle) -
          twoCocycleCast h₁ (cocycleOfSection E sec).toTwoCocycle)
      = twoCocycleAct p.1.1 p.1.2 p.2
            (twoCocycleCast h₀ (cocycleOfSection E sec₀).toTwoCocycle -
              twoCocycleCast h₁ (cocycleOfSection E sec).toTwoCocycle) -
          (twoCocycleCast h₀ (cocycleOfSection E sec₀).toTwoCocycle -
            twoCocycleCast h₁ (cocycleOfSection E sec).toTwoCocycle) := by
          rw [map_sub]; abel
    _ = twoCocycleAct p.1.1 p.1.2 p.2 (d12Cocycle (abelianRep E) φ) -
          d12Cocycle (abelianRep E) φ := by
          rw [hdiff]
    _ = d12Cocycle (abelianRep E) (φ' - φ) := by
          rw [twoCocycleAct_d12Cocycle p.2 φ, map_sub]

/-- Abelian Wells exact sequence over projective `R`-modules `A` and `V`:
`0 → 𝒵¹(𝒜, ℬ) → Aut_B(E) → C_{(μ, ρ_B, ρ_M)} → ℋ²(𝒜, ℬ)`. -/
theorem wells_abelian_exact_seq_of_projective [Module.Projective R A] [Module.Projective R V]
    (E : NonAbelianExtension T S) :
    Function.Injective (abelianOneCocycleToAutSubOfProjective E) ∧
      (abelianOneCocycleToAutSubOfProjective E).range = (abelianAutInduceHom E).ker ∧
      ∀ p : compatibleAutPairs (abelianRep E),
        p ∈ Set.range (abelianAutInduceHom E) ↔ abelianWellsMap E p = 0 := by
  let sec₀ := Classical.choice E.exists_section_of_projective
  refine ⟨?_, ?_, ?_⟩
  · exact (abelianOneCocycleToAutSub_injective E sec₀).comp
      (oneCocycleCast (abelianRep_eq_toRep E sec₀)).injective
  · ext γ
    rw [MonoidHom.mem_range]
    dsimp only [abelianOneCocycleToAutSubOfProjective, abelianAutInduceHom]
    rw [MonoidHom.ker_codRestrict]
    change (∃ φ : Multiplicative (oneCocycle (abelianRep E)),
        abelianOneCocycleToAutSub E sec₀ (oneCocycleCast (abelianRep_eq_toRep E sec₀) φ) = γ) ↔
      γ ∈ (autInduceHom E).ker
    rw [← abelianOneCocycleToAutSub_range E sec₀, MonoidHom.mem_range]
    exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨_, hφ⟩, fun ⟨ψ, hψ⟩ ↦
      ⟨(oneCocycleCast (abelianRep_eq_toRep E sec₀)).symm ψ, by simpa using hψ⟩⟩
  · intro p
    have hrange : p ∈ Set.range (abelianAutInduceHom E) ↔ p.1 ∈ Set.range (autInduceHom E) :=
      ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, congrArg Subtype.val hγ⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩⟩
    exact hrange.trans (abelianWellsMap_eq_zero_iff E p)

end AbelianExact

end AbelianSpecialization

end Papers.arxiv_2404_02752
