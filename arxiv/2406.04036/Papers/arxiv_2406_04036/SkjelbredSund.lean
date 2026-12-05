module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Bernardo Leite da Cunha,
   Samuel A. Lopes, "A classification of nilpotent compatible Lie algebras", arXiv:2406.04036v2,
   https://arxiv.org/abs/2406.04036, DOI: https://doi.org/10.1007/s12215-024-01126-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import PaperLib.Algebra.Lie.CompatibleLie.Cohomology
public import PaperLib.Algebra.Lie.CompatibleLie.Isomorphism
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Skjelbred–Sund Classification Criteria

Formalization of Section 3.2 of Manuel Ladra, Bernardo Leite da Cunha, and Samuel A. Lopes,
*A classification of nilpotent compatible Lie algebras* (`arXiv:2406.04036v2`), under standard
Lean axioms:

- **Basis component decomposition (Lemma 3.23)**: coordinate decomposition of compatible
  `2`-cocycles `ω ∈ Z²(L, V)` along a finite basis `{e₁, …, e_s}` of `V` into scalar
  `2`-cocycles `ω_i ∈ Z²(L, K)`, and characterization of coboundaries componentwise.
- **Central components and linear independence (Definition 3.24, Remark 3.25(i)–(iii),
  Lemma 3.26)**: equivalence of `1`-dimensional and general nonzero central-ideal complements,
  direct-sum realization and cancellation `L₁ ⊕ K ≃ L₂ ⊕ K → L₁ ≃ L₂`, and characterization of
  when an admissible central extension `L_ω` splits off a central direct summand in terms of
  linear dependence of `[ω₁], …, [ω_s] ∈ H²(L, K)`.
- **Grassmannian isomorphism criterion and orbit bijection (Theorem 3.27, Lemma 3.28,
  Theorem 3.29)**: well-definedness of the admissible locus `T_s(L) ⊆ Gr_K(s, H²(L, K))` and
  explicit bijection between isomorphism classes of full componentless central extensions
  `E(L, V) / ≅` and `Aut(L)`-orbits `T_s(L) / Aut(L)`.
-/

public section

namespace Papers.arxiv_2406_04036

open CompatibleLie
open scoped CompatibleLie

section BasisComponents

universe u v w

variable {K : Type u} {L : Type v} {V : Type w}
  [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
  [AddCommGroup V] [Module K V] {s : ℕ}

/-- The `i`-th scalar coordinate `2`-cocycle `ω_i ∈ Z²(L, K)` of `ω ∈ Z²(L, V)` with respect
to a finite basis `b : Module.Basis (Fin s) K V`. -/
def cocycleComponent (b : Module.Basis (Fin s) K V) (ω : CompatibleTwoCocycle K L V)
    (i : Fin s) : CompatibleTwoCocycle K L K :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ b.repr (ω.val₁ x y) i
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    { toFun := fun x ↦
        { toFun := fun y ↦ b.repr (ω.val₂ x y) i
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext y; simp
      map_smul' := fun _ _ ↦ by ext y; simp }
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun x y z ↦ by simpa using congr_arg (fun v ↦ b.repr v i) (ω.cocycle₁_id x y z))
    (fun x y z ↦ by simpa using congr_arg (fun v ↦ b.repr v i) (ω.cocycle₂_id x y z))
    (fun x y z ↦ by simpa using congr_arg (fun v ↦ b.repr v i) (ω.mixed_cocycle x y z))

@[simp]
theorem cocycleComponent_val₁ (b : Module.Basis (Fin s) K V) (ω : CompatibleTwoCocycle K L V)
    (i : Fin s) (x y : L) :
    (cocycleComponent b ω i).val₁ x y = b.repr (ω.val₁ x y) i := by simp [cocycleComponent]

@[simp]
theorem cocycleComponent_val₂ (b : Module.Basis (Fin s) K V) (ω : CompatibleTwoCocycle K L V)
    (i : Fin s) (x y : L) :
    (cocycleComponent b ω i).val₂ x y = b.repr (ω.val₂ x y) i := by simp [cocycleComponent]

@[simp]
theorem cocycleComponent_zero (b : Module.Basis (Fin s) K V) (i : Fin s) :
    cocycleComponent b (0 : CompatibleTwoCocycle K L V) i = 0 := by ext x y <;> simp

@[simp]
theorem cocycleComponent_add (b : Module.Basis (Fin s) K V)
    (ω θ : CompatibleTwoCocycle K L V) (i : Fin s) :
    cocycleComponent b (ω + θ) i = cocycleComponent b ω i + cocycleComponent b θ i := by
  ext x y <;> simp

@[simp]
theorem cocycleComponent_neg (b : Module.Basis (Fin s) K V)
    (ω : CompatibleTwoCocycle K L V) (i : Fin s) :
    cocycleComponent b (-ω) i = -cocycleComponent b ω i := by ext x y <;> simp

@[simp]
theorem cocycleComponent_sub (b : Module.Basis (Fin s) K V)
    (ω θ : CompatibleTwoCocycle K L V) (i : Fin s) :
    cocycleComponent b (ω - θ) i = cocycleComponent b ω i - cocycleComponent b θ i := by
  ext x y <;> simp

@[simp]
theorem cocycleComponent_smul (b : Module.Basis (Fin s) K V) (r : K)
    (ω : CompatibleTwoCocycle K L V) (i : Fin s) :
    cocycleComponent b (r • ω) i = r • cocycleComponent b ω i := by ext x y <;> simp

@[simp]
theorem cocycleComponent_actAut (b : Module.Basis (Fin s) K V)
    (ω : CompatibleTwoCocycle K L V) (φ : CompatibleLieEquiv K L L) (i : Fin s) :
    cocycleComponent b (ω.actAut φ) i = (cocycleComponent b ω i).actAut φ := by ext x y <;> simp

/-- Embed a scalar `2`-cocycle `α ∈ Z²(L, K)` into `Z²(L, V)` along the `i`-th basis vector
`b i` of `b : Module.Basis (Fin s) K V`. -/
noncomputable def scalarCocycle (b : Module.Basis (Fin s) K V) (i : Fin s)
    (α : CompatibleTwoCocycle K L K) : CompatibleTwoCocycle K L V :=
  CompatibleTwoCocycle.ofBilin
    { toFun := fun x ↦
        { toFun := fun y ↦ α.val₁ x y • b i
          map_add' := fun _ _ ↦ by simp [add_smul]
          map_smul' := fun _ _ ↦ by simp [mul_smul] }
      map_add' := fun _ _ ↦ by ext y; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext y; simp [mul_smul] }
    { toFun := fun x ↦
        { toFun := fun y ↦ α.val₂ x y • b i
          map_add' := fun _ _ ↦ by simp [add_smul]
          map_smul' := fun _ _ ↦ by simp [mul_smul] }
      map_add' := fun _ _ ↦ by ext y; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext y; simp [mul_smul] }
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ← add_smul, α.cocycle₁_id, zero_smul])
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ← add_smul, α.cocycle₂_id, zero_smul])
    (fun x y z ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ← add_smul, α.mixed_cocycle, zero_smul])

@[simp]
theorem scalarCocycle_val₁ (b : Module.Basis (Fin s) K V) (i : Fin s)
    (α : CompatibleTwoCocycle K L K) (x y : L) :
    (scalarCocycle b i α).val₁ x y = α.val₁ x y • b i := by simp [scalarCocycle]

@[simp]
theorem scalarCocycle_val₂ (b : Module.Basis (Fin s) K V) (i : Fin s)
    (α : CompatibleTwoCocycle K L K) (x y : L) :
    (scalarCocycle b i α).val₂ x y = α.val₂ x y • b i := by simp [scalarCocycle]

private theorem sum_cocycle_val₁ {W : Type*} [AddCommGroup W] [Module K W]
    (c : Fin s → CompatibleTwoCocycle K L W) (x y : L) :
    (∑ i : Fin s, c i).val₁ x y = ∑ i : Fin s, (c i).val₁ x y := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, CompatibleTwoCocycle.val₁_add,
      ih (fun i ↦ c i.castSucc)]

private theorem sum_cocycle_val₂ {W : Type*} [AddCommGroup W] [Module K W]
    (c : Fin s → CompatibleTwoCocycle K L W) (x y : L) :
    (∑ i : Fin s, c i).val₂ x y = ∑ i : Fin s, (c i).val₂ x y := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, CompatibleTwoCocycle.val₂_add,
      ih (fun i ↦ c i.castSucc)]

private theorem sum_scalarCocycle_val₁ (r : Fin s → K) (c : Fin s → CompatibleTwoCocycle K L K)
    (x y : L) :
    (∑ i : Fin s, r i • c i).val₁ x y = ∑ i : Fin s, r i * (c i).val₁ x y := by
  rw [sum_cocycle_val₁]; simp [smul_eq_mul]

private theorem sum_scalarCocycle_val₂ (r : Fin s → K) (c : Fin s → CompatibleTwoCocycle K L K)
    (x y : L) :
    (∑ i : Fin s, r i • c i).val₂ x y = ∑ i : Fin s, r i * (c i).val₂ x y := by
  rw [sum_cocycle_val₂]; simp [smul_eq_mul]

/-- First-bracket basis expansion of `ω` in terms of `cocycleComponent`. -/
theorem sum_cocycleComponent_val₁ (b : Module.Basis (Fin s) K V)
    (ω : CompatibleTwoCocycle K L V) (x y : L) :
    ∑ i : Fin s, (cocycleComponent b ω i).val₁ x y • b i = ω.val₁ x y := by
  simp only [cocycleComponent_val₁]; exact b.sum_repr (ω.val₁ x y)

/-- Second-bracket basis expansion of `ω` in terms of `cocycleComponent`. -/
theorem sum_cocycleComponent_val₂ (b : Module.Basis (Fin s) K V)
    (ω : CompatibleTwoCocycle K L V) (x y : L) :
    ∑ i : Fin s, (cocycleComponent b ω i).val₂ x y • b i = ω.val₂ x y := by
  simp only [cocycleComponent_val₂]; exact b.sum_repr (ω.val₂ x y)

/-- Lemma 3.23 (decomposition): every `ω ∈ Z²(L, V)` decomposes as the sum of its scalar
coordinate cocycles embedded along `b`. -/
theorem cocycle_eq_sum_scalarCocycle (b : Module.Basis (Fin s) K V)
    (ω : CompatibleTwoCocycle K L V) :
    ω = ∑ i : Fin s, scalarCocycle b i (cocycleComponent b ω i) := by
  ext x y
  · rw [sum_cocycle_val₁]; simp only [scalarCocycle_val₁]
    exact (sum_cocycleComponent_val₁ b ω x y).symm
  · rw [sum_cocycle_val₂]; simp only [scalarCocycle_val₂]
    exact (sum_cocycleComponent_val₂ b ω x y).symm

/-- Lemma 3.23 (uniqueness): the scalar `2`-cocycle components of `ω` along `b` are uniquely
determined by the coordinate expansions of `ω.val₁` and `ω.val₂`. -/
theorem cocycleComponent_unique (b : Module.Basis (Fin s) K V)
    (ω : CompatibleTwoCocycle K L V) (c : Fin s → CompatibleTwoCocycle K L K)
    (h₁ : ∀ x y : L, ω.val₁ x y = ∑ i : Fin s, (c i).val₁ x y • b i)
    (h₂ : ∀ x y : L, ω.val₂ x y = ∑ i : Fin s, (c i).val₂ x y • b i) :
    ∀ i : Fin s, c i = cocycleComponent b ω i := by
  intro i; ext x y
  · rw [cocycleComponent_val₁, h₁ x y, map_sum]; simp [Finsupp.single_apply]
  · rw [cocycleComponent_val₂, h₂ x y, map_sum]; simp [Finsupp.single_apply]

/-- Lemma 3.23 (coboundary criterion, explicit coboundary form): `ω = d₁₂ φ` for some
`φ : L →ₗ[K] V` if and only if each coordinate component `cocycleComponent b ω i` is of the form
`d₁₂ ψ_i`. -/
theorem exists_d₁₂Compatible_iff_forall_cocycleComponent
    (b : Module.Basis (Fin s) K V) (ω : CompatibleTwoCocycle K L V) :
    (∃ φ : L →ₗ[K] V, d₁₂Compatible K L V φ = ω) ↔
      ∀ i : Fin s, ∃ ψ : L →ₗ[K] K, d₁₂Compatible K L K ψ = cocycleComponent b ω i := by
  constructor
  · rintro ⟨φ, rfl⟩ i
    refine ⟨(b.coord i).comp φ, ?_⟩
    ext x y <;> simp
  · intro h
    choose ψ hψ using h
    refine ⟨∑ i : Fin s, (ψ i).smulRight (b i), ?_⟩
    ext x y
    · simp only [d₁₂Compatible_val₁, LinearMap.sum_apply, LinearMap.smulRight_apply]
      have hterm : ∀ i : Fin s,
          ψ i ⁅x, y⁆₁ • b i = (cocycleComponent b ω i).val₁ x y • b i := fun i ↦ by
        have hi := congr_arg (fun θ ↦ θ.val₁ x y) (hψ i)
        simp only [d₁₂Compatible_val₁] at hi; rw [hi]
      simp_rw [hterm]; exact sum_cocycleComponent_val₁ b ω x y
    · simp only [d₁₂Compatible_val₂, LinearMap.sum_apply, LinearMap.smulRight_apply]
      have hterm : ∀ i : Fin s,
          ψ i ⁅x, y⁆₂ • b i = (cocycleComponent b ω i).val₂ x y • b i := fun i ↦ by
        have hi := congr_arg (fun θ ↦ θ.val₂ x y) (hψ i)
        simp only [d₁₂Compatible_val₂] at hi; rw [hi]
      simp_rw [hterm]; exact sum_cocycleComponent_val₂ b ω x y

/-- Lemma 3.23 (coboundary criterion, cohomology form): `[ω] = 0` in `H²(L, V)` if and only if
`[cocycleComponent b ω i] = 0` in `H²(L, K)` for every `i : Fin s`. -/
theorem mem_coboundary_iff_forall_component
    (b : Module.Basis (Fin s) K V) (ω : CompatibleTwoCocycle K L V) :
    secondCohomologyMk K L V ω = 0 ↔
      ∀ i : Fin s, secondCohomologyMk K L K (cocycleComponent b ω i) = 0 := by
  rw [← map_zero (secondCohomologyMk K L V), secondCohomologyMk_eq_iff, sub_zero]
  simp_rw [← map_zero (secondCohomologyMk K L K), secondCohomologyMk_eq_iff, sub_zero]
  exact exists_d₁₂Compatible_iff_forall_cocycleComponent b ω

end BasisComponents

section CentralComponents

universe u v w

/-- Definition 3.24: a compatible Lie algebra `L` over `K` has a central component if it
decomposes as a direct sum `L = I ⊕ Z₀` of a subalgebra `I` and a `1`-dimensional central ideal
`Z₀ ⊆ Z(L)`. -/
def HasCentralComponent (K : Type u) (L : Type v)
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L] :
    Prop :=
  ∃ (Z₀ : CompatibleLieIdeal K L) (I : CompatibleLieSubalgebra K L),
    Module.finrank K Z₀.toSubmodule = 1 ∧
    Z₀.toSubmodule ≤ (CompatibleLieAlgebra.center K L).toSubmodule ∧
    IsCompl I.toSubmodule Z₀.toSubmodule

/-- Remark 3.25(i): any subalgebra `I` complementing a central ideal `Z₀ ⊆ Z(L)` contains the
commutator ideal `⟦L, L⟧`. -/
theorem commutator_le_of_isCompl_central {K : Type u} {L : Type v}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    {Z₀ : CompatibleLieIdeal K L} {I : CompatibleLieSubalgebra K L}
    (hZ : Z₀.toSubmodule ≤ (CompatibleLieAlgebra.center K L).toSubmodule)
    (hcompl : IsCompl I.toSubmodule Z₀.toSubmodule) :
    CompatibleLieAlgebra.commutator K L ⊤ ⊤ ≤ I.toSubmodule := by
  have hsplit : ∀ z : L, ∃ a ∈ I.toSubmodule, ∃ c ∈ Z₀.toSubmodule, a + c = z := fun z ↦
    Submodule.mem_sup.mp (by rw [hcompl.sup_eq_top]; trivial)
  refine Submodule.span_le.mpr ?_
  rintro z ⟨x, -, y, -, hbr⟩
  rcases hsplit x with ⟨a₁, ha₁, c₁, hc₁, rfl⟩
  rcases hsplit y with ⟨a₂, ha₂, c₂, hc₂, rfl⟩
  have hc₁Z := (CompatibleLieAlgebra.mem_center_iff K L c₁).mp (hZ hc₁)
  have hc₂Z := (CompatibleLieAlgebra.mem_center_iff K L c₂).mp (hZ hc₂)
  rcases hbr with hbr | hbr
  · have h1 : ⁅a₁ + c₁, a₂ + c₂⁆₁ = ⁅a₁, a₂⁆₁ := by
      simp only [map_add, AddMonoidHom.add_apply, hc₁Z.1]
      rw [CompatibleLieAlgebra.bracket₁_skew a₁ c₂, hc₂Z.1, neg_zero]; simp only [add_zero]
    rw [hbr, h1]; exact I.bracket₁_mem' ha₁ ha₂
  · have h2 : ⁅a₁ + c₁, a₂ + c₂⁆₂ = ⁅a₁, a₂⁆₂ := by
      simp only [map_add, AddMonoidHom.add_apply, hc₁Z.2]
      rw [CompatibleLieAlgebra.bracket₂_skew a₁ c₂, hc₂Z.2, neg_zero]; simp only [add_zero]
    rw [hbr, h2]; exact I.bracket₂_mem' ha₁ ha₂

/-- Remark 3.25(i): any subalgebra `I` complementing a central ideal `Z₀ ⊆ Z(L)` is a two-sided
compatible Lie ideal of `L`. -/
def centralComplementIdeal {K : Type u} {L : Type v}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    {Z₀ : CompatibleLieIdeal K L} (I : CompatibleLieSubalgebra K L)
    (hZ : Z₀.toSubmodule ≤ (CompatibleLieAlgebra.center K L).toSubmodule)
    (hcompl : IsCompl I.toSubmodule Z₀.toSubmodule) :
    CompatibleLieIdeal K L where
  toSubmodule := I.toSubmodule
  bracket₁_mem_left' x {y} _ :=
    commutator_le_of_isCompl_central hZ hcompl
      (Submodule.subset_span ⟨x, trivial, y, trivial, Or.inl rfl⟩)
  bracket₂_mem_left' x {y} _ :=
    commutator_le_of_isCompl_central hZ hcompl
      (Submodule.subset_span ⟨x, trivial, y, trivial, Or.inr rfl⟩)

/-- **Remark 3.25(ii)**: having a central component is equivalent to admitting a direct-sum
decomposition `L = I ⊕ Z` for a nonzero central ideal `Z ≤ Z(L)` and a subalgebra `I`. -/
theorem hasCentralComponent_iff_exists_isCompl_nontrivial_central
    (K : Type u) (L : Type v)
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L] :
    HasCentralComponent K L ↔
      ∃ (Z : CompatibleLieIdeal K L) (I : CompatibleLieSubalgebra K L),
        Z.toSubmodule ≠ ⊥ ∧
        Z.toSubmodule ≤ (CompatibleLieAlgebra.center K L).toSubmodule ∧
        IsCompl I.toSubmodule Z.toSubmodule := by
  constructor
  · rintro ⟨Z₀, I, hdim, hZ, hcompl⟩
    refine ⟨Z₀, I, fun hbot ↦ ?_, hZ, hcompl⟩
    rw [hbot, finrank_bot] at hdim
    exact zero_ne_one hdim
  · rintro ⟨Z, I, hZne, hZ, hcompl⟩
    obtain ⟨z, hzZ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZne
    have hzC := (CompatibleLieAlgebra.mem_center_iff K L z).mp (hZ hzZ)
    let Z₀ : CompatibleLieIdeal K L :=
      { toSubmodule := Submodule.span K {z}
        bracket₁_mem_left' := fun x {y} hy ↦ by
          rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
          rw [CompatibleLieAlgebra.lie₁_smul, CompatibleLieAlgebra.bracket₁_skew,
            hzC.1 x, neg_zero, smul_zero]
          exact Submodule.zero_mem _
        bracket₂_mem_left' := fun x {y} hy ↦ by
          rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
          rw [CompatibleLieAlgebra.lie₂_smul, CompatibleLieAlgebra.bracket₂_skew,
            hzC.2 x, neg_zero, smul_zero]
          exact Submodule.zero_mem _ }
    let zSub : Z.toSubmodule := ⟨z, hzZ⟩
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (Submodule.span K ({zSub} : Set Z.toSubmodule))
    let W : Submodule K L := W'.map Z.toSubmodule.subtype
    have hWZ : W ≤ Z.toSubmodule := Submodule.map_subtype_le Z.toSubmodule W'
    let I' : CompatibleLieSubalgebra K L :=
      { toSubmodule := I.toSubmodule ⊔ W
        bracket₁_mem' := fun {x y} hx hy ↦ by
          rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, w₁, hw₁, rfl⟩
          rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, w₂, hw₂, rfl⟩
          have hw₁C := (CompatibleLieAlgebra.mem_center_iff K L w₁).mp (hZ (hWZ hw₁))
          have hw₂C := (CompatibleLieAlgebra.mem_center_iff K L w₂).mp (hZ (hWZ hw₂))
          have h1 : ⁅a₁ + w₁, a₂ + w₂⁆₁ = ⁅a₁, a₂⁆₁ := by
            simp only [map_add, AddMonoidHom.add_apply, hw₁C.1]
            rw [CompatibleLieAlgebra.bracket₁_skew a₁ w₂, hw₂C.1, neg_zero]; simp only [add_zero]
          rw [h1]
          exact Submodule.mem_sup_left (I.bracket₁_mem' ha₁ ha₂)
        bracket₂_mem' := fun {x y} hx hy ↦ by
          rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, w₁, hw₁, rfl⟩
          rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, w₂, hw₂, rfl⟩
          have hw₁C := (CompatibleLieAlgebra.mem_center_iff K L w₁).mp (hZ (hWZ hw₁))
          have hw₂C := (CompatibleLieAlgebra.mem_center_iff K L w₂).mp (hZ (hWZ hw₂))
          have h2 : ⁅a₁ + w₁, a₂ + w₂⁆₂ = ⁅a₁, a₂⁆₂ := by
            simp only [map_add, AddMonoidHom.add_apply, hw₁C.2]
            rw [CompatibleLieAlgebra.bracket₂_skew a₁ w₂, hw₂C.2, neg_zero]; simp only [add_zero]
          rw [h2]
          exact Submodule.mem_sup_left (I.bracket₂_mem' ha₁ ha₂) }
    refine ⟨Z₀, I', finrank_span_singleton hz0,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hZ hzZ)), ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro x ⟨hxIW, hxZ₀⟩
      rcases Submodule.mem_sup.mp hxIW with ⟨a, haI, w, hwW, haw⟩
      have hZ₀leZ : Z₀.toSubmodule ≤ Z.toSubmodule :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzZ)
      have hxZ : x ∈ Z.toSubmodule := hZ₀leZ hxZ₀
      have hwZ : w ∈ Z.toSubmodule := hWZ hwW
      have haZ : a ∈ Z.toSubmodule := by
        have : a = x - w := eq_sub_of_add_eq haw
        rw [this]
        exact Z.toSubmodule.sub_mem hxZ hwZ
      have ha0 : a = 0 := (Submodule.mem_bot K).mp (hcompl.disjoint.eq_bot ▸ ⟨haI, haZ⟩)
      have hxw : x = w := by simpa [ha0] using haw.symm
      rw [hxw] at hxZ₀
      rcases Submodule.mem_span_singleton.mp hxZ₀ with ⟨c, hcx⟩
      rcases Submodule.mem_map.mp hwW with ⟨w', hw'W', hww'⟩
      have hmem : (⟨w, hwZ⟩ : Z.toSubmodule) ∈
          Submodule.span K ({zSub} : Set Z.toSubmodule) ⊓ W' :=
        ⟨Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hcx⟩,
          (Subtype.ext hww' : w' = ⟨w, hwZ⟩) ▸ hw'W'⟩
      rw [hW'.disjoint.eq_bot, Submodule.mem_bot, Subtype.ext_iff] at hmem
      change w = 0 at hmem
      simp [hxw, hmem]
    · rw [eq_top_iff]
      intro x _
      obtain ⟨a, haI, z', hz'Z, haz'⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ trivial : x ∈ I.toSubmodule ⊔ Z.toSubmodule)
      obtain ⟨s, hs, w', hw'W', hsw'⟩ :=
        Submodule.mem_sup.mp
          (hW'.sup_eq_top ▸ trivial :
            (⟨z', hz'Z⟩ : Z.toSubmodule) ∈ Submodule.span K ({zSub} : Set Z.toSubmodule) ⊔ W')
      rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
      have hz'eq : z' = c • z + w'.1 := by
        simpa [zSub] using congr_arg Subtype.val hsw'.symm
      have hxeq : x = (a + w'.1) + c • z := by
        calc
          x = a + z' := haz'.symm
          _ = a + (c • z + w'.1) := by rw [hz'eq]
          _ = (a + w'.1) + c • z := by abel
      rw [hxeq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem _
          (Submodule.mem_sup_left haI) (Submodule.mem_sup_right ⟨w', hw'W', rfl⟩)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))

/-- Having a central component is preserved under compatible Lie algebra isomorphisms. -/
theorem hasCentralComponent_of_equiv {K : Type u} {L : Type v} {L' : Type w}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup L'] [Module K L'] [CompatibleLieRing L'] [CompatibleLieAlgebra K L']
    (φ : CompatibleLieEquiv K L L') (h : HasCentralComponent K L) :
    HasCentralComponent K L' := by
  rcases h with ⟨Z₀, I, hdim, hZ, hcompl⟩
  refine ⟨{ toSubmodule := Z₀.toSubmodule.map φ.toLinearEquiv.toLinearMap
            bracket₁_mem_left' := by
              rintro x' _ ⟨y, hy, rfl⟩
              refine ⟨⁅φ.symm x', y⁆₁, Z₀.bracket₁_mem_left' _ hy, ?_⟩
              change φ ⁅φ.symm x', y⁆₁ = ⁅x', φ y⁆₁
              rw [φ.map_bracket₁, φ.apply_symm_apply]
            bracket₂_mem_left' := by
              rintro x' _ ⟨y, hy, rfl⟩
              refine ⟨⁅φ.symm x', y⁆₂, Z₀.bracket₂_mem_left' _ hy, ?_⟩
              change φ ⁅φ.symm x', y⁆₂ = ⁅x', φ y⁆₂
              rw [φ.map_bracket₂, φ.apply_symm_apply] },
    { toSubmodule := I.toSubmodule.map φ.toLinearEquiv.toLinearMap
      bracket₁_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨⁅x, y⁆₁, I.bracket₁_mem' hx hy, φ.map_bracket₁ x y⟩
      bracket₂_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨⁅x, y⁆₂, I.bracket₂_mem' hx hy, φ.map_bracket₂ x y⟩ },
    ?_, ?_, ?_⟩
  · exact (Z₀.toSubmodule.equivMapOfInjective
      φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.injective).finrank_eq.symm.trans hdim
  · rw [← φ.map_center]; exact Submodule.map_mono hZ
  · exact hcompl.map (Submodule.orderIsoMapComap φ.toLinearEquiv)

private def extLinearEquiv {K : Type u} {L : Type v} {V : Type w}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V] (ω : CompatibleTwoCocycle K L V) :
    CompatibleCentralExtension K L V ω ≃ₗ[K] L × V where
  toFun p := (p.base, p.fiber)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Remark 3.25(iii) (direct-sum realization)**: `L` has a central component if and only if
it is isomorphic to the direct sum `H.Elem ⊕ K` (`CompatibleCentralExtension K H.Elem K 0`)
for some compatible Lie subalgebra `H` of `L`. -/
theorem hasCentralComponent_iff_exists_equiv_trivialExt
    (K : Type u) (L : Type v)
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L] :
    HasCentralComponent K L ↔
      ∃ H : CompatibleLieSubalgebra K L,
        Nonempty (CompatibleLieEquiv K L (CompatibleCentralExtension K H.Elem K 0)) := by
  constructor
  · rintro ⟨Z₀, I, hdim, hZ, hcompl⟩
    have hZne : Z₀.toSubmodule ≠ ⊥ := fun hbot ↦
      zero_ne_one (by rw [hbot, finrank_bot] at hdim; exact hdim)
    obtain ⟨z, hzZ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZne
    have hzsub0 : (⟨z, hzZ⟩ : Z₀.toSubmodule) ≠ 0 := Subtype.coe_ne_coe.mp hz0
    have : FiniteDimensional K Z₀.toSubmodule := FiniteDimensional.of_finrank_pos (by omega)
    have htop1 : Submodule.span K {(⟨z, hzZ⟩ : Z₀.toSubmodule)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hzsub0).trans hdim.symm)
    let gZ : Z₀.toSubmodule ≃ₗ[K] K :=
      (LinearEquiv.ofTop _ htop1).symm.trans
        (LinearEquiv.toSpanNonzeroSingleton K Z₀.toSubmodule ⟨z, hzZ⟩ hzsub0).symm
    let eComp := Submodule.prodEquivOfIsCompl I.toSubmodule Z₀.toSubmodule hcompl
    let eLin : L ≃ₗ[K] CompatibleCentralExtension K I.Elem K 0 :=
      eComp.symm.trans
        (((CompatibleLieSubalgebra.Elem.linearEquiv I).symm.prodCongr gZ).trans
          (extLinearEquiv (0 : CompatibleTwoCocycle K I.Elem K)).symm)
    have hcomp : ∀ x : L, (eComp.symm x).1.1 + (eComp.symm x).2.1 = x := fun x ↦ by
      have h := eComp.apply_symm_apply x
      simpa [eComp] using h
    refine ⟨I, ⟨{
      toLinearEquiv := eLin
      map_bracket₁' := fun x y ↦ by
        have hx := hcomp x
        have hy := hcomp y
        have hzxC := (CompatibleLieAlgebra.mem_center_iff K L (eComp.symm x).2.1).mp
          (hZ (eComp.symm x).2.2)
        have hzyC := (CompatibleLieAlgebra.mem_center_iff K L (eComp.symm y).2.1).mp
          (hZ (eComp.symm y).2.2)
        have hbr : ⁅x, y⁆₁ = ⁅(eComp.symm x).1.1, (eComp.symm y).1.1⁆₁ := by
          conv_lhs => rw [← hx, ← hy]
          simp only [map_add, AddMonoidHom.add_apply, hzxC.1]
          rw [CompatibleLieAlgebra.bracket₁_skew _ (eComp.symm y).2.1, hzyC.1, neg_zero]
          simp only [add_zero]
        have hmem : ⁅(eComp.symm x).1.1, (eComp.symm y).1.1⁆₁ ∈ I.toSubmodule :=
          I.bracket₁_mem' (eComp.symm x).1.2 (eComp.symm y).1.2
        have hsymm : eComp.symm ⁅x, y⁆₁ =
            (⟨⁅(eComp.symm x).1.1, (eComp.symm y).1.1⁆₁, hmem⟩, 0) := by
          rw [hbr]
          exact Submodule.prodEquivOfIsCompl_symm_apply_left I.toSubmodule Z₀.toSubmodule
            hcompl ⟨_, hmem⟩
        refine CompatibleCentralExtension.ext ?_ ?_
        · apply CompatibleLieSubalgebra.Elem.ext
          change (eLin ⁅x, y⁆₁).base.val = ⁅(eLin x).base, (eLin y).base⁆₁.val
          rw [CompatibleLieSubalgebra.Elem.bracket₁_val]
          dsimp only [eLin, LinearEquiv.trans_apply]
          rw [hsymm]
          rfl
        · change (eLin ⁅x, y⁆₁).fiber = 0
          dsimp only [eLin, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
          rw [hsymm, map_zero]
          rfl
      map_bracket₂' := fun x y ↦ by
        have hx := hcomp x
        have hy := hcomp y
        have hzxC := (CompatibleLieAlgebra.mem_center_iff K L (eComp.symm x).2.1).mp
          (hZ (eComp.symm x).2.2)
        have hzyC := (CompatibleLieAlgebra.mem_center_iff K L (eComp.symm y).2.1).mp
          (hZ (eComp.symm y).2.2)
        have hbr : ⁅x, y⁆₂ = ⁅(eComp.symm x).1.1, (eComp.symm y).1.1⁆₂ := by
          conv_lhs => rw [← hx, ← hy]
          simp only [map_add, AddMonoidHom.add_apply, hzxC.2]
          rw [CompatibleLieAlgebra.bracket₂_skew _ (eComp.symm y).2.1, hzyC.2, neg_zero]
          simp only [add_zero]
        have hmem : ⁅(eComp.symm x).1.1, (eComp.symm y).1.1⁆₂ ∈ I.toSubmodule :=
          I.bracket₂_mem' (eComp.symm x).1.2 (eComp.symm y).1.2
        have hsymm : eComp.symm ⁅x, y⁆₂ =
            (⟨⁅(eComp.symm x).1.1, (eComp.symm y).1.1⁆₂, hmem⟩, 0) := by
          rw [hbr]
          exact Submodule.prodEquivOfIsCompl_symm_apply_left I.toSubmodule Z₀.toSubmodule
            hcompl ⟨_, hmem⟩
        refine CompatibleCentralExtension.ext ?_ ?_
        · apply CompatibleLieSubalgebra.Elem.ext
          change (eLin ⁅x, y⁆₂).base.val = ⁅(eLin x).base, (eLin y).base⁆₂.val
          rw [CompatibleLieSubalgebra.Elem.bracket₂_val]
          dsimp only [eLin, LinearEquiv.trans_apply]
          rw [hsymm]
          rfl
        · change (eLin ⁅x, y⁆₂).fiber = 0
          dsimp only [eLin, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, Prod.map_apply]
          rw [hsymm, map_zero]
          rfl }⟩⟩
  · rintro ⟨H, ⟨Φ⟩⟩
    let Z₀ : CompatibleLieIdeal K (CompatibleCentralExtension K H.Elem K 0) :=
      { toSubmodule :=
          { carrier := {p | p.base = 0}
            add_mem' := fun ha hb ↦ by change _ + _ = 0; rw [ha, hb, add_zero]
            zero_mem' := rfl
            smul_mem' := fun r _ ha ↦ by change r • _ = 0; rw [ha, smul_zero] }
        bracket₁_mem_left' := fun p {q} hq ↦ by
          change ⁅p.base, q.base⁆₁ = 0; rw [hq, map_zero]
        bracket₂_mem_left' := fun p {q} hq ↦ by
          change ⁅p.base, q.base⁆₂ = 0; rw [hq, map_zero] }
    let I : CompatibleLieSubalgebra K (CompatibleCentralExtension K H.Elem K 0) :=
      { toSubmodule :=
          { carrier := {p | p.fiber = 0}
            add_mem' := fun ha hb ↦ by change _ + _ = 0; rw [ha, hb, add_zero]
            zero_mem' := rfl
            smul_mem' := fun r _ ha ↦ by change r • _ = 0; rw [ha, smul_zero] }
        bracket₁_mem' := fun _ _ ↦ rfl
        bracket₂_mem' := fun _ _ ↦ rfl }
    let eZ : Z₀.toSubmodule ≃ₗ[K] K :=
      { toFun := fun p ↦ p.1.fiber
        invFun := fun c ↦ ⟨⟨0, c⟩, rfl⟩
        left_inv := fun p ↦ Subtype.ext (CompatibleCentralExtension.ext p.2.symm rfl)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hZdim : Module.finrank K Z₀.toSubmodule = 1 :=
      eZ.finrank_eq.trans (Module.finrank_self K)
    have hZle : Z₀.toSubmodule ≤
        (CompatibleLieAlgebra.center K (CompatibleCentralExtension K H.Elem K 0)).toSubmodule := by
      intro p hp
      rw [mem_center_compatibleCentralExtension]
      change p.base = 0 at hp
      rw [hp]
      exact ⟨(CompatibleLieAlgebra.center K H.Elem).toSubmodule.zero_mem, Submodule.zero_mem _⟩
    have hcompl : IsCompl I.toSubmodule Z₀.toSubmodule := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      constructor
      · rw [eq_bot_iff]
        rintro p ⟨hpI, hpZ⟩
        change p.fiber = 0 at hpI
        change p.base = 0 at hpZ
        exact CompatibleCentralExtension.ext hpZ hpI
      · rw [eq_top_iff]
        intro p _
        have hp : p = ⟨p.base, 0⟩ + ⟨0, p.fiber⟩ := by
          ext <;> simp
        rw [hp]
        exact Submodule.add_mem _ (Submodule.mem_sup_left rfl) (Submodule.mem_sup_right rfl)
    exact hasCentralComponent_of_equiv Φ.symm ⟨Z₀, I, hZdim, hZle, hcompl⟩

private theorem equiv_of_trivialExt_equiv_of_fiber_ne
    {K : Type u} {L₁ : Type v} {L₂ : Type w}
    [Field K] [AddCommGroup L₁] [Module K L₁] [CompatibleLieRing L₁] [CompatibleLieAlgebra K L₁]
    [FiniteDimensional K L₁]
    [AddCommGroup L₂] [Module K L₂] [CompatibleLieRing L₂] [CompatibleLieAlgebra K L₂]
    [FiniteDimensional K L₂]
    (hdim : Module.finrank K L₁ = Module.finrank K L₂)
    (Φ : CompatibleLieEquiv K
      (CompatibleCentralExtension K L₁ K 0) (CompatibleCentralExtension K L₂ K 0))
    (hc : (Φ ⟨0, 1⟩).fiber ≠ 0) :
    Nonempty (CompatibleLieEquiv K L₁ L₂) := by
  let z₂ : L₂ := (Φ ⟨0, 1⟩).base
  let c₂ : K := (Φ ⟨0, 1⟩).fiber
  have hz₂C : z₂ ∈ (CompatibleLieAlgebra.center K L₂).toSubmodule := by
    have hmem₁ : (⟨0, 1⟩ : CompatibleCentralExtension K L₁ K 0) ∈
        (CompatibleLieAlgebra.center K (CompatibleCentralExtension K L₁ K 0)).toSubmodule := by
      rw [mem_center_compatibleCentralExtension]
      exact ⟨(CompatibleLieAlgebra.center K L₁).toSubmodule.zero_mem, Submodule.zero_mem _⟩
    have hmem₂ : Φ ⟨0, 1⟩ ∈
        (CompatibleLieAlgebra.center K (CompatibleCentralExtension K L₂ K 0)).toSubmodule := by
      rw [← Φ.map_center]
      exact Submodule.mem_map_of_mem hmem₁
    exact ((mem_center_compatibleCentralExtension (0 : CompatibleTwoCocycle K L₂ K)
      (Φ ⟨0, 1⟩)).mp hmem₂).1
  have hz₂C' := (CompatibleLieAlgebra.mem_center_iff K L₂ z₂).mp hz₂C
  let f : L₁ →ₗ[K] L₂ :=
    { toFun := fun x ↦ (Φ ⟨x, 0⟩).base - ((Φ ⟨x, 0⟩).fiber / c₂) • z₂
      map_add' := fun x y ↦ by
        have hxy : (⟨x + y, 0⟩ : CompatibleCentralExtension K L₁ K 0) = ⟨x, 0⟩ + ⟨y, 0⟩ := by
          ext <;> simp
        rw [hxy, map_add, CompatibleCentralExtension.add_base,
          CompatibleCentralExtension.add_fiber, add_div, add_smul]
        abel
      map_smul' := fun r x ↦ by
        have hrx : (⟨r • x, 0⟩ : CompatibleCentralExtension K L₁ K 0) = r • ⟨x, 0⟩ := by
          ext <;> simp
        rw [hrx, map_smul, CompatibleCentralExtension.smul_base,
          CompatibleCentralExtension.smul_fiber, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul,
          RingHom.id_apply] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hbase : (Φ ⟨x, 0⟩).base = ((Φ ⟨x, 0⟩).fiber / c₂) • z₂ := sub_eq_zero.mp hx
    let r : K := (Φ ⟨x, 0⟩).fiber / c₂
    have hzero_smul : (⟨0, r⟩ : CompatibleCentralExtension K L₁ K 0) = r • ⟨0, 1⟩ := by
      ext <;> simp
    have hΦ_eq : Φ ⟨0, r⟩ = Φ ⟨x, 0⟩ := by
      rw [hzero_smul, map_smul]
      ext
      · change r • z₂ = (Φ ⟨x, 0⟩).base
        exact hbase.symm
      · change r * c₂ = (Φ ⟨x, 0⟩).fiber
        exact div_mul_cancel₀ _ hc
    exact congr_arg CompatibleCentralExtension.base (Φ.toLinearEquiv.injective hΦ_eq).symm
  have hz₂C₁_right : ∀ y : L₂, ⁅y, z₂⁆₁ = 0 := fun y ↦ by
    rw [CompatibleLieAlgebra.bracket₁_skew, hz₂C'.1, neg_zero]
  have hz₂C₂_right : ∀ y : L₂, ⁅y, z₂⁆₂ = 0 := fun y ↦ by
    rw [CompatibleLieAlgebra.bracket₂_skew, hz₂C'.2, neg_zero]
  let e : L₁ ≃ₗ[K] L₂ :=
    LinearEquiv.ofBijective f
      ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf_inj⟩
  exact ⟨{
    toLinearEquiv := e
    map_bracket₁' := fun x y ↦ by
      have hbr : (⟨⁅x, y⁆₁, 0⟩ : CompatibleCentralExtension K L₁ K 0) =
          ⁅(⟨x, 0⟩ : CompatibleCentralExtension K L₁ K 0), ⟨y, 0⟩⁆₁ := by
        ext <;> simp
      have hΦbr : Φ ⟨⁅x, y⁆₁, 0⟩ = ⁅Φ ⟨x, 0⟩, Φ ⟨y, 0⟩⁆₁ := by rw [hbr, Φ.map_bracket₁]
      have hfib0 : (Φ ⟨⁅x, y⁆₁, 0⟩).fiber = 0 := by rw [hΦbr]; rfl
      have hbase_eq : (Φ ⟨⁅x, y⁆₁, 0⟩).base = ⁅(Φ ⟨x, 0⟩).base, (Φ ⟨y, 0⟩).base⁆₁ := by
        rw [hΦbr]; rfl
      change (Φ ⟨⁅x, y⁆₁, 0⟩).base - ((Φ ⟨⁅x, y⁆₁, 0⟩).fiber / c₂) • z₂ = ⁅f x, f y⁆₁
      rw [hfib0, zero_div, zero_smul, sub_zero, hbase_eq]
      dsimp [f]
      simp only [map_sub, AddMonoidHom.sub_apply, CompatibleLieAlgebra.bracket₁_smul,
        CompatibleLieAlgebra.smul_bracket₁, hz₂C'.1, hz₂C₁_right, smul_zero, sub_zero]
    map_bracket₂' := fun x y ↦ by
      have hbr : (⟨⁅x, y⁆₂, 0⟩ : CompatibleCentralExtension K L₁ K 0) =
          ⁅(⟨x, 0⟩ : CompatibleCentralExtension K L₁ K 0), ⟨y, 0⟩⁆₂ := by
        ext <;> simp
      have hΦbr : Φ ⟨⁅x, y⁆₂, 0⟩ = ⁅Φ ⟨x, 0⟩, Φ ⟨y, 0⟩⁆₂ := by rw [hbr, Φ.map_bracket₂]
      have hfib0 : (Φ ⟨⁅x, y⁆₂, 0⟩).fiber = 0 := by rw [hΦbr]; rfl
      have hbase_eq : (Φ ⟨⁅x, y⁆₂, 0⟩).base = ⁅(Φ ⟨x, 0⟩).base, (Φ ⟨y, 0⟩).base⁆₂ := by
        rw [hΦbr]; rfl
      change (Φ ⟨⁅x, y⁆₂, 0⟩).base - ((Φ ⟨⁅x, y⁆₂, 0⟩).fiber / c₂) • z₂ = ⁅f x, f y⁆₂
      rw [hfib0, zero_div, zero_smul, sub_zero, hbase_eq]
      dsimp [f]
      simp only [map_sub, AddMonoidHom.sub_apply, CompatibleLieAlgebra.bracket₂_smul,
        CompatibleLieAlgebra.smul_bracket₂, hz₂C'.2, hz₂C₂_right, smul_zero, sub_zero] }⟩

/-- **Remark 3.25(iii) (direct-sum cancellation)**: if `L₁` and `L₂` are finite-dimensional
compatible Lie algebras over `K` such that `L₁ ⊕ K ≃ L₂ ⊕ K` (as trivial `1`-dimensional
central extensions), then `L₁ ≃ L₂`. -/
theorem equiv_of_trivialExt_equiv
    {K : Type u} {L₁ : Type v} {L₂ : Type w}
    [Field K] [AddCommGroup L₁] [Module K L₁] [CompatibleLieRing L₁] [CompatibleLieAlgebra K L₁]
    [FiniteDimensional K L₁]
    [AddCommGroup L₂] [Module K L₂] [CompatibleLieRing L₂] [CompatibleLieAlgebra K L₂]
    [FiniteDimensional K L₂]
    (h : Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K L₁ K 0) (CompatibleCentralExtension K L₂ K 0))) :
    Nonempty (CompatibleLieEquiv K L₁ L₂) := by
  rcases h with ⟨Φ⟩
  have hprod : (L₁ × K) ≃ₗ[K] (L₂ × K) :=
    (extLinearEquiv (0 : CompatibleTwoCocycle K L₁ K)).symm.trans
      (Φ.toLinearEquiv.trans (extLinearEquiv (0 : CompatibleTwoCocycle K L₂ K)))
  have hdim_prod := hprod.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hdim_prod
  have hdim : Module.finrank K L₁ = Module.finrank K L₂ := by omega
  by_cases hc₂ : (Φ ⟨0, 1⟩).fiber ≠ 0
  · exact equiv_of_trivialExt_equiv_of_fiber_ne hdim Φ hc₂
  · by_cases hc₁ : (Φ.symm ⟨0, 1⟩).fiber ≠ 0
    · obtain ⟨Ψ⟩ := equiv_of_trivialExt_equiv_of_fiber_ne hdim.symm Φ.symm hc₁
      exact ⟨Ψ.symm⟩
    · have hΦ01 : Φ ⟨0, 1⟩ = ⟨(Φ ⟨0, 1⟩).base, 0⟩ := by
        ext <;> [rfl; exact not_not.mp hc₂]
      have hsymm01 : Φ.symm ⟨0, 1⟩ = ⟨(Φ.symm ⟨0, 1⟩).base, 0⟩ := by
        ext <;> [rfl; exact not_not.mp hc₁]
      let z₂ : L₂ := (Φ ⟨0, 1⟩).base
      let x₁ : L₁ := (Φ.symm ⟨0, 1⟩).base
      have hΦx₁ : Φ ⟨x₁, 0⟩ = ⟨0, 1⟩ := by
        have : (⟨x₁, 0⟩ : CompatibleCentralExtension K L₁ K 0) = Φ.symm ⟨0, 1⟩ :=
          hsymm01.symm
        rw [this, Φ.apply_symm_apply]
      have hz₂C : z₂ ∈ (CompatibleLieAlgebra.center K L₂).toSubmodule := by
        have hmem₁ : (⟨0, 1⟩ : CompatibleCentralExtension K L₁ K 0) ∈
            (CompatibleLieAlgebra.center K (CompatibleCentralExtension K L₁ K 0)).toSubmodule := by
          rw [mem_center_compatibleCentralExtension]
          exact ⟨(CompatibleLieAlgebra.center K L₁).toSubmodule.zero_mem, Submodule.zero_mem _⟩
        have hmem₂ : Φ ⟨0, 1⟩ ∈
            (CompatibleLieAlgebra.center K (CompatibleCentralExtension K L₂ K 0)).toSubmodule := by
          rw [← Φ.map_center]
          exact Submodule.mem_map_of_mem hmem₁
        exact ((mem_center_compatibleCentralExtension (0 : CompatibleTwoCocycle K L₂ K)
          (Φ ⟨0, 1⟩)).mp hmem₂).1
      have hz₂C' := (CompatibleLieAlgebra.mem_center_iff K L₂ z₂).mp hz₂C
      have hz₂C₁_right : ∀ y : L₂, ⁅y, z₂⁆₁ = 0 := fun y ↦ by
        rw [CompatibleLieAlgebra.bracket₁_skew, hz₂C'.1, neg_zero]
      have hz₂C₂_right : ∀ y : L₂, ⁅y, z₂⁆₂ = 0 := fun y ↦ by
        rw [CompatibleLieAlgebra.bracket₂_skew, hz₂C'.2, neg_zero]
      let ψ : L₁ →ₗ[K] L₂ :=
        { toFun := fun x ↦ (Φ ⟨x, 0⟩).base + (Φ ⟨x, 0⟩).fiber • z₂
          map_add' := fun x y ↦ by
            have hxy : (⟨x + y, 0⟩ : CompatibleCentralExtension K L₁ K 0) = ⟨x, 0⟩ + ⟨y, 0⟩ := by
              ext <;> simp
            rw [hxy, map_add, CompatibleCentralExtension.add_base,
              CompatibleCentralExtension.add_fiber, add_smul]
            abel
          map_smul' := fun r x ↦ by
            have hrx : (⟨r • x, 0⟩ : CompatibleCentralExtension K L₁ K 0) = r • ⟨x, 0⟩ := by
              ext <;> simp
            rw [hrx, map_smul, CompatibleCentralExtension.smul_base,
              CompatibleCentralExtension.smul_fiber, smul_eq_mul, smul_add, smul_smul,
              RingHom.id_apply] }
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have hbase : (Φ ⟨x, 0⟩).base = -((Φ ⟨x, 0⟩).fiber • z₂) := eq_neg_of_add_eq_zero_left hx
        let a : K := (Φ ⟨x, 0⟩).fiber
        have hsplit : (⟨a • x₁, -a⟩ : CompatibleCentralExtension K L₁ K 0) =
            a • ⟨x₁, 0⟩ - a • ⟨0, 1⟩ := by
          ext <;> simp [sub_eq_add_neg]
        have hΦeq : Φ ⟨a • x₁, -a⟩ = Φ ⟨x, 0⟩ := by
          rw [hsplit, map_sub, map_smul, map_smul, hΦx₁, hΦ01]
          refine CompatibleCentralExtension.ext ?_ ?_
          · rw [CompatibleCentralExtension.sub_base, CompatibleCentralExtension.smul_base,
              CompatibleCentralExtension.smul_base, smul_zero, zero_sub, hbase]
          · rw [CompatibleCentralExtension.sub_fiber, CompatibleCentralExtension.smul_fiber,
              CompatibleCentralExtension.smul_fiber, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
              sub_zero]
        have heq := Φ.toLinearEquiv.injective hΦeq
        have ha0 : a = 0 := neg_eq_zero.mp (congr_arg CompatibleCentralExtension.fiber heq)
        have hxeq : x = a • x₁ := (congr_arg CompatibleCentralExtension.base heq).symm
        rw [hxeq, ha0, zero_smul]
      let e : L₁ ≃ₗ[K] L₂ :=
        LinearEquiv.ofBijective ψ
          ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hψ_inj⟩
      exact ⟨{
        toLinearEquiv := e
        map_bracket₁' := fun x y ↦ by
          have hbr : (⟨⁅x, y⁆₁, 0⟩ : CompatibleCentralExtension K L₁ K 0) =
              ⁅(⟨x, 0⟩ : CompatibleCentralExtension K L₁ K 0), ⟨y, 0⟩⁆₁ := by
            ext <;> simp
          have hΦbr : Φ ⟨⁅x, y⁆₁, 0⟩ = ⁅Φ ⟨x, 0⟩, Φ ⟨y, 0⟩⁆₁ := by rw [hbr, Φ.map_bracket₁]
          have hfib0 : (Φ ⟨⁅x, y⁆₁, 0⟩).fiber = 0 := by rw [hΦbr]; rfl
          have hbase_eq : (Φ ⟨⁅x, y⁆₁, 0⟩).base = ⁅(Φ ⟨x, 0⟩).base, (Φ ⟨y, 0⟩).base⁆₁ := by
            rw [hΦbr]; rfl
          change (Φ ⟨⁅x, y⁆₁, 0⟩).base + (Φ ⟨⁅x, y⁆₁, 0⟩).fiber • z₂ = ⁅ψ x, ψ y⁆₁
          rw [hfib0, zero_smul, add_zero, hbase_eq]
          dsimp [ψ]
          simp only [map_add, AddMonoidHom.add_apply, CompatibleLieAlgebra.bracket₁_smul,
            CompatibleLieAlgebra.smul_bracket₁, hz₂C'.1, hz₂C₁_right, smul_zero, add_zero]
        map_bracket₂' := fun x y ↦ by
          have hbr : (⟨⁅x, y⁆₂, 0⟩ : CompatibleCentralExtension K L₁ K 0) =
              ⁅(⟨x, 0⟩ : CompatibleCentralExtension K L₁ K 0), ⟨y, 0⟩⁆₂ := by
            ext <;> simp
          have hΦbr : Φ ⟨⁅x, y⁆₂, 0⟩ = ⁅Φ ⟨x, 0⟩, Φ ⟨y, 0⟩⁆₂ := by rw [hbr, Φ.map_bracket₂]
          have hfib0 : (Φ ⟨⁅x, y⁆₂, 0⟩).fiber = 0 := by rw [hΦbr]; rfl
          have hbase_eq : (Φ ⟨⁅x, y⁆₂, 0⟩).base = ⁅(Φ ⟨x, 0⟩).base, (Φ ⟨y, 0⟩).base⁆₂ := by
            rw [hΦbr]; rfl
          change (Φ ⟨⁅x, y⁆₂, 0⟩).base + (Φ ⟨⁅x, y⁆₂, 0⟩).fiber • z₂ = ⁅ψ x, ψ y⁆₂
          rw [hfib0, zero_smul, add_zero, hbase_eq]
          dsimp [ψ]
          simp only [map_add, AddMonoidHom.add_apply, CompatibleLieAlgebra.bracket₂_smul,
            CompatibleLieAlgebra.smul_bracket₂, hz₂C'.2, hz₂C₂_right, smul_zero, add_zero] }⟩

/-- Lemma 3.26: an admissible central extension `L_ω` has a central component if and only if the
cohomology classes `[ω₁], …, [ω_s] ∈ H²(L, K)` of its basis components are linearly dependent. -/
theorem hasCentralComponent_centralExtension_iff
    {K : Type u} {L : Type v} {V : Type w}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V] {s : ℕ}
    (b : Module.Basis (Fin s) K V) {ω : CompatibleTwoCocycle K L V}
    (hω : ω.IsAdmissible) :
    HasCentralComponent K (CompatibleCentralExtension K L V ω) ↔
      ¬ LinearIndependent K
        (fun i : Fin s ↦ secondCohomologyMk K L K (cocycleComponent b ω i)) := by
  constructor
  · rintro ⟨Z₀, I, hdim, hZ, hcompl⟩ hli
    have hZne : Z₀.toSubmodule ≠ ⊥ := fun hbot ↦
      zero_ne_one (by rw [hbot, finrank_bot] at hdim; exact hdim)
    obtain ⟨z, hzZ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZne
    have hzbase : z.base = 0 := ((isAdmissible_iff_center_eq_ker ω).mp hω z).mp (hZ hzZ)
    have hzsub0 : (⟨z, hzZ⟩ : Z₀.toSubmodule) ≠ 0 := Subtype.coe_ne_coe.mp hz0
    have : FiniteDimensional K Z₀.toSubmodule := FiniteDimensional.of_finrank_pos (by omega)
    have htop1 : Submodule.span K {(⟨z, hzZ⟩ : Z₀.toSubmodule)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hzsub0).trans hdim.symm)
    let gZ : Z₀.toSubmodule →ₗ[K] K :=
      (LinearEquiv.toSpanNonzeroSingleton K Z₀.toSubmodule ⟨z, hzZ⟩ hzsub0).symm.toLinearMap.comp
        (LinearEquiv.ofTop _ htop1).symm.toLinearMap
    have hgZz : gZ ⟨z, hzZ⟩ = 1 := by
      apply (LinearEquiv.toSpanNonzeroSingleton K Z₀.toSubmodule ⟨z, hzZ⟩ hzsub0).injective
      have htop_symm :
          (LinearEquiv.ofTop _ htop1).symm ⟨z, hzZ⟩ =
            ⟨⟨z, hzZ⟩, Submodule.mem_span_singleton_self _⟩ := rfl
      simp [gZ, htop_symm]
    let eComp := Submodule.prodEquivOfIsCompl I.toSubmodule Z₀.toSubmodule hcompl
    let π : CompatibleCentralExtension K L V ω →ₗ[K] K :=
      gZ.comp ((LinearMap.snd K I.toSubmodule Z₀.toSubmodule).comp eComp.symm.toLinearMap)
    have hπI : ∀ p ∈ I.toSubmodule, π p = 0 := fun p hp ↦ by
      have hsymm : eComp.symm p = (⟨p, hp⟩, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left I.toSubmodule Z₀.toSubmodule hcompl ⟨p, hp⟩
      simp [π, hsymm]
    have hπz : π z = 1 := by
      have hsymm : eComp.symm z = (0, ⟨z, hzZ⟩) :=
        Submodule.prodEquivOfIsCompl_symm_apply_right I.toSubmodule Z₀.toSubmodule hcompl ⟨z, hzZ⟩
      simp [π, hsymm, hgZz]
    let eExt := (extLinearEquiv ω).symm.toLinearMap
    let f : V →ₗ[K] K := π.comp (eExt.comp (LinearMap.inr K L V))
    let φ : L →ₗ[K] K := -(π.comp (eExt.comp (LinearMap.inl K L V)))
    have hf_apply : ∀ v : V, f v = π ⟨0, v⟩ := fun _ ↦ rfl
    have hφ_apply : ∀ x : L, φ x = -π ⟨x, 0⟩ := fun _ ↦ rfl
    have hcomm := commutator_le_of_isCompl_central hZ hcompl
    have hcob : ∑ i : Fin s, f (b i) • cocycleComponent b ω i = d₁₂Compatible K L K φ := by
      ext x y
      · rw [sum_scalarCocycle_val₁, d₁₂Compatible_val₁, hφ_apply]
        have h0 : π ⁅(⟨x, 0⟩ : CompatibleCentralExtension K L V ω), ⟨y, 0⟩⁆₁ = 0 :=
          hπI _ (hcomm (Submodule.subset_span ⟨⟨x, 0⟩, trivial, ⟨y, 0⟩, trivial, Or.inl rfl⟩))
        have hsplit : (⁅(⟨x, 0⟩ : CompatibleCentralExtension K L V ω), ⟨y, 0⟩⁆₁) =
            ⟨⁅x, y⁆₁, 0⟩ + ⟨0, ω.val₁ x y⟩ := by
          ext <;> simp [CompatibleCentralExtension.bracket₁_apply]
        rw [hsplit, map_add, ← hf_apply] at h0
        have hfval :
            f (ω.val₁ x y) = ∑ i : Fin s, f (b i) * (cocycleComponent b ω i).val₁ x y := by
          conv_lhs => rw [← sum_cocycleComponent_val₁ b ω x y, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        rw [← hfval]; exact eq_neg_of_add_eq_zero_right h0
      · rw [sum_scalarCocycle_val₂, d₁₂Compatible_val₂, hφ_apply]
        have h0 : π ⁅(⟨x, 0⟩ : CompatibleCentralExtension K L V ω), ⟨y, 0⟩⁆₂ = 0 :=
          hπI _ (hcomm (Submodule.subset_span ⟨⟨x, 0⟩, trivial, ⟨y, 0⟩, trivial, Or.inr rfl⟩))
        have hsplit : (⁅(⟨x, 0⟩ : CompatibleCentralExtension K L V ω), ⟨y, 0⟩⁆₂) =
            ⟨⁅x, y⁆₂, 0⟩ + ⟨0, ω.val₂ x y⟩ := by
          ext <;> simp [CompatibleCentralExtension.bracket₂_apply]
        rw [hsplit, map_add, ← hf_apply] at h0
        have hfval :
            f (ω.val₂ x y) = ∑ i : Fin s, f (b i) * (cocycleComponent b ω i).val₂ x y := by
          conv_lhs => rw [← sum_cocycleComponent_val₂ b ω x y, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        rw [← hfval]; exact eq_neg_of_add_eq_zero_right h0
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli (fun i ↦ f (b i)) (by
      simp_rw [← map_smul]; rw [← map_sum, hcob, secondCohomologyMk_d₁₂Compatible])
    have hfz : f z.fiber = 1 := by
      have hzpair : (⟨0, z.fiber⟩ : CompatibleCentralExtension K L V ω) = z := by
        ext <;> simp [hzbase]
      rw [hf_apply, hzpair, hπz]
    have hfz0 : f z.fiber = 0 := by rw [← b.sum_repr z.fiber, map_sum]; simp [hcoeff0]
    exact one_ne_zero (hfz.symm.trans hfz0)
  · intro hnotli
    rw [Fintype.not_linearIndependent_iff] at hnotli
    rcases hnotli with ⟨c, hsum, i₀, hci₀⟩
    let v₁ : V := (c i₀)⁻¹ • b i₀
    have hv₁ : v₁ ≠ 0 := smul_ne_zero (inv_ne_zero hci₀) (b.ne_zero i₀)
    have hmk0 : secondCohomologyMk K L K (∑ i : Fin s, c i • cocycleComponent b ω i) = 0 := by
      rw [map_sum]; simp_rw [map_smul]; exact hsum
    obtain ⟨ψ, hψ⟩ :=
      (secondCohomologyMk_eq_iff (R := K) (L := L) (V := K)).mp (hmk0.trans (map_zero _).symm)
    rw [sub_zero] at hψ
    let ω' : CompatibleTwoCocycle K L V := ω - d₁₂Compatible K L V (ψ.smulRight v₁)
    obtain ⟨Φ⟩ := centralExtension_iso_of_cohom_eq (ω := ω) (θ := ω')
      (by dsimp only [ω']; rw [map_sub, secondCohomologyMk_d₁₂Compatible, sub_zero])
    apply hasCentralComponent_of_equiv Φ.symm
    let f : V →ₗ[K] K := b.constr K c
    have hfv₁ : f v₁ = 1 := by simp [f, v₁, inv_mul_cancel₀ hci₀]
    have hfω₁ : ∀ x y : L, f (ω'.val₁ x y) = 0 := fun x y ↦ by
      simp only [ω', CompatibleTwoCocycle.val₁_sub, d₁₂Compatible_val₁,
        LinearMap.smulRight_apply, map_sub, map_smul, hfv₁, smul_eq_mul, mul_one]
      have h1 : f (ω.val₁ x y) = ψ ⁅x, y⁆₁ := by
        conv_lhs => rw [← sum_cocycleComponent_val₁ b ω x y, map_sum]
        have h2 := congr_arg (fun θ ↦ θ.val₁ x y) hψ
        rw [d₁₂Compatible_val₁, sum_scalarCocycle_val₁] at h2
        rw [h2]; refine Finset.sum_congr rfl fun i _ ↦ by simp [f, mul_comm]
      rw [h1, sub_self]
    have hfω₂ : ∀ x y : L, f (ω'.val₂ x y) = 0 := fun x y ↦ by
      simp only [ω', CompatibleTwoCocycle.val₂_sub, d₁₂Compatible_val₂,
        LinearMap.smulRight_apply, map_sub, map_smul, hfv₁, smul_eq_mul, mul_one]
      have h1 : f (ω.val₂ x y) = ψ ⁅x, y⁆₂ := by
        conv_lhs => rw [← sum_cocycleComponent_val₂ b ω x y, map_sum]
        have h2 := congr_arg (fun θ ↦ θ.val₂ x y) hψ
        rw [d₁₂Compatible_val₂, sum_scalarCocycle_val₂] at h2
        rw [h2]; refine Finset.sum_congr rfl fun i _ ↦ by simp [f, mul_comm]
      rw [h1, sub_self]
    let z : CompatibleCentralExtension K L V ω' := ⟨0, v₁⟩
    have hz : z ≠ 0 := fun hz0 ↦ hv₁ (congr_arg CompatibleCentralExtension.fiber hz0)
    let πf : CompatibleCentralExtension K L V ω' →ₗ[K] K :=
      f.comp ((LinearMap.snd K L V).comp (extLinearEquiv ω').toLinearMap)
    refine ⟨{ toSubmodule := Submodule.span K {z}
              bracket₁_mem_left' := by
                rintro p _ hy; rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
                have hbr : (⁅p, r • z⁆₁ : CompatibleCentralExtension K L V ω') = 0 := by
                  ext <;> simp [CompatibleCentralExtension.bracket₁_apply, z]
                rw [hbr]; exact Submodule.zero_mem _
              bracket₂_mem_left' := by
                rintro p _ hy; rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
                have hbr : (⁅p, r • z⁆₂ : CompatibleCentralExtension K L V ω') = 0 := by
                  ext <;> simp [CompatibleCentralExtension.bracket₂_apply, z]
                rw [hbr]; exact Submodule.zero_mem _ },
      { toSubmodule := LinearMap.ker πf
        bracket₁_mem' := fun {p q} _ _ ↦ by
          simp [πf, extLinearEquiv, CompatibleCentralExtension.bracket₁_apply, hfω₁]
        bracket₂_mem' := fun {p q} _ _ ↦ by
          simp [πf, extLinearEquiv, CompatibleCentralExtension.bracket₂_apply, hfω₂] },
      finrank_span_singleton hz,
      by rw [Submodule.span_singleton_le_iff_mem, mem_center_compatibleCentralExtension]; simp [z],
      ?_⟩
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro p ⟨hpI, hpZ⟩
      rcases Submodule.mem_span_singleton.mp hpZ with ⟨r, rfl⟩
      change πf (r • z) = 0 at hpI
      rw [map_smul] at hpI
      have hpz : πf z = 1 := by simp [πf, extLinearEquiv, z, hfv₁]
      rw [hpz, smul_eq_mul, mul_one] at hpI; simp [hpI]
    · rw [codisjoint_iff, eq_top_iff]
      intro p _
      rw [Submodule.mem_sup]
      refine ⟨p - πf p • z, ?_, πf p • z,
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), sub_add_cancel p _⟩
      change πf (p - πf p • z) = 0
      have hpz : πf z = 1 := by simp [πf, extLinearEquiv, z, hfv₁]
      simp [hpz]

/-- Lemma 3.9 (contrapositive form): an admissible central extension `L_ω` has no central
components if and only if the cohomology classes `[ω₁], …, [ω_s] ∈ H²(L, K)` of its basis
components are linearly independent. -/
theorem not_hasCentralComponent_iff_linearIndependent
    {K : Type u} {L : Type v} {V : Type w}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V] {s : ℕ}
    (b : Module.Basis (Fin s) K V) {ω : CompatibleTwoCocycle K L V}
    (hω : ω.IsAdmissible) :
    ¬ HasCentralComponent K (CompatibleCentralExtension K L V ω) ↔
      LinearIndependent K
        (fun i : Fin s ↦ secondCohomologyMk K L K (cocycleComponent b ω i)) := by
  rw [hasCentralComponent_centralExtension_iff b hω, not_not]

end CentralComponents

section GrassmannianOrbit

universe u v w

variable {K : Type u} {L : Type v} {V : Type w}
  [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
  [AddCommGroup V] [Module K V] {s : ℕ}

/-- A `2`-cocycle `ω` is admissible if and only if `Z(M) ⊓ ω.annihilator = ⊥`. -/
theorem isAdmissible_iff_center_inf_annihilator_eq_bot
    {R : Type*} {M : Type*} {W : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [CompatibleLieRing M] [CompatibleLieAlgebra R M]
    [AddCommGroup W] [Module R W] (ω : CompatibleTwoCocycle R M W) :
    ω.IsAdmissible ↔ (CompatibleLieAlgebra.center R M).toSubmodule ⊓ ω.annihilator = ⊥ := by
  rw [isAdmissible_iff_center_eq_ker]
  constructor
  · intro h; ext x; have hx := h ⟨x, 0⟩; rw [mem_center_compatibleCentralExtension] at hx
    simpa using hx
  · intro h p; rw [mem_center_compatibleCentralExtension, h, Submodule.mem_bot]

private theorem finsupp_fin_sum_apply {m : ℕ} {ι : Type*} (f : Fin m → ι →₀ K) (j : ι) :
    (∑ i : Fin m, f i) j = ∑ i : Fin m, f i j := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finsupp.add_apply, ih (fun i ↦ f i.castSucc)]

private theorem cocycleComponent_actGL_equiv (b : Module.Basis (Fin s) K V)
    (f : V ≃ₗ[K] V) (ω : CompatibleTwoCocycle K L V) (j : Fin s) :
    cocycleComponent b (ω.actGL f) j =
      ∑ i : Fin s, b.repr (f (b i)) j • cocycleComponent b ω i := by
  ext x y
  · rw [cocycleComponent_val₁, CompatibleTwoCocycle.actGL_val₁, sum_scalarCocycle_val₁]
    conv_lhs => rw [← sum_cocycleComponent_val₁ b ω x y, map_sum, map_sum]
    rw [finsupp_fin_sum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [cocycleComponent_val₂, CompatibleTwoCocycle.actGL_val₂, sum_scalarCocycle_val₂]
    conv_lhs => rw [← sum_cocycleComponent_val₂ b ω x y, map_sum, map_sum]
    rw [finsupp_fin_sum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem span_le_of_actGL_eq (b : Module.Basis (Fin s) K V)
    (g : V ≃ₗ[K] V) {α β : CompatibleTwoCocycle K L V}
    (h : secondCohomologyMk K L V α = secondCohomologyMk K L V (β.actGL g)) :
    Submodule.span K (Set.range fun j : Fin s ↦
      secondCohomologyMk K L K (cocycleComponent b α j)) ≤
    Submodule.span K (Set.range fun i : Fin s ↦
      secondCohomologyMk K L K (cocycleComponent b β i)) := by
  obtain ⟨ψ, hψ⟩ := (secondCohomologyMk_eq_iff (R := K) (L := L) (V := V)).mp h
  have hcomp := (exists_d₁₂Compatible_iff_forall_cocycleComponent b _).mp ⟨ψ, hψ⟩
  rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; dsimp only
  obtain ⟨ψj, hψj⟩ := hcomp j
  have hmk : secondCohomologyMk K L K (cocycleComponent b α j) =
      secondCohomologyMk K L K (cocycleComponent b (β.actGL g) j) := by
    rw [secondCohomologyMk_eq_iff (R := K) (L := L) (V := K)]
    exact ⟨ψj, by simpa [cocycleComponent_sub] using hψj⟩
  rw [cocycleComponent_actGL_equiv, map_sum] at hmk
  simp_rw [map_smul] at hmk; rw [hmk]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Theorem 3.27 (span form): for admissible `2`-cocycles `ω, θ ∈ Z²(L, V)` such that `L_ω` has
no central components, `L_ω ≅ L_θ` if and only if the spans of `[ω₁], …, [ω_s]` and
`[θ₁] · φ, …, [θ_s] · φ` in `H²(L, K)` coincide for some `φ ∈ Aut(L)`. -/
theorem centralExtension_iso_iff_span_eq
    (b : Module.Basis (Fin s) K V)
    {ω θ : CompatibleTwoCocycle K L V}
    (hω : ω.IsAdmissible) (hθ : θ.IsAdmissible)
    (hnc : ¬ HasCentralComponent K (CompatibleCentralExtension K L V ω)) :
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K L V ω) (CompatibleCentralExtension K L V θ)) ↔
      ∃ φ : CompatibleLieEquiv K L L,
        Submodule.span K (Set.range fun i : Fin s ↦
          secondCohomologyMk K L K (cocycleComponent b ω i)) =
        Submodule.span K (Set.range fun i : Fin s ↦
          CompatibleSecondCohomology.actAut φ
            (secondCohomologyMk K L K (cocycleComponent b θ i))) := by
  rw [centralExtension_iso_iff hω hθ]
  refine exists_congr fun φ ↦ ?_
  let u : Fin s → CompatibleSecondCohomology K L K :=
    fun i ↦ secondCohomologyMk K L K (cocycleComponent b ω i)
  let w : Fin s → CompatibleSecondCohomology K L K :=
    fun i ↦ CompatibleSecondCohomology.actAut φ
      (secondCohomologyMk K L K (cocycleComponent b θ i))
  change (∃ f : V ≃ₗ[K] V,
    CompatibleSecondCohomology.actAut φ (secondCohomologyMk K L V θ) =
      CompatibleSecondCohomology.actGL f (secondCohomologyMk K L V ω)) ↔
    Submodule.span K (Set.range u) = Submodule.span K (Set.range w)
  constructor
  · rintro ⟨f, hf⟩
    rw [CompatibleSecondCohomology.actAut_mk, CompatibleSecondCohomology.actGL_mk] at hf
    have hf_symm : secondCohomologyMk K L V ω =
        secondCohomologyMk K L V ((θ.actAut φ).actGL f.symm) := by
      have h1 := congr_arg (CompatibleSecondCohomology.actGL f.symm) hf
      rw [CompatibleSecondCohomology.actGL_mk, CompatibleSecondCohomology.actGL_mk] at h1
      have hcancel : (ω.actGL f).actGL f.symm = ω := by ext x y <;> simp
      rw [hcancel] at h1; exact h1.symm
    have hrange : (Set.range fun i : Fin s ↦
        secondCohomologyMk K L K (cocycleComponent b (θ.actAut φ) i)) = Set.range w := by
      ext _; simp [w, cocycleComponent_actAut, CompatibleSecondCohomology.actAut_mk]
    exact le_antisymm (hrange ▸ span_le_of_actGL_eq b f.symm hf_symm)
      (hrange ▸ span_le_of_actGL_eq b f hf)
  · intro hspan
    have hliu : LinearIndependent K u := (not_hasCentralComponent_iff_linearIndependent b hω).mp hnc
    have hex_coeff : ∀ j : Fin s, ∃ a : Fin s → K, w j = ∑ i : Fin s, a i • u i := fun j ↦ by
      have hwj : w j ∈ Submodule.span K (Set.range u) := hspan ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hwj
      rw [Finsupp.sum_fintype c (fun i a ↦ a • u i) (fun _ ↦ zero_smul K _)] at hc
      exact ⟨fun i ↦ c i, hc.symm⟩
    choose a ha using hex_coeff
    have hliw : LinearIndependent K w :=
      linearIndependent_iff_card_eq_finrank_span.mpr
        (by rw [Set.finrank, ← hspan, finrank_span_eq_card hliu])
    let f₀ : V →ₗ[K] V := b.constr K (fun i ↦ ∑ j : Fin s, a j i • b j)
    have hdual_inj : Function.Injective (LinearMap.dualMap f₀) := by
      rw [injective_iff_map_eq_zero]
      intro α hα
      have hrel : ∀ i : Fin s, ∑ j : Fin s, α (b j) * a j i = 0 := fun i ↦ by
        have hi := DFunLike.congr_fun hα (b i)
        simp only [LinearMap.dualMap_apply, LinearMap.zero_apply, f₀, Module.Basis.constr_basis,
          map_sum, map_smul, smul_eq_mul] at hi
        rw [← hi]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hw0 : ∑ j : Fin s, α (b j) • w j = 0 := by
        simp_rw [ha, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul, hrel, zero_smul, Finset.sum_const_zero]
      exact b.ext (Fintype.linearIndependent_iff.mp hliw (fun j ↦ α (b j)) hw0)
    have hf₀_surj : Function.Surjective f₀ := LinearMap.dualMap_injective_iff.mp hdual_inj
    have : FiniteDimensional K V := b.finiteDimensional_of_finite
    let f : V ≃ₗ[K] V :=
      LinearEquiv.ofBijective f₀ ⟨LinearMap.injective_iff_surjective.mpr hf₀_surj, hf₀_surj⟩
    have hf_basis : ∀ i j : Fin s, b.repr (f (b i)) j = a j i := fun i j ↦ by
      change b.repr (f₀ (b i)) j = a j i; simp [f₀, Finsupp.single_apply]
    refine ⟨f, ?_⟩
    rw [CompatibleSecondCohomology.actAut_mk, CompatibleSecondCohomology.actGL_mk,
      secondCohomologyMk_eq_iff (R := K) (L := L) (V := V)]
    exact (exists_d₁₂Compatible_iff_forall_cocycleComponent b (θ.actAut φ - ω.actGL f)).mpr
      fun j ↦ by
        rw [cocycleComponent_sub, cocycleComponent_actAut, cocycleComponent_actGL_equiv]
        simp_rw [hf_basis]
        exact (secondCohomologyMk_eq_iff (R := K) (L := L) (V := K)).mp
          (by rw [← CompatibleSecondCohomology.actAut_mk, map_sum]; simp_rw [map_smul]; exact ha j)

/-- Linear equivalence on `H²(L, K)` induced by an automorphism `φ : CompatibleLieEquiv K L L`. -/
def secondCohomologyActAutEquiv (φ : CompatibleLieEquiv K L L) :
    CompatibleSecondCohomology K L K ≃ₗ[K] CompatibleSecondCohomology K L K :=
  LinearEquiv.ofLinearMap
    (CompatibleSecondCohomology.actAut φ) (CompatibleSecondCohomology.actAut φ.symm)
    (LinearMap.ext fun x ↦ by
      obtain ⟨ω, rfl⟩ := secondCohomologyMk_surjective K L K x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, CompatibleSecondCohomology.actAut_mk]
      congr 1; ext a b <;> simp)
    (LinearMap.ext fun x ↦ by
      obtain ⟨ω, rfl⟩ := secondCohomologyMk_surjective K L K x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, CompatibleSecondCohomology.actAut_mk]
      congr 1; ext a b <;> simp)

/-- Right action of `φ ∈ Aut(L)` on `Gr_K(s, H²(L, K))` induced by
`CompatibleSecondCohomology.actAut`. -/
def grassmannianActAut (φ : CompatibleLieEquiv K L L)
    (W : Grassmannian K s (CompatibleSecondCohomology K L K)) :
    Grassmannian K s (CompatibleSecondCohomology K L K) :=
  Grassmannian.mapEquiv (secondCohomologyActAutEquiv φ) W

@[simp]
theorem grassmannianActAut_submodule (φ : CompatibleLieEquiv K L L)
    (W : Grassmannian K s (CompatibleSecondCohomology K L K)) :
    (grassmannianActAut φ W).submodule =
      W.submodule.map (CompatibleSecondCohomology.actAut φ) :=
  Grassmannian.mapEquiv_submodule (secondCohomologyActAutEquiv φ) W

@[simp]
theorem grassmannianActAut_refl
    (W : Grassmannian K s (CompatibleSecondCohomology K L K)) :
    grassmannianActAut (CompatibleLieEquiv.refl : CompatibleLieEquiv K L L) W = W := by
  apply Grassmannian.ext; rw [grassmannianActAut_submodule]; ext c
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ω, rfl⟩ := secondCohomologyMk_surjective K L K x
    rw [CompatibleSecondCohomology.actAut_mk]
    have hact : ω.actAut CompatibleLieEquiv.refl = ω := by
      ext a b <;> simp [CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.actAut_val₂]
    rwa [hact]
  · intro hc
    obtain ⟨ω, rfl⟩ := secondCohomologyMk_surjective K L K c
    refine ⟨secondCohomologyMk K L K ω, hc, ?_⟩
    rw [CompatibleSecondCohomology.actAut_mk]
    have hact : ω.actAut CompatibleLieEquiv.refl = ω := by
      ext a b <;> simp [CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.actAut_val₂]
    rw [hact]

@[simp]
theorem grassmannianActAut_trans (φ ψ : CompatibleLieEquiv K L L)
    (W : Grassmannian K s (CompatibleSecondCohomology K L K)) :
    grassmannianActAut (φ.trans ψ) W = grassmannianActAut φ (grassmannianActAut ψ W) := by
  apply Grassmannian.ext
  rw [grassmannianActAut_submodule, grassmannianActAut_submodule, grassmannianActAut_submodule,
    ← Submodule.map_comp]
  ext c; simp only [Submodule.mem_map, LinearMap.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ω, rfl⟩ := secondCohomologyMk_surjective K L K x
    refine ⟨secondCohomologyMk K L K ω, hx, ?_⟩
    simp only [CompatibleSecondCohomology.actAut_mk]
    congr 1; ext a b <;> simp [CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.actAut_val₂]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ω, rfl⟩ := secondCohomologyMk_surjective K L K x
    refine ⟨secondCohomologyMk K L K ω, hx, ?_⟩
    simp only [CompatibleSecondCohomology.actAut_mk]
    congr 1; ext a b <;> simp [CompatibleTwoCocycle.actAut_val₁, CompatibleTwoCocycle.actAut_val₂]

/-- The `s`-dimensional Grassmannian point in `Gr_K(s, H²(L, K))` spanned by a linearly
independent `s`-tuple in `H²(L, K)`. -/
def grassmannianOfLinearIndependent {E : Type*} [AddCommGroup E] [Module K E]
    {u : Fin s → E} (hli : LinearIndependent K u) :
    Grassmannian K s E :=
  let U := Submodule.span K (Set.range u)
  have : FiniteDimensional K U := (Module.Basis.span hli).finiteDimensional_of_finite
  have hrank : Module.finrank K U = s := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  (Grassmannian.ofFinrankEq hrank).map U.subtype U.injective_subtype

@[simp]
theorem grassmannianOfLinearIndependent_submodule {E : Type*} [AddCommGroup E] [Module K E]
    {u : Fin s → E} (hli : LinearIndependent K u) :
    (grassmannianOfLinearIndependent hli).submodule = Submodule.span K (Set.range u) := by
  have : FiniteDimensional K (Submodule.span K (Set.range u)) :=
    (Module.Basis.span hli).finiteDimensional_of_finite
  dsimp only [grassmannianOfLinearIndependent]
  rw [Grassmannian.map_submodule, Grassmannian.ofFinrankEq_submodule, Submodule.map_subtype_top]

/-- Theorem 3.27 (Grassmannian form): for admissible `2`-cocycles `ω, θ ∈ Z²(L, V)` whose
central extensions have no central components, `L_ω ≅ L_θ` if and only if their associated
`s`-dimensional subspaces `W_ω, W_θ ∈ Gr_K(s, H²(L, K))` lie in the same `Aut(L)`-orbit. -/
theorem centralExtension_iso_iff_grassmannian
    (b : Module.Basis (Fin s) K V)
    {ω θ : CompatibleTwoCocycle K L V}
    (hω : ω.IsAdmissible) (hθ : θ.IsAdmissible)
    (hncω : ¬ HasCentralComponent K (CompatibleCentralExtension K L V ω))
    (hncθ : ¬ HasCentralComponent K (CompatibleCentralExtension K L V θ)) :
    Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K L V ω) (CompatibleCentralExtension K L V θ)) ↔
      ∃ φ : CompatibleLieEquiv K L L,
        grassmannianOfLinearIndependent
          ((not_hasCentralComponent_iff_linearIndependent b hω).mp hncω) =
        grassmannianActAut φ
          (grassmannianOfLinearIndependent
            ((not_hasCentralComponent_iff_linearIndependent b hθ).mp hncθ)) := by
  rw [centralExtension_iso_iff_span_eq b hω hθ hncω]
  refine exists_congr fun φ ↦ ?_
  rw [← Grassmannian.submodule_inj, grassmannianActAut_submodule,
    grassmannianOfLinearIndependent_submodule, grassmannianOfLinearIndependent_submodule,
    Submodule.map_span, ← Set.range_comp]
  rfl

/-- Lemma 3.28: if two `s`-tuples of scalar `2`-cocycles have the same cohomology span in
`H²(L, K)`, then their joint annihilators intersect `Z(L)` in the same subspace. -/
theorem iInf_annihilator_inf_center_eq_of_span_eq
    (ω θ : Fin s → CompatibleTwoCocycle K L K)
    (hspan : Submodule.span K (Set.range fun i : Fin s ↦ secondCohomologyMk K L K (ω i)) =
      Submodule.span K (Set.range fun i : Fin s ↦ secondCohomologyMk K L K (θ i))) :
    (⨅ i : Fin s, (ω i).annihilator) ⊓ (CompatibleLieAlgebra.center K L).toSubmodule =
      (⨅ i : Fin s, (θ i).annihilator) ⊓ (CompatibleLieAlgebra.center K L).toSubmodule := by
  suffices hle : ∀ (α β : Fin s → CompatibleTwoCocycle K L K),
      Submodule.span K (Set.range fun i : Fin s ↦ secondCohomologyMk K L K (β i)) ≤
        Submodule.span K (Set.range fun i : Fin s ↦ secondCohomologyMk K L K (α i)) →
      (⨅ i : Fin s, (α i).annihilator) ⊓ (CompatibleLieAlgebra.center K L).toSubmodule ≤
        (⨅ i : Fin s, (β i).annihilator) ⊓ (CompatibleLieAlgebra.center K L).toSubmodule by
    exact le_antisymm (hle ω θ (le_of_eq hspan.symm)) (hle θ ω (le_of_eq hspan))
  intro α β hsub x hx
  rcases hx with ⟨hxα, hxZ⟩
  have hxα' := (Submodule.mem_iInf _).mp hxα
  have hxZ' := (CompatibleLieAlgebra.mem_center_iff K L x).mp hxZ
  refine ⟨(Submodule.mem_iInf _).mpr fun k ↦ ?_, hxZ⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hsub (Submodule.subset_span ⟨k, rfl⟩))
  rw [Finsupp.sum_fintype c (fun i a ↦ a • secondCohomologyMk K L K (α i))
    (fun _ ↦ zero_smul K _)] at hc
  simp_rw [← map_smul] at hc; rw [← map_sum] at hc
  obtain ⟨φ, hφ⟩ := (secondCohomologyMk_eq_iff (R := K) (L := L) (V := K)).mp hc.symm
  rw [CompatibleTwoCocycle.mem_annihilator_iff]
  constructor
  · intro y
    have h1 := congr_arg (fun η ↦ η.val₁ x y) hφ
    rw [d₁₂Compatible_val₁, CompatibleTwoCocycle.val₁_sub, sum_scalarCocycle_val₁] at h1
    have hα0 : ∀ i : Fin s, (α i).val₁ x y = 0 := fun i ↦
      ((CompatibleTwoCocycle.mem_annihilator_iff (α i)).mp (hxα' i)).1 y
    simp only [hα0, mul_zero, Finset.sum_const_zero, sub_zero, hxZ'.1 y, map_zero] at h1
    exact h1.symm
  · intro y
    have h2 := congr_arg (fun η ↦ η.val₂ x y) hφ
    rw [d₁₂Compatible_val₂, CompatibleTwoCocycle.val₂_sub, sum_scalarCocycle_val₂] at h2
    have hα0 : ∀ i : Fin s, (α i).val₂ x y = 0 := fun i ↦
      ((CompatibleTwoCocycle.mem_annihilator_iff (α i)).mp (hxα' i)).2 y
    simp only [hα0, mul_zero, Finset.sum_const_zero, sub_zero, hxZ'.2 y, map_zero] at h2
    exact h2.symm

end GrassmannianOrbit

section OrbitBijection

universe u v w

/-- The admissible Grassmannian locus `T_s(L) ⊆ Gr_K(s, H²(L, K))` of `s`-dimensional subspaces
spanned by cohomology classes of `s`-tuples of scalar cocycles whose joint annihilator meets
`Z(L)` trivially. -/
def admissibleGrassmannian (K : Type u) (L : Type v)
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (s : ℕ) :
    Set (Grassmannian K s (CompatibleSecondCohomology K L K)) :=
  {W | ∃ ω : Fin s → CompatibleTwoCocycle K L K,
    W.submodule = Submodule.span K (Set.range fun i : Fin s ↦ secondCohomologyMk K L K (ω i)) ∧
    (⨅ i : Fin s, (ω i).annihilator) ⊓ (CompatibleLieAlgebra.center K L).toSubmodule = ⊥}

@[simp]
theorem mem_admissibleGrassmannian_iff {K : Type u} {L : Type v}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    {s : ℕ} {W : Grassmannian K s (CompatibleSecondCohomology K L K)} :
    W ∈ admissibleGrassmannian K L s ↔
      ∃ ω : Fin s → CompatibleTwoCocycle K L K,
        W.submodule = Submodule.span K (Set.range fun i : Fin s ↦ secondCohomologyMk K L K (ω i)) ∧
        (⨅ i : Fin s, (ω i).annihilator) ⊓ (CompatibleLieAlgebra.center K L).toSubmodule = ⊥ :=
  Iff.rfl

/-- Lemma 3.28 (invariance): `T_s(L)` is invariant under the right action of `Aut(L)`. -/
theorem grassmannianActAut_mem_admissibleGrassmannian
    {K : Type u} {L : Type v}
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    {s : ℕ} (φ : CompatibleLieEquiv K L L)
    {W : Grassmannian K s (CompatibleSecondCohomology K L K)}
    (hW : W ∈ admissibleGrassmannian K L s) :
    grassmannianActAut φ W ∈ admissibleGrassmannian K L s := by
  rcases hW with ⟨ω, hWspan, hWann⟩
  refine ⟨fun i ↦ (ω i).actAut φ, ?_, ?_⟩
  · rw [grassmannianActAut_submodule, hWspan, Submodule.map_span, ← Set.range_comp]
    congr 1; ext _; simp [Function.comp_def, CompatibleSecondCohomology.actAut_mk]
  · rw [eq_bot_iff]
    rintro x ⟨hxann, hxZ⟩
    have hxann' := (Submodule.mem_iInf _).mp hxann
    have hφxZ : φ x ∈ (CompatibleLieAlgebra.center K L).toSubmodule :=
      φ.map_center ▸ Submodule.mem_map_of_mem hxZ
    have hφxann : φ x ∈ ⨅ i : Fin s, (ω i).annihilator := by
      rw [Submodule.mem_iInf]; intro i; rw [CompatibleTwoCocycle.mem_annihilator_iff]
      refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
      · rw [← φ.apply_symm_apply z]
        simpa [CompatibleTwoCocycle.actAut_val₁] using
          ((CompatibleTwoCocycle.mem_annihilator_iff ((ω i).actAut φ)).mp (hxann' i)).1 (φ.symm z)
      · rw [← φ.apply_symm_apply z]
        simpa [CompatibleTwoCocycle.actAut_val₂] using
          ((CompatibleTwoCocycle.mem_annihilator_iff ((ω i).actAut φ)).mp (hxann' i)).2 (φ.symm z)
    have hφx0 : φ x ∈
        (⨅ i : Fin s, (ω i).annihilator) ⊓ (CompatibleLieAlgebra.center K L).toSubmodule :=
      ⟨hφxann, hφxZ⟩
    rw [hWann, Submodule.mem_bot] at hφx0; rw [Submodule.mem_bot]
    exact φ.toLinearEquiv.injective (hφx0.trans (map_zero φ).symm)

/-- The subtype `E(L, V)` of admissible `2`-cocycles `ω ∈ Z²(L, V)` whose central extension
`L_ω` has no central components. -/
abbrev FullComponentlessCocycle (K : Type u) (L : Type v) (V : Type w)
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V] : Type _ :=
  {ω : CompatibleTwoCocycle K L V //
    ω.IsAdmissible ∧ ¬ HasCentralComponent K (CompatibleCentralExtension K L V ω)}

/-- Isomorphism equivalence relation on `FullComponentlessCocycle K L V`. -/
def fullComponentlessSetoid (K : Type u) (L : Type v) (V : Type w)
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    [AddCommGroup V] [Module K V] :
    Setoid (FullComponentlessCocycle K L V) where
  r ω₁ ω₂ := Nonempty (CompatibleLieEquiv K
    (CompatibleCentralExtension K L V ω₁.1) (CompatibleCentralExtension K L V ω₂.1))
  iseqv :=
    { refl := fun _ ↦ ⟨CompatibleLieEquiv.refl⟩
      symm := fun ⟨Φ⟩ ↦ ⟨Φ.symm⟩
      trans := fun ⟨Φ⟩ ⟨Ψ⟩ ↦ ⟨Φ.trans Ψ⟩ }

/-- `Aut(L)`-orbit equivalence relation on `admissibleGrassmannian K L s`. -/
def admissibleGrassmannianOrbitSetoid (K : Type u) (L : Type v)
    [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
    (s : ℕ) :
    Setoid (↥(admissibleGrassmannian K L s)) where
  r W₁ W₂ := ∃ φ : CompatibleLieEquiv K L L, W₁.1 = grassmannianActAut φ W₂.1
  iseqv :=
    { refl := fun _ ↦ ⟨CompatibleLieEquiv.refl, (grassmannianActAut_refl _).symm⟩
      symm := by
        rintro W₁ W₂ ⟨φ, hφ⟩
        refine ⟨φ.symm, ?_⟩
        rw [hφ, ← grassmannianActAut_trans]
        have hcomp : φ.symm.trans φ = CompatibleLieEquiv.refl :=
          DFunLike.ext _ _ fun x ↦ by simp
        rw [hcomp, grassmannianActAut_refl]
      trans := by
        rintro W₁ W₂ W₃ ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        refine ⟨φ.trans ψ, ?_⟩
        rw [grassmannianActAut_trans, ← hψ, ← hφ] }

section OrbitBijectionMap

variable {K : Type u} {L : Type v} {V : Type w}
  [Field K] [AddCommGroup L] [Module K L] [CompatibleLieRing L] [CompatibleLieAlgebra K L]
  [AddCommGroup V] [Module K V] {s : ℕ}

private theorem annihilator_eq_iInf_cocycleComponent
    (b : Module.Basis (Fin s) K V) (ω : CompatibleTwoCocycle K L V) :
    ω.annihilator = ⨅ i : Fin s, (cocycleComponent b ω i).annihilator := by
  ext x
  rw [Submodule.mem_iInf, CompatibleTwoCocycle.mem_annihilator_iff]
  simp only [CompatibleTwoCocycle.mem_annihilator_iff, cocycleComponent_val₁,
    cocycleComponent_val₂, forall_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i y ↦ by simp [h1 y], fun i y ↦ by simp [h2 y]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun y ↦ b.repr.injective (by ext i; simp [h1 i y]),
      fun y ↦ b.repr.injective (by ext i; simp [h2 i y])⟩

private noncomputable def cocycleToAdmissibleGrassmannian
    (b : Module.Basis (Fin s) K V) (ω : FullComponentlessCocycle K L V) :
    ↥(admissibleGrassmannian K L s) :=
  have hli : LinearIndependent K
      (fun i : Fin s ↦ secondCohomologyMk K L K (cocycleComponent b ω.1 i)) :=
    (not_hasCentralComponent_iff_linearIndependent b ω.2.1).mp ω.2.2
  ⟨grassmannianOfLinearIndependent hli,
    ⟨cocycleComponent b ω.1, grassmannianOfLinearIndependent_submodule hli, by
      rw [← annihilator_eq_iInf_cocycleComponent b ω.1, inf_comm]
      exact (isAdmissible_iff_center_inf_annihilator_eq_bot ω.1).mp ω.2.1⟩⟩

private theorem cocycleToAdmissibleGrassmannian_submodule
    (b : Module.Basis (Fin s) K V) (ω : FullComponentlessCocycle K L V) :
    (cocycleToAdmissibleGrassmannian b ω).1.submodule =
      Submodule.span K (Set.range fun i : Fin s ↦
        secondCohomologyMk K L K (cocycleComponent b ω.1 i)) := by
  dsimp only [cocycleToAdmissibleGrassmannian]
  exact grassmannianOfLinearIndependent_submodule _

/-- Theorem 3.29: for a finite-dimensional vector space `V` with basis
`b : Module.Basis (Fin s) K V`, there is a canonical bijection between isomorphism classes of
full componentless central extensions `E(L, V) / ≅` and `Aut(L)`-orbits `T_s(L) / Aut(L)`. -/
noncomputable def orbitBijection (b : Module.Basis (Fin s) K V) :
    Quotient (fullComponentlessSetoid K L V) ≃
      Quotient (admissibleGrassmannianOrbitSetoid K L s) := by
  refine Equiv.ofBijective
    (Quotient.lift (fun ω ↦ Quotient.mk (admissibleGrassmannianOrbitSetoid K L s)
      (cocycleToAdmissibleGrassmannian b ω)) ?_)
    ⟨?_, ?_⟩
  · intro ω₁ ω₂ hrel
    apply Quotient.sound
    obtain ⟨φ, hspan⟩ := (centralExtension_iso_iff_span_eq b ω₁.2.1 ω₂.2.1 ω₁.2.2).mp hrel
    refine ⟨φ, Grassmannian.ext ?_⟩
    rw [grassmannianActAut_submodule, cocycleToAdmissibleGrassmannian_submodule,
      cocycleToAdmissibleGrassmannian_submodule, Submodule.map_span, ← Set.range_comp, hspan]
    rfl
  · intro q₁ q₂ heq
    obtain ⟨ω₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨ω₂, rfl⟩ := Quotient.exists_rep q₂
    apply Quotient.sound
    obtain ⟨φ, hW⟩ := Quotient.exact heq
    change Nonempty (CompatibleLieEquiv K
      (CompatibleCentralExtension K L V ω₁.1) (CompatibleCentralExtension K L V ω₂.1))
    rw [centralExtension_iso_iff_span_eq b ω₁.2.1 ω₂.2.1 ω₁.2.2]
    refine ⟨φ, ?_⟩
    have hsub := congr_arg Grassmannian.submodule hW
    rw [grassmannianActAut_submodule, cocycleToAdmissibleGrassmannian_submodule,
      cocycleToAdmissibleGrassmannian_submodule, Submodule.map_span, ← Set.range_comp] at hsub
    exact hsub
  · intro q
    obtain ⟨W, rfl⟩ := Quotient.exists_rep q
    rcases W.2 with ⟨ω₀, hWspan, hWann⟩
    let ω : CompatibleTwoCocycle K L V := ∑ i : Fin s, scalarCocycle b i (ω₀ i)
    have hcomp : ∀ i : Fin s, cocycleComponent b ω i = ω₀ i := fun i ↦
      (cocycleComponent_unique b ω ω₀
        (fun x y ↦ by rw [sum_cocycle_val₁]; simp [scalarCocycle_val₁])
        (fun x y ↦ by rw [sum_cocycle_val₂]; simp [scalarCocycle_val₂]) i).symm
    have hadm : ω.IsAdmissible := by
      rw [isAdmissible_iff_center_inf_annihilator_eq_bot, inf_comm,
        annihilator_eq_iInf_cocycleComponent b ω]
      simp_rw [hcomp]; exact hWann
    have hspan_eq :
        Submodule.span K (Set.range fun i : Fin s ↦
          secondCohomologyMk K L K (cocycleComponent b ω i)) = W.1.submodule := by
      simp_rw [hcomp]; exact hWspan.symm
    have hli : LinearIndependent K
        (fun i : Fin s ↦ secondCohomologyMk K L K (cocycleComponent b ω i)) :=
      linearIndependent_iff_card_eq_finrank_span.mpr (by
        rw [Set.finrank, hspan_eq, Grassmannian.finrank_submodule, Fintype.card_fin])
    have hnc : ¬ HasCentralComponent K (CompatibleCentralExtension K L V ω) := by
      rw [hasCentralComponent_centralExtension_iff b hadm]; exact not_not.mpr hli
    refine ⟨Quotient.mk (fullComponentlessSetoid K L V) ⟨ω, ⟨hadm, hnc⟩⟩, ?_⟩
    apply Quotient.sound
    refine ⟨CompatibleLieEquiv.refl, Grassmannian.ext ?_⟩
    rw [grassmannianActAut_refl, cocycleToAdmissibleGrassmannian_submodule]
    exact hspan_eq

end OrbitBijectionMap

end OrbitBijection

end Papers.arxiv_2406_04036
