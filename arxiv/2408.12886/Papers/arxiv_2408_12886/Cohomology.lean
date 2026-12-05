module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_12886.TransitionStructure

/-!
# The $0$-th Uniform Cohomology of the Configuration Space

Formalizes Section 4 (and Corollary `cor: intro` of Section 1) of Bannai and Sasada, *On Uniform
Functions on Configuration Spaces of Large Scale Interacting Systems*:
- Graph cohomology $H^0(X), H^1(X), H^m(X)$ (`def: coh graph`) and characterization of $H^0(X)$ as
  functions constant on connected components.
- Extension of the local differential $\partial : C^0_{\mathrm{loc}}(S^X) \to C^1(S^X)$ to the
  uniform differential $\partial : C^0_{\mathrm{unif}}(S^X) \to C^1(S^X)$ (Section 4 Proposition).
- The $0$-th uniform cohomology $H^0_{\mathrm{unif}}(S^X) = \ker \partial$ and its identification
  with transition-invariant uniform functions (`lem: connected`).
- The canonical isomorphism $\mathrm{Consv}^\phi(S) \cong H^0_{\mathrm{unif}}(S^X)$ (`cor: main` /
  `cor: intro`) for exchangeable interactions on infinite graphs, together with concrete joint
  instantiations on $(\mathbb{Z}, E_1)$ for multi-species exclusion and annihilation/creation
  processes (`example: 1`, `example: 2`).

## Main declarations

- `Papers.arxiv_2408_12886.graphOneCochains`,
  `Papers.arxiv_2408_12886.graphDifferential`,
  `Papers.arxiv_2408_12886.graphZerothCohomology`,
  `Papers.arxiv_2408_12886.graphFirstCohomology`,
  `Papers.arxiv_2408_12886.graphHigherCohomology`: cohomology of a symmetric digraph (`def: coh
  graph`).
- `Papers.arxiv_2408_12886.localDifferential`,
  `Papers.arxiv_2408_12886.uniformDifferential`,
  `Papers.arxiv_2408_12886.uniformDifferential_localModConstToUniform`: extension of the
  differential to uniform functions (Section 4 Proposition).
- `Papers.arxiv_2408_12886.uniformZerothCohomology`,
  `Papers.arxiv_2408_12886.mem_uniformZerothCohomology_iff_isTransitionInvariant`: $0$-th
  uniform cohomology $H^0_{\mathrm{unif}}(S^X)$ and Lemma `lem: connected`.
- `Papers.arxiv_2408_12886.conservedQuantitiesIsoUniformCohomology`: canonical isomorphism
  $\mathrm{Consv}^\phi(S) \cong H^0_{\mathrm{unif}}(S^X)$ (`cor: main`, `cor: intro`).
- `Papers.arxiv_2408_12886.intNearestNeighborDigraph`,
  `Papers.arxiv_2408_12886.finrank_uniformZerothCohomology_multiSpeciesExclusion`,
  `Papers.arxiv_2408_12886.finrank_uniformZerothCohomology_annihilationCreation`: joint
  non-vacuity instantiations on $(\mathbb{Z}, E_1)$.

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Sections 1 and 4):
- `\label{def: coh graph}`: `graphOneCochains`, `graphDifferential`, `graphZerothCohomology`,
  `graphFirstCohomology`, `graphHigherCohomology`,
  `mem_graphZerothCohomology_iff_constant_on_components`.
- Section 4 unlabelled Proposition: `localDifferential`,
  `uniformDifferential`, `uniformDifferential_localModConstToUniform`,
  `uniformDifferential_changeBaseModConst`.
- `\label{lem: connected}`: `uniformZerothCohomology`,
  `mem_uniformZerothCohomology_iff_isTransitionInvariant`.
- `\label{cor: main}`: `conservedQuantitiesToUniformCohomology`,
  `conservedQuantitiesIsoUniformCohomology`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set Relation

section GraphCohomology

variable {V : Type*}

/-- Definition `def: coh graph`: The $\mathbb{R}$-vector space of alternating $1$-cochains
$C^1(X) = \mathrm{Map}^{\mathrm{alt}}(E, \mathbb{R}) = \{\omega : E \to \mathbb{R} \mid
\forall (x, y) \in E,\ \omega(y, x) = -\omega(x, y)\}$ on a symmetric digraph $(X, E)$. -/
def graphOneCochains (D : Digraph V) (hD : Digraph.IsSymmetric D) :
    Submodule ℝ ((e : Σ' (x y : V), D.Adj x y) → ℝ) where
  carrier := {ω | ∀ x y (h : D.Adj x y), ω ⟨y, x, hD h⟩ = -ω ⟨x, y, h⟩}
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' := fun {ω₁ ω₂} h₁ h₂ x y h ↦ by
    simp only [Pi.add_apply, h₁ x y h, h₂ x y h]
    ring
  smul_mem' := fun c {ω} hω x y h ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hω x y h]
    ring

/-- Definition `def: coh graph` (equation `eq: diff A`): The graph differential
$\partial : C(X) \to C^1(X)$ defined by $(\partial f)(x, y) = f(y) - f(x)$ for $(x, y) \in E$. -/
def graphDifferential (D : Digraph V) (hD : Digraph.IsSymmetric D) :
    (V → ℝ) →ₗ[ℝ] graphOneCochains D hD where
  toFun f := ⟨fun e ↦ f e.2.1 - f e.1, fun x y h ↦ by dsimp; ring⟩
  map_add' f g := by
    ext e
    simp only [Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c f := by
    ext e
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definition `def: coh graph`: The $0$-th graph cohomology $H^0(X) = \ker \partial$. -/
def graphZerothCohomology (D : Digraph V) (hD : Digraph.IsSymmetric D) : Submodule ℝ (V → ℝ) :=
  LinearMap.ker (graphDifferential D hD)

/-- Definition `def: coh graph`: The $1$-st graph cohomology $H^1(X) = C^1(X) / \partial C(X)$. -/
def graphFirstCohomology (D : Digraph V) (hD : Digraph.IsSymmetric D) : Type _ :=
  graphOneCochains D hD ⧸ LinearMap.range (graphDifferential D hD)

/-- Definition `def: coh graph`: The $m$-th graph cohomology $H^m(X) = \{0\}$ for $m \neq 0, 1$. -/
def graphHigherCohomology (_D : Digraph V) (_hD : Digraph.IsSymmetric _D) (m : ℕ)
    (_hm0 : m ≠ 0) (_hm1 : m ≠ 1) : Type _ := PUnit

instance (D : Digraph V) (hD : Digraph.IsSymmetric D) (m : ℕ) (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    Subsingleton (graphHigherCohomology D hD m hm0 hm1) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Characterization of $H^0(X)$ (Section 4, citing `\cite{BKS20}*{Proposition A.8}`): a function
$f : X \to \mathbb{R}$ lies in $H^0(X) = \ker \partial$ iff $f$ is constant on connected
components of $(X, E)$. -/
theorem mem_graphZerothCohomology_iff_constant_on_components {D : Digraph V}
    (hD : Digraph.IsSymmetric D) (f : V → ℝ) :
    f ∈ graphZerothCohomology D hD ↔ ∀ x y : V, ReflTransGen D.Adj x y → f y = f x := by
  constructor
  · intro hf x y hxy
    rw [graphZerothCohomology, LinearMap.mem_ker] at hf
    induction hxy with
    | refl => rfl
    | @tail u v _ hadj ih =>
      have hstep : (graphDifferential D hD f).1 ⟨u, v, hadj⟩ = 0 := by
        rw [hf]
        rfl
      dsimp [graphDifferential] at hstep
      linarith
  · intro hconst
    rw [graphZerothCohomology, LinearMap.mem_ker]
    ext ⟨x, y, hadj⟩
    dsimp [graphDifferential]
    linarith [hconst x y (ReflTransGen.single hadj)]

end GraphCohomology

section UniformCohomology

variable {S X : Type*}

/-- Equation `eq: loc-diff`: The differential $\partial : C^0_{\mathrm{loc}}(S^X) \to C^1(S^X)$
induced on local functions modulo constants by $(\partial g)(\eta, \eta') = g(\eta') - g(\eta)$. -/
noncomputable def localDifferential (D : Digraph X) (hD_symm : Digraph.IsSymmetric D)
    {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ) :
    LocalFunctionsModConst S X →ₗ[ℝ]
      graphOneCochains (transitionDigraph D ϕ) (transitionDigraph_isSymmetric hD_symm hϕ) :=
  (Submodule.liftQ (constLocalSubmodule S X)
    { toFun := fun g ↦
        ⟨fun e ↦ g.1 e.2.1 - g.1 e.1, fun η η' h ↦ by dsimp; ring⟩
      map_add' := fun g₁ g₂ ↦ by
        ext e
        simp only [Submodule.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c g ↦ by
        ext e
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    (by
      rintro g hg
      rw [mem_constLocalSubmodule_iff] at hg
      rcases hg with ⟨c, hc⟩
      rw [LinearMap.mem_ker]
      ext e
      simp [hc]) :
    LocalFunctionsModConst S X →ₗ[ℝ]
      graphOneCochains (transitionDigraph D ϕ) (transitionDigraph_isSymmetric hD_symm hϕ))

@[simp]
theorem localDifferential_mk_apply (D : Digraph X) (hD_symm : Digraph.IsSymmetric D)
    {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ) (g : localFunctions S X)
    (e : Σ' (η η' : Config S X), (transitionDigraph D ϕ).Adj η η') :
    (localDifferential D hD_symm hϕ (Submodule.Quotient.mk g)).1 e = g.1 e.2.1 - g.1 e.1 := rfl

/-- Section 4 Proposition: Linear extension of the differential $\partial : C^0_{\mathrm{loc}}
(S^X) \to C^1(S^X)$ to the space of uniform functions
$\partial : C^0_{\mathrm{unif}}(S^X_{s_0}) \to C^1(S^X)$ using `uniformDiff` (`lem: difference`).
-/
noncomputable def uniformDifferential {D : Digraph X} (hD_symm : Digraph.IsSymmetric D)
    (hD : IsConnectedLocallyFinite D) {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ)
    (s₀ : S) :
    UniformFunctionsModConst S X D s₀ →ₗ[ℝ]
      graphOneCochains (transitionDigraph D ϕ) (transitionDigraph_isSymmetric hD_symm hϕ) where
  toFun F :=
    ⟨fun e ↦ uniformDiff hD s₀ e.1 e.2.1 (configDiffSet_finite_of_adj e.2.2) F, by
      intro η η' h
      have hsymm := transitionDigraph_isSymmetric hD_symm hϕ h
      have htrans := uniformDiff_trans hD s₀ F η η' η
        (configDiffSet_finite_of_adj h) (configDiffSet_finite_of_adj hsymm)
      have hself : uniformDiff hD s₀ η η
          ((configDiffSet_finite_of_adj h).union (configDiffSet_finite_of_adj hsymm) |>.subset
            (configDiffSet_trans_subset η η' η)) F = 0 := by
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ F
        obtain ⟨k, hk, hfk⟩ := (isUniform_iff_nat D f.1).mp f.2
        rw [uniformDiff_mk, uniformDiffFun_eq_withCutoff hD s₀ hk hfk, uniformDiffWithCutoff_def]
        simp
      linarith⟩
  map_add' F G := by
    ext e
    exact map_add (uniformDiff hD s₀ e.1 e.2.1 (configDiffSet_finite_of_adj e.2.2)) F G
  map_smul' c F := by
    ext e
    exact map_smul (uniformDiff hD s₀ e.1 e.2.1 (configDiffSet_finite_of_adj e.2.2)) c F

@[simp]
theorem uniformDifferential_apply {D : Digraph X} (hD_symm : Digraph.IsSymmetric D)
    (hD : IsConnectedLocallyFinite D) {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ)
    (s₀ : S) (F : UniformFunctionsModConst S X D s₀)
    (e : Σ' (η η' : Config S X), (transitionDigraph D ϕ).Adj η η') :
    (uniformDifferential hD_symm hD hϕ s₀ F).1 e =
      uniformDiff hD s₀ e.1 e.2.1 (configDiffSet_finite_of_adj e.2.2) F := rfl

/-- Section 4 Proposition: `uniformDifferential` extends `localDifferential` along the canonical
inclusion $C^0_{\mathrm{loc}}(S^X) \to C^0_{\mathrm{unif}}(S^X_{s_0})$. -/
theorem uniformDifferential_localModConstToUniform {D : Digraph X} (hD_symm : Digraph.IsSymmetric D)
    (hD : IsConnectedLocallyFinite D) {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ)
    (s₀ : S) (G : LocalFunctionsModConst S X) :
    uniformDifferential hD_symm hD hϕ s₀
      (localModConstToUniform D hD.isStronglyConnected s₀ G) =
      localDifferential D hD_symm hϕ G := by
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ G
  ext e
  exact uniformDiff_localModConstToUniform hD s₀ g e.1 e.2.1 (configDiffSet_finite_of_adj e.2.2)

/-- Base-state independence of `uniformDifferential`. -/
theorem uniformDifferential_changeBaseModConst {D : Digraph X} (hD_symm : Digraph.IsSymmetric D)
    (hD : IsConnectedLocallyFinite D) {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ)
    (s₀ s₁ : S) (F : UniformFunctionsModConst S X D s₀) :
    uniformDifferential hD_symm hD hϕ s₁ (changeBaseModConstEquiv hD s₀ s₁ F) =
      uniformDifferential hD_symm hD hϕ s₀ F := by
  ext e
  exact uniformDiff_changeBaseModConst hD s₀ s₁ F e.1 e.2.1 (configDiffSet_finite_of_adj e.2.2)

/-- Section 4 Definition (equation `eq: H0`): The $0$-th uniform cohomology of $(S^X, \Phi_E)$
defined by $H^0_{\mathrm{unif}}(S^X_{s_0}) := \ker(\partial : C^0_{\mathrm{unif}}(S^X_{s_0})
\to C^1(S^X))$. -/
noncomputable def uniformZerothCohomology {D : Digraph X} (hD_symm : Digraph.IsSymmetric D)
    (hD : IsConnectedLocallyFinite D) {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ)
    (s₀ : S) : Submodule ℝ (UniformFunctionsModConst S X D s₀) :=
  LinearMap.ker (uniformDifferential hD_symm hD hϕ s₀)

/-- Lemma `lem: connected`: For a uniform function $F \in C^0_{\mathrm{unif}}(S^X_{s_0})$,
$F \in H^0_{\mathrm{unif}}(S^X_{s_0})$ if and only if $F$ is invariant via transitions of
$(S^X, \Phi_E)$. -/
theorem mem_uniformZerothCohomology_iff_isTransitionInvariant {D : Digraph X}
    (hD_symm : Digraph.IsSymmetric D) (hD : IsConnectedLocallyFinite D)
    {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ) (s₀ : S)
    (F : UniformFunctionsModConst S X D s₀) :
    F ∈ uniformZerothCohomology hD_symm hD hϕ s₀ ↔ IsTransitionInvariant hD ϕ F := by
  rw [uniformZerothCohomology, LinearMap.mem_ker]
  constructor
  · intro hker η η' hadj
    have hval := congrArg (fun ω ↦ ω.1 ⟨η, η', hadj⟩) hker
    exact hval
  · intro hinv
    ext ⟨η, η', hadj⟩
    exact hinv η η' hadj

/-- Base-state independence isomorphism $H^0_{\mathrm{unif}}(S^X_{s_0}) \simeq_{\mathbb{R}}
H^0_{\mathrm{unif}}(S^X_{s_1})$. -/
noncomputable def changeBaseUniformZerothCohomologyEquiv {D : Digraph X}
    (hD_symm : Digraph.IsSymmetric D) (hD : IsConnectedLocallyFinite D)
    {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ) (s₀ s₁ : S) :
    uniformZerothCohomology hD_symm hD hϕ s₀ ≃ₗ[ℝ]
      uniformZerothCohomology hD_symm hD hϕ s₁ where
  toFun F := ⟨changeBaseModConstEquiv hD s₀ s₁ F.1, by
    rw [uniformZerothCohomology, LinearMap.mem_ker, uniformDifferential_changeBaseModConst]
    exact F.2⟩
  invFun G := ⟨changeBaseModConstEquiv hD s₁ s₀ G.1, by
    rw [uniformZerothCohomology, LinearMap.mem_ker, uniformDifferential_changeBaseModConst]
    exact G.2⟩
  left_inv F := Subtype.ext ((changeBaseModConstEquiv hD s₀ s₁).left_inv F.1)
  right_inv G := Subtype.ext ((changeBaseModConstEquiv hD s₀ s₁).right_inv G.1)
  map_add' F₁ F₂ := Subtype.ext (map_add (changeBaseModConstEquiv hD s₀ s₁) F₁.1 F₂.1)
  map_smul' c F := Subtype.ext (map_smul (changeBaseModConstEquiv hD s₀ s₁) c F.1)

/-- The canonical $\mathbb{R}$-linear map $\mathrm{Consv}^\phi(S) \to
H^0_{\mathrm{unif}}(S^X_{s_0})$ given by $\xi \mapsto \xi_X$ (`lem: CQ` and `lem: connected`).
-/
noncomputable def conservedQuantitiesToUniformCohomology {D : Digraph X}
    (hD_symm : Digraph.IsSymmetric D) (hD : IsConnectedLocallyFinite D)
    {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ) (s₀ : S) :
    ConservedQuantitiesModConst S ϕ →ₗ[ℝ]
      uniformZerothCohomology hD_symm hD hϕ s₀ where
  toFun Ξ := ⟨conservedModConstToUniform D hD ϕ s₀ Ξ,
    (mem_uniformZerothCohomology_iff_isTransitionInvariant hD_symm hD hϕ s₀ _).mpr
      (conservedModConstToUniform_isTransitionInvariant hD ϕ s₀ Ξ)⟩
  map_add' Ξ₁ Ξ₂ := Subtype.ext (map_add (conservedModConstToUniform D hD ϕ s₀) Ξ₁ Ξ₂)
  map_smul' c Ξ := Subtype.ext (map_smul (conservedModConstToUniform D hD ϕ s₀) c Ξ)

/-- Corollary `cor: main` (and `cor: intro`): Let $(S, \phi)$ be an exchangeable interaction, and
let $(X, E)$ be a connected and locally finite symmetric digraph such that $X$ is infinite.
Then the map $\xi \mapsto \xi_X$ induces a canonical $\mathbb{R}$-linear isomorphism
$\mathrm{Consv}^\phi(S) \cong H^0_{\mathrm{unif}}(S^X_{s_0})$. -/
noncomputable def conservedQuantitiesIsoUniformCohomology {D : Digraph X}
    (hD_symm : Digraph.IsSymmetric D) (hD : IsConnectedLocallyFinite D) [Infinite X]
    {ϕ : Digraph (S × S)} (hϕ : IsInteraction ϕ) (hex : IsExchangeable ϕ) (s₀ : S) :
    ConservedQuantitiesModConst S ϕ ≃ₗ[ℝ]
      uniformZerothCohomology hD_symm hD hϕ s₀ :=
  LinearEquiv.ofBijective
    (conservedQuantitiesToUniformCohomology hD_symm hD hϕ s₀)
    ⟨fun Ξ₁ Ξ₂ h ↦ conservedModConstToUniform_injective D hD ϕ s₀ (congrArg Subtype.val h),
     fun ⟨F, hF⟩ ↦ by
       obtain ⟨Ξ, hΞ⟩ := exists_conservedQuantity_of_isTransitionInvariant hD hex s₀
         ((mem_uniformZerothCohomology_iff_isTransitionInvariant hD_symm hD hϕ s₀ F).mp hF)
       exact ⟨Ξ, Subtype.ext hΞ⟩⟩

end UniformCohomology

section ConcreteLatticeInstantiations

/-- The one-dimensional nearest-neighbor integer lattice digraph $(\mathbb{Z}, E_1)$ with edges
$(x, y)$ iff $|x - y| = 1$, i.e. $y = x + 1$ or $y = x - 1$ (Section 1). -/
def intNearestNeighborDigraph : Digraph ℤ where
  Adj x y := y = x + 1 ∨ y = x - 1

theorem intNearestNeighborDigraph_isSymmetric : Digraph.IsSymmetric intNearestNeighborDigraph := by
  intro x y hxy
  rcases hxy with rfl | rfl
  · right
    ring
  · left
    ring

theorem intNearestNeighborDigraph_isConnectedLocallyFinite :
    IsConnectedLocallyFinite intNearestNeighborDigraph := by
  refine ⟨intNearestNeighborDigraph_isSymmetric, ?_, ?_⟩
  · intro a b
    have hd : ∀ d : ℤ, ∀ y : ℤ, y - a = d → ReflTransGen intNearestNeighborDigraph.Adj a y := by
      intro d
      induction d using Int.induction_on with
      | zero =>
        intro y hy
        have hya : y = a := sub_eq_zero.mp hy
        subst hya
        exact .refl
      | succ n ih =>
        intro y hy
        exact (ih (y - 1) (by omega)).tail (Or.inl (by ring))
      | pred n ih =>
        intro y hy
        exact (ih (y + 1) (by omega)).tail (Or.inr (by ring))
    exact hd (b - a) b rfl
  · intro x
    have hout : intNearestNeighborDigraph.outNeighborSet x ⊆ ({x + 1, x - 1} : Set ℤ) := by
      intro y hy
      rcases hy with rfl | rfl <;> simp
    have hin : intNearestNeighborDigraph.inNeighborSet x ⊆ ({x + 1, x - 1} : Set ℤ) := by
      intro y hy
      exact hout (intNearestNeighborDigraph_isSymmetric hy)
    exact ⟨(({x + 1, x - 1} : Set ℤ).toFinite).subset hout,
      (({x + 1, x - 1} : Set ℤ).toFinite).subset hin⟩

/-- Joint instantiation of `cor: main` (`cor: intro`) and `example: 1` on $(\mathbb{Z}, E_1)$:
for the $\kappa$-species exclusion process on $S_\kappa = \{0, 1, \ldots, \kappa\}$,
$\dim_{\mathbb{R}} H^0_{\mathrm{unif}}(S_\kappa^{\mathbb{Z}}) = \kappa$. -/
theorem finrank_uniformZerothCohomology_multiSpeciesExclusion (κ : ℕ)
    (s₀ : MultiSpeciesState κ) :
    Module.finrank ℝ
      (uniformZerothCohomology intNearestNeighborDigraph_isSymmetric
        intNearestNeighborDigraph_isConnectedLocallyFinite
        (multiSpeciesExclusionDigraph_isInteraction κ) s₀) = κ := by
  rw [← (conservedQuantitiesIsoUniformCohomology intNearestNeighborDigraph_isSymmetric
        intNearestNeighborDigraph_isConnectedLocallyFinite
        (multiSpeciesExclusionDigraph_isInteraction κ)
        (multiSpeciesExclusionDigraph_isExchangeable κ) s₀).finrank_eq]
  exact finrank_multiSpeciesConserved κ

/-- Joint instantiation of `cor: main` (`cor: intro`) and `example: 2` on $(\mathbb{Z}, E_1)$:
for the two-species exclusion process with annihilation and creation on $S = \{-1, 0, +1\}$,
$\dim_{\mathbb{R}} H^0_{\mathrm{unif}}(S^{\mathbb{Z}}) = 1$. -/
theorem finrank_uniformZerothCohomology_annihilationCreation (s₀ : Fin 3) :
    Module.finrank ℝ
      (uniformZerothCohomology intNearestNeighborDigraph_isSymmetric
        intNearestNeighborDigraph_isConnectedLocallyFinite
        annihilationCreationDigraph_isInteraction s₀) = 1 := by
  rw [← (conservedQuantitiesIsoUniformCohomology intNearestNeighborDigraph_isSymmetric
        intNearestNeighborDigraph_isConnectedLocallyFinite
        annihilationCreationDigraph_isInteraction
        annihilationCreationDigraph_isExchangeable s₀).finrank_eq,
    annihilationCreationConservedEquiv.finrank_eq, Module.finrank_self]

end ConcreteLatticeInstantiations

end Papers.arxiv_2408_12886
