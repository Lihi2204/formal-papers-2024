module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "On Uniform Functions on Configuration Spaces of Large Scale
Interacting Systems", arXiv:2408.12886, https://arxiv.org/abs/2408.12886,
DOI: 10.30757/ALEA.v23-25. Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2408_12886.UniformlyLocal

/-!
# Interactions, Conserved Quantities, and Examples

Formalizes interactions $(S, \phi)$ on a local state space $S$, exchangeability
(`def: exchangeable`), local conserved quantities $\mathrm{Consv}^\phi(S)$, concrete
examples (multi-species exclusion and two-species exclusion with annihilation and creation), and
the canonical $\mathbb{R}$-linear embedding $\mathrm{Consv}^\phi(S) \hookrightarrow
C^0_{\mathrm{unif}}(S^X)$, following Section 3 of Bannai and Sasada, *On Uniform Functions on
Configuration Spaces of Large Scale Interacting Systems*.

## Main declarations

- `Papers.arxiv_2408_12886.IsInteraction`, `Papers.arxiv_2408_12886.IsExchangeable`,
  `Papers.arxiv_2408_12886.isExchangeable_iff_toSCC_eq`: interactions as symmetric digraphs on
  $S \times S$ (`def: interaction`) and exchangeability (`def: exchangeable`).
- `Papers.arxiv_2408_12886.mapInteraction`,
  `Papers.arxiv_2408_12886.mapInteraction_isInteraction`: symmetric digraph interaction induced
  by a partial transition map $\phi_+ : S \times S \to S \times S$ (Remark 3.2).
- `Papers.arxiv_2408_12886.IsConservedQuantity`,
  `Papers.arxiv_2408_12886.conservedQuantities`,
  `Papers.arxiv_2408_12886.ConservedQuantitiesModConst`: conserved quantities
  $\mathrm{Consv}^\phi(S)$ modulo constants.
- `Papers.arxiv_2408_12886.multiSpeciesExclusionDigraph`,
  `Papers.arxiv_2408_12886.multiSpeciesExclusionDigraph_isExchangeable`,
  `Papers.arxiv_2408_12886.finrank_multiSpeciesConserved`: multi-species exclusion interaction
  $(S_\kappa, \phi^\kappa_{\mathrm{ms}})$ of dimension $\kappa$ (`example: 1`).
- `Papers.arxiv_2408_12886.annihilationCreationDigraph`,
  `Papers.arxiv_2408_12886.annihilationCreationDigraph_isExchangeable`,
  `Papers.arxiv_2408_12886.finrank_annihilationCreationConserved`: two-species exclusion with
  annihilation and creation of dimension $1$ (`example: 2`), plus non-exchangeability of the
  two-color variant without species swapping (`quastelTwoColorDigraph`).
- `Papers.arxiv_2408_12886.conservedUniformSum`,
  `Papers.arxiv_2408_12886.conservedModConstToUniform`,
  `Papers.arxiv_2408_12886.conservedModConstToUniform_injective`: canonical embedding
  $\xi \mapsto \xi_X = \sum_{x \in X} \xi_x$ (`def: CQX`).

## Source correspondence

All references are to `_UniformFunctions_v1.6.tex`
(`arXiv:2408.12886`, Sections 1 and 3):
- `\label{def: interaction}`: `IsInteraction`.
- `\label{def: exchangeable}`: `IsExchangeable`, `isExchangeable_iff_toSCC_eq`.
- Remark 3.2: `mapInteraction`, `mapInteraction_isInteraction`.
- Section 3 conserved quantities (`\mathrm{Consv}^\phi(S)`): `IsConservedQuantity`,
  `isConservedQuantity_iff_adj`, `conservedQuantities`, `ConservedQuantitiesModConst`.
- `\label{example: 1}`: `multiSpeciesExclusionDigraph`, `multiSpeciesStdBasis`,
  `finrank_multiSpeciesConserved`.
- `\label{example: 2}`: `annihilationCreationDigraph`, `annihilationCreationConserved`,
  `finrank_annihilationCreationConserved`, `quastelTwoColorDigraph`.
- `\label{def: CQX}`: `siteObservable`, `conservedUniformSum`, `conservedModConstToUniform`,
  `conservedModConstToUniform_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12886

open Finset Function Set Relation

section Interactions

variable {S : Type*}

/-- Symmetry of reachability `Relation.ReflTransGen D.Adj` in a symmetric digraph. -/
theorem reflTransGen_symm_of_isSymmetric {V : Type*} {D : Digraph V} (hsym : D.IsSymmetric)
    {u v : V} (h : ReflTransGen D.Adj u v) : ReflTransGen D.Adj v u := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih => exact .head (hsym hbc) ih

/-- Definition `def: interaction`: $\phi \subset (S \times S) \times (S \times S)$ is an
interaction if $(S \times S, \phi)$ is a symmetric digraph. -/
def IsInteraction (ϕ : Digraph (S × S)) : Prop :=
  ϕ.IsSymmetric

/-- Definitional unfolding of `IsInteraction`. -/
lemma isInteraction_def (ϕ : Digraph (S × S)) : IsInteraction ϕ = ϕ.IsSymmetric := rfl

/-- Definition `def: exchangeable`: An interaction $(S, \phi)$ is exchangeable if for every
$(s_1, s_2) \in S \times S$, the pairs $(s_1, s_2)$ and $(s_2, s_1)$ lie in the same connected
component of $(S \times S, \phi)$. -/
def IsExchangeable (ϕ : Digraph (S × S)) : Prop :=
  ∀ s₁ s₂ : S, ReflTransGen ϕ.Adj (s₁, s₂) (s₂, s₁)

/-- Definitional unfolding of `IsExchangeable`. -/
lemma isExchangeable_def (ϕ : Digraph (S × S)) :
    IsExchangeable ϕ = ∀ s₁ s₂ : S, ReflTransGen ϕ.Adj (s₁, s₂) (s₂, s₁) := rfl

/-- In a symmetric digraph $(S \times S, \phi)$, exchangeability is equivalent to $(s_1, s_2)$
and $(s_2, s_1)$ having the same connected component `ϕ.toSCC`. -/
theorem isExchangeable_iff_toSCC_eq (ϕ : Digraph (S × S)) :
    IsExchangeable ϕ ↔ ∀ s₁ s₂ : S, ϕ.toSCC (s₁, s₂) = ϕ.toSCC (s₂, s₁) := by
  refine ⟨fun hex s₁ s₂ ↦ ?_, fun hscc s₁ s₂ ↦ ?_⟩
  · rw [Digraph.toSCC_eq_iff]
    exact ⟨hex s₁ s₂, hex s₂ s₁⟩
  · exact (Digraph.toSCC_eq_iff.mp (hscc s₁ s₂)).1

/-- Swap involution $\iota(s_1, s_2) = (s_2, s_1)$ on $S \times S$ (Remark 3.2). -/
def swapPair (p : S × S) : S × S := (p.2, p.1)

@[simp]
theorem swapPair_swapPair (p : S × S) : swapPair (swapPair p) = p := by
  rcases p with ⟨s₁, s₂⟩
  rfl

/-- Conjugated transition map $\phi_+^\iota = \iota \circ \phi_+ \circ \iota$ (Remark 3.2). -/
def conjSwap (ϕ₀ : S × S → S × S) : S × S → S × S :=
  swapPair ∘ ϕ₀ ∘ swapPair

/-- The digraph $\phi = \mathrm{graph}(\phi_+) \cup \mathrm{graph}(\phi_+^\iota)$ induced by a
transition map $\phi_+ : S \times S \to S \times S$ (Remark 3.2). -/
def mapInteraction (ϕ₀ : S × S → S × S) : Digraph (S × S) where
  Adj p q := q = ϕ₀ p ∨ q = conjSwap ϕ₀ p

/-- Remark 3.2: When every nontrivial transition $p \mapsto \phi_+(p) \neq p$ is inverted by
$\phi_+^\iota(\phi_+(p)) = p$, the union $\phi = \mathrm{graph}(\phi_+) \cup
\mathrm{graph}(\phi_+^\iota)$ is a symmetric digraph (an interaction). -/
theorem mapInteraction_isInteraction {ϕ₀ : S × S → S × S}
    (hinv : ∀ p : S × S, ϕ₀ p ≠ p → conjSwap ϕ₀ (ϕ₀ p) = p) :
    IsInteraction (mapInteraction ϕ₀) := by
  intro p q hpq
  rcases hpq with rfl | rfl
  · by_cases hfix : ϕ₀ p = p
    · left
      rw [hfix, hfix]
    · right
      exact (hinv p hfix).symm
  · dsimp [conjSwap]
    set r := swapPair p
    by_cases hfix : ϕ₀ r = r
    · right
      dsimp [conjSwap]
      have hq : swapPair (ϕ₀ r) = p := by
        rw [hfix]
        exact swapPair_swapPair p
      rw [hq]
      exact hq.symm
    · left
      have hback := hinv r hfix
      dsimp [conjSwap] at hback
      have hstep := congrArg swapPair hback
      rw [swapPair_swapPair] at hstep
      have hr : swapPair r = p := swapPair_swapPair p
      rw [hr] at hstep
      exact hstep.symm

/-- Definition 3.3: A function $\xi : S \to \mathbb{R}$ is a conserved quantity for $(S, \phi)$
if $\tilde{\xi}(s_1, s_2) = \xi(s_1) + \xi(s_2)$ is constant on connected components of
$(S \times S, \phi)$. -/
def IsConservedQuantity (ϕ : Digraph (S × S)) (ξ : S → ℝ) : Prop :=
  ∀ p q : S × S, ReflTransGen ϕ.Adj p q → ξ p.1 + ξ p.2 = ξ q.1 + ξ q.2

/-- Definitional unfolding of `IsConservedQuantity`. -/
lemma isConservedQuantity_def (ϕ : Digraph (S × S)) (ξ : S → ℝ) :
    IsConservedQuantity ϕ ξ =
      ∀ p q : S × S, ReflTransGen ϕ.Adj p q → ξ p.1 + ξ p.2 = ξ q.1 + ξ q.2 := rfl

/-- Equivalent edgewise characterization: $\xi$ is a conserved quantity iff
$\xi(s_1) + \xi(s_2) = \xi(s'_1) + \xi(s'_2)$ for every edge $((s_1, s_2), (s'_1, s'_2)) \in \phi$.
-/
theorem isConservedQuantity_iff_adj (ϕ : Digraph (S × S)) (ξ : S → ℝ) :
    IsConservedQuantity ϕ ξ ↔
      ∀ s₁ s₂ s'₁ s'₂ : S, ϕ.Adj (s₁, s₂) (s'₁, s'₂) → ξ s₁ + ξ s₂ = ξ s'₁ + ξ s'₂ := by
  constructor
  · intro h s₁ s₂ s'₁ s'₂ hadj
    exact h (s₁, s₂) (s'₁, s'₂) (ReflTransGen.single hadj)
  · intro hadj p q hreach
    induction hreach with
    | refl => rfl
    | @tail b c _ hbc ih =>
      exact ih.trans (hadj b.1 b.2 c.1 c.2 hbc)

theorem isConservedQuantity_const (ϕ : Digraph (S × S)) (c : ℝ) :
    IsConservedQuantity ϕ (fun _ : S ↦ c) :=
  fun _ _ _ ↦ rfl

theorem IsConservedQuantity.add {ϕ : Digraph (S × S)} {ξ₁ ξ₂ : S → ℝ}
    (h₁ : IsConservedQuantity ϕ ξ₁) (h₂ : IsConservedQuantity ϕ ξ₂) :
    IsConservedQuantity ϕ (ξ₁ + ξ₂) := by
  intro p q h
  have e1 := h₁ p q h
  have e2 := h₂ p q h
  simp only [Pi.add_apply]
  linarith

theorem IsConservedQuantity.smul {ϕ : Digraph (S × S)} (a : ℝ) {ξ : S → ℝ}
    (h : IsConservedQuantity ϕ ξ) : IsConservedQuantity ϕ (a • ξ) := by
  intro p q hreach
  have e := h p q hreach
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    a * ξ p.1 + a * ξ p.2 = a * (ξ p.1 + ξ p.2) := by ring
    _ = a * (ξ q.1 + ξ q.2) := by rw [e]
    _ = a * ξ q.1 + a * ξ q.2 := by ring

/-- The $\mathbb{R}$-vector space of conserved quantities of an interaction $(S, \phi)$. -/
def conservedQuantities (S : Type*) (ϕ : Digraph (S × S)) : Submodule ℝ (S → ℝ) where
  carrier := {ξ | IsConservedQuantity ϕ ξ}
  zero_mem' := isConservedQuantity_const ϕ 0
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' a _ h := h.smul a

@[simp]
theorem mem_conservedQuantities_iff {ϕ : Digraph (S × S)} {ξ : S → ℝ} :
    ξ ∈ conservedQuantities S ϕ ↔ IsConservedQuantity ϕ ξ := .rfl

/-- The subspace of constant functions inside `conservedQuantities S ϕ`. -/
def constConservedSubmodule (S : Type*) (ϕ : Digraph (S × S)) :
    Submodule ℝ (conservedQuantities S ϕ) :=
  (constSubmodule S).comap (conservedQuantities S ϕ).subtype

@[simp]
theorem mem_constConservedSubmodule_iff {ϕ : Digraph (S × S)} {ξ : conservedQuantities S ϕ} :
    ξ ∈ constConservedSubmodule S ϕ ↔ ∃ c : ℝ, (ξ : S → ℝ) = fun _ ↦ c := .rfl

/-- The space $\mathrm{Consv}^\phi(S)$ of conserved quantities of $(S, \phi)$ modulo
constant functions. -/
abbrev ConservedQuantitiesModConst (S : Type*) (ϕ : Digraph (S × S)) :=
  conservedQuantities S ϕ ⧸ constConservedSubmodule S ϕ

/-- Every class in $\mathrm{Consv}^\phi(S)$ has a unique representative $\xi$ normalized at
base state $s_0$ by $\xi(s_0) = 0$. -/
theorem exists_normalized_rep_conservedQuantitiesModConst {ϕ : Digraph (S × S)} (s₀ : S)
    (Ξ : ConservedQuantitiesModConst S ϕ) :
    ∃ ξ : conservedQuantities S ϕ, Submodule.Quotient.mk ξ = Ξ ∧ ξ.1 s₀ = 0 := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ Ξ
  let c : ℝ := η.1 s₀
  let ηc : conservedQuantities S ϕ := ⟨fun _ ↦ c, isConservedQuantity_const ϕ c⟩
  refine ⟨η - ηc, ?_, ?_⟩
  · rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
    exact ⟨c, rfl⟩
  · simp [ηc, c]

theorem eq_of_isNormalized_conserved_of_mk_eq {ϕ : Digraph (S × S)} {s₀ : S}
    {ξ₁ ξ₂ : conservedQuantities S ϕ} (h₁ : ξ₁.1 s₀ = 0) (h₂ : ξ₂.1 s₀ = 0)
    (heq : (Submodule.Quotient.mk ξ₁ : ConservedQuantitiesModConst S ϕ) =
      Submodule.Quotient.mk ξ₂) :
    ξ₁ = ξ₂ := by
  rw [Submodule.Quotient.eq, mem_constConservedSubmodule_iff] at heq
  obtain ⟨c, hc⟩ := heq
  have hval := congrFun hc s₀
  simp only [Submodule.coe_sub, Pi.sub_apply, h₁, h₂, sub_zero] at hval
  have hc0 : c = 0 := hval.symm
  subst hc0
  ext s
  have := congrFun hc s
  simp only [Submodule.coe_sub, Pi.sub_apply] at this
  linarith

end Interactions

section ConcreteExamples

/-- The local state space $S_\kappa = \{0, 1, \ldots, \kappa\}$ of Example `example: 1`. -/
abbrev MultiSpeciesState (κ : ℕ) := Fin (κ + 1)

/-- Example `example: 1`: The multi-species exclusion interaction
$\phi^\kappa_{\mathrm{ms}} = \{((j, k), (k, j)) \mid j \neq k\}$ on $S_\kappa$. -/
def multiSpeciesExclusionDigraph (κ : ℕ) :
    Digraph (MultiSpeciesState κ × MultiSpeciesState κ) where
  Adj p q := p.1 ≠ p.2 ∧ q = (p.2, p.1)

/-- The nearest-neighbor exclusion interaction $\phi_{\mathrm{ex}} = \phi^1_{\mathrm{ms}}$ on
$S_1 = \{0, 1\}$. -/
abbrev exclusionDigraph : Digraph (MultiSpeciesState 1 × MultiSpeciesState 1) :=
  multiSpeciesExclusionDigraph 1

theorem multiSpeciesExclusionDigraph_isInteraction (κ : ℕ) :
    IsInteraction (multiSpeciesExclusionDigraph κ) := by
  rintro ⟨j, k⟩ ⟨j', k'⟩ ⟨hne, hq⟩
  cases hq
  exact ⟨hne.symm, rfl⟩

theorem multiSpeciesExclusionDigraph_isExchangeable (κ : ℕ) :
    IsExchangeable (multiSpeciesExclusionDigraph κ) := by
  intro j k
  by_cases heq : j = k
  · subst heq
    exact .refl
  · exact ReflTransGen.single ⟨heq, rfl⟩

/-- Every real-valued function on $S_\kappa$ is a conserved quantity for
$\phi^\kappa_{\mathrm{ms}}$. -/
theorem multiSpecies_all_isConservedQuantity (κ : ℕ) (ξ : MultiSpeciesState κ → ℝ) :
    IsConservedQuantity (multiSpeciesExclusionDigraph κ) ξ := by
  rw [isConservedQuantity_iff_adj]
  rintro j k j' k' ⟨_, hq⟩
  cases hq
  exact add_comm (ξ j) (ξ k)

/-- The $i$-th standard basis function $\xi^i \in \mathrm{Consv}^{\phi^\kappa_{\mathrm{ms}}}
(S_\kappa)$ for $i \in \{1, \ldots, \kappa\}$, defined by $\xi^i(0) = 0$ and
$\xi^i(j) = \delta_{ij}$ (`example: 1`). -/
def multiSpeciesStdBasisFun (κ : ℕ) (i : Fin κ) (j : MultiSpeciesState κ) : ℝ :=
  if j = i.succ then 1 else 0

/-- Evaluation map $\mathrm{Consv}^{\phi^\kappa_{\mathrm{ms}}}(S_\kappa) \to_{\mathbb{R}}
(\mathrm{Fin}\,\kappa \to \mathbb{R})$ at $1, \ldots, \kappa$ modulo $\xi(0)$. -/
def multiSpeciesEval (κ : ℕ) :
    conservedQuantities (MultiSpeciesState κ) (multiSpeciesExclusionDigraph κ) →ₗ[ℝ]
      (Fin κ → ℝ) where
  toFun ξ i := ξ.1 i.succ - ξ.1 0
  map_add' _ _ := by ext i; simp; ring
  map_smul' _ _ := by ext i; simp; ring

/-- Linear isomorphism $\mathrm{Consv}^{\phi^\kappa_{\mathrm{ms}}}(S_\kappa)
\simeq_{\mathbb{R}} (\mathrm{Fin}\,\kappa \to \mathbb{R})$ evaluating the normalized
representative at $1, \ldots, \kappa$. -/
noncomputable def multiSpeciesConservedEquiv (κ : ℕ) :
    ConservedQuantitiesModConst (MultiSpeciesState κ) (multiSpeciesExclusionDigraph κ) ≃ₗ[ℝ]
      (Fin κ → ℝ) where
  toLinearMap := Submodule.liftQ
    (constConservedSubmodule (MultiSpeciesState κ) (multiSpeciesExclusionDigraph κ))
    (multiSpeciesEval κ)
    (by
      rintro ξ hξ
      rw [mem_constConservedSubmodule_iff] at hξ
      rcases hξ with ⟨c, hc⟩
      rw [LinearMap.mem_ker]
      ext i
      simp [multiSpeciesEval, hc])
  invFun v := Submodule.Quotient.mk
    ⟨fun j : MultiSpeciesState κ ↦ if hj : j = 0 then 0 else v (j.pred hj),
      by
        rw [mem_conservedQuantities_iff]
        exact multiSpecies_all_isConservedQuantity κ _⟩
  left_inv Ξ := by
    obtain ⟨ξ, rfl, h0⟩ := exists_normalized_rep_conservedQuantitiesModConst (0 : Fin (κ + 1)) Ξ
    change Submodule.Quotient.mk
      (⟨fun j : MultiSpeciesState κ ↦
        if hj : j = 0 then 0 else (multiSpeciesEval κ ξ) (j.pred hj), _⟩ :
        conservedQuantities (MultiSpeciesState κ) (multiSpeciesExclusionDigraph κ)) =
      Submodule.Quotient.mk ξ
    congr 1
    ext j
    by_cases hj : j = 0
    · subst hj
      simp [h0]
    · simp [hj, multiSpeciesEval, h0]
  right_inv v := by
    ext i
    change multiSpeciesEval κ ⟨fun j : MultiSpeciesState κ ↦
      if hj : j = 0 then 0 else v (j.pred hj), _⟩ i = v i
    simp [multiSpeciesEval]

/-- Example `example: 1`: $\dim_{\mathbb{R}} \mathrm{Consv}^{\phi^\kappa_{\mathrm{ms}}}
(S_\kappa) = \kappa$. -/
theorem finrank_multiSpeciesConserved (κ : ℕ) :
    Module.finrank ℝ
      (ConservedQuantitiesModConst (MultiSpeciesState κ) (multiSpeciesExclusionDigraph κ)) = κ := by
  rw [(multiSpeciesConservedEquiv κ).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Quastel's two-color exclusion variant (`\kappa = 2` with `(1, 2) \leftrightarrow (2, 1)`
removed) is an interaction that is not exchangeable (Section 3, Remark after `example: 2`). -/
def quastelTwoColorDigraph : Digraph (MultiSpeciesState 2 × MultiSpeciesState 2) where
  Adj p q := p.1 ≠ p.2 ∧ (p.1 = 0 ∨ p.2 = 0) ∧ q = (p.2, p.1)

theorem quastelTwoColorDigraph_isInteraction : IsInteraction quastelTwoColorDigraph := by
  rintro ⟨j, k⟩ ⟨j', k'⟩ ⟨hne, h0, hq⟩
  cases hq
  exact ⟨hne.symm, h0.symm, rfl⟩

theorem quastelTwoColorDigraph_not_isExchangeable : ¬ IsExchangeable quastelTwoColorDigraph := by
  intro hex
  have hreach := hex 1 2
  have hfixed : ∀ q : MultiSpeciesState 2 × MultiSpeciesState 2,
      ReflTransGen quastelTwoColorDigraph.Adj (1, 2) q → q = (1, 2) := by
    intro q hq
    induction hq with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rw [ih] at hbc
      rcases hbc with ⟨_, h0, _⟩
      rcases h0 with h1 | h2
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
  have heq := hfixed (2, 1) hreach
  cases heq

/-- Example `example: 2`: Interaction on $S = \{-1, 0, +1\}$ (modeled by `Fin 3` via
$0 \mapsto -1$, $1 \mapsto 0$, $2 \mapsto +1$) for the two-species exclusion process with
annihilation and creation:
$(-1, 0) \leftrightarrow (0, -1)$, $(1, 0) \leftrightarrow (0, 1)$,
$(1, -1) \leftrightarrow (-1, 1)$, and $(1, -1) \leftrightarrow (0, 0) \leftrightarrow (-1, 1)$.
-/
def annihilationCreationDigraph : Digraph (Fin 3 × Fin 3) where
  Adj p q :=
    (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) ∨
    (p = (2, 1) ∧ q = (1, 2)) ∨ (p = (1, 2) ∧ q = (2, 1)) ∨
    (p = (2, 0) ∧ q = (0, 2)) ∨ (p = (0, 2) ∧ q = (2, 0)) ∨
    (p = (2, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (2, 0)) ∨
    (p = (1, 1) ∧ q = (0, 2)) ∨ (p = (0, 2) ∧ q = (1, 1))

theorem annihilationCreationDigraph_isInteraction :
    IsInteraction annihilationCreationDigraph := by
  intro p q hpq
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [annihilationCreationDigraph]

theorem annihilationCreationDigraph_isExchangeable :
    IsExchangeable annihilationCreationDigraph := by
  intro s₁ s₂
  fin_cases s₁ <;> fin_cases s₂
  · exact .refl
  · exact ReflTransGen.single (by simp [annihilationCreationDigraph])
  · exact ReflTransGen.single (by simp [annihilationCreationDigraph])
  · exact ReflTransGen.single (by simp [annihilationCreationDigraph])
  · exact .refl
  · exact ReflTransGen.single (by simp [annihilationCreationDigraph])
  · exact ReflTransGen.single (by simp [annihilationCreationDigraph])
  · exact ReflTransGen.single (by simp [annihilationCreationDigraph])
  · exact .refl

/-- The standard conserved quantity $\xi(j) = j$ on $\{-1, 0, +1\}$ for Example `example: 2`. -/
def annihilationCreationConserved : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]

theorem annihilationCreationConserved_isConserved :
    IsConservedQuantity annihilationCreationDigraph annihilationCreationConserved := by
  rw [isConservedQuantity_iff_adj]
  intro s₁ s₂ s'₁ s'₂ hadj
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    cases h1; cases h2
    simp [annihilationCreationConserved]

/-- Evaluation map $\mathrm{Consv}^\phi(\{-1, 0, +1\}) \to_{\mathbb{R}} \mathbb{R}$. -/
def annihilationCreationEval :
    conservedQuantities (Fin 3) annihilationCreationDigraph →ₗ[ℝ] ℝ where
  toFun ξ := ξ.1 2 - ξ.1 1
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

/-- Linear isomorphism $\mathrm{Consv}^\phi(\{-1, 0, +1\}) \simeq_{\mathbb{R}} \mathbb{R}$
for Example `example: 2`. -/
noncomputable def annihilationCreationConservedEquiv :
    ConservedQuantitiesModConst (Fin 3) annihilationCreationDigraph ≃ₗ[ℝ] ℝ where
  toLinearMap := Submodule.liftQ
    (constConservedSubmodule (Fin 3) annihilationCreationDigraph)
    annihilationCreationEval
    (by
      rintro ξ hξ
      rw [mem_constConservedSubmodule_iff] at hξ
      rcases hξ with ⟨c, hc⟩
      rw [LinearMap.mem_ker]
      simp [annihilationCreationEval, hc])
  invFun a := Submodule.Quotient.mk
    ⟨a • annihilationCreationConserved,
      annihilationCreationConserved_isConserved.smul a⟩
  left_inv Ξ := by
    obtain ⟨ξ, rfl, h1⟩ := exists_normalized_rep_conservedQuantitiesModConst (1 : Fin 3) Ξ
    have hadj := (isConservedQuantity_iff_adj _ _).mp ξ.2 2 0 1 1
      (by simp [annihilationCreationDigraph])
    simp only [h1, add_zero] at hadj
    change Submodule.Quotient.mk
      ⟨(annihilationCreationEval ξ) • annihilationCreationConserved, _⟩ =
      Submodule.Quotient.mk ξ
    congr 1
    ext j
    fin_cases j
    · dsimp [annihilationCreationEval, annihilationCreationConserved]
      linarith
    · dsimp [annihilationCreationEval, annihilationCreationConserved]
      simp [h1]
    · dsimp [annihilationCreationEval, annihilationCreationConserved]
      linarith
  right_inv a := by
    change annihilationCreationEval
      ⟨a • annihilationCreationConserved, _⟩ = a
    simp [annihilationCreationEval, annihilationCreationConserved]

/-- Example `example: 2`: $c_\phi = \dim_{\mathbb{R}} \mathrm{Consv}^\phi(\{-1, 0, +1\}) = 1$.
-/
theorem finrank_annihilationCreationConserved :
    Module.finrank ℝ (ConservedQuantitiesModConst (Fin 3) annihilationCreationDigraph) = 1 := by
  rw [annihilationCreationConservedEquiv.finrank_eq, Module.finrank_self]

end ConcreteExamples

section ConservedUniformEmbedding

variable {S X : Type*}

/-- The single-site observable $\xi_x(\eta) = \xi(\eta_x)$ on $S^X$. -/
def siteObservable (ξ : S → ℝ) (x : X) (η : Config S X) : ℝ :=
  ξ (η x)

@[simp]
theorem siteObservable_apply (ξ : S → ℝ) (x : X) (η : Config S X) :
    siteObservable ξ x η = ξ (η x) := rfl

/-- Every family $(\xi_x)_{x \in X}$ is uniformly local of radius $1$ (indeed radius $0$ in the
paper's closed-ball convention). -/
theorem siteObservable_isUniformlyLocal (D : Digraph X) (ξ : S → ℝ) :
    IsUniformlyLocalWithRadius D 1 (siteObservable ξ) := by
  refine ⟨zero_lt_one, fun x η η' hagree ↦ ?_⟩
  have hx : x ∈ ball D x 1 := mem_ball_self zero_lt_one
  simp [hagree x hx]

/-- Definition `def: CQX`: The uniform function $\xi_X = \sum_{x \in X} \xi_x \in
C^0_{\mathrm{unif}}(S^X_{s_0})$ associated to a function $\xi : S \to \mathbb{R}$. -/
noncomputable def conservedUniformSum {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (ξ : S → ℝ) : UniformFunctionsModConst S X D s₀ :=
  uniformlyLocalSumModConst hD s₀ (siteObservable_isUniformlyLocal D ξ)

theorem conservedUniformSum_def {D : Digraph X} (hD : IsConnectedLocallyFinite D)
    (s₀ : S) (ξ : S → ℝ) :
    conservedUniformSum hD s₀ ξ =
      uniformlyLocalSumModConst hD s₀ (siteObservable_isUniformlyLocal D ξ) := rfl

/-- Explicit formula for the normalized representative of $\xi_X$ on $S^X_{s_0}$:
$(\xi_X)(\eta) = \sum_{x \in X} (\xi(\eta_x) - \xi(s_0))$. -/
theorem uniformlyLocalSum_siteObservable_apply (s₀ : S) (ξ : S → ℝ)
    (η : FiniteSupportConfig S X s₀) :
    uniformlyLocalSum s₀ (siteObservable ξ) η = ∑ x ∈ η.supp, (ξ (η.1 x) - ξ s₀) := by
  rw [uniformlyLocalSum_def, tsum_eq_sum (s := η.supp)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [normalizeAtBase_def, siteObservable]
  · intro x hx
    rw [FiniteSupportConfig.mem_supp_iff, not_not] at hx
    simp [normalizeAtBase_def, siteObservable, hx]

/-- Linear map sending a conserved quantity $\xi$ to $\xi_X \in C^0_{\mathrm{unif}}(S^X_{s_0})$.
-/
noncomputable def conservedToUniform (D : Digraph X) (hD : IsConnectedLocallyFinite D)
    (ϕ : Digraph (S × S)) (s₀ : S) :
    conservedQuantities S ϕ →ₗ[ℝ] UniformFunctionsModConst S X D s₀ where
  toFun ξ := conservedUniformSum hD s₀ ξ.1
  map_add' ξ₁ ξ₂ := by
    simp only [conservedUniformSum, uniformlyLocalSumModConst_def, ← Submodule.Quotient.mk_add]
    congr 1
    ext η
    simp only [Submodule.coe_add, Pi.add_apply, uniformlyLocalSum_siteObservable_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  map_smul' a ξ := by
    simp only [conservedUniformSum, uniformlyLocalSumModConst_def, RingHom.id_apply,
      ← Submodule.Quotient.mk_smul]
    congr 1
    ext η
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      uniformlyLocalSum_siteObservable_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring

/-- Definition `def: CQX`: The canonical $\mathbb{R}$-linear map
$\mathrm{Consv}^\phi(S) \to C^0_{\mathrm{unif}}(S^X_{s_0})$ given by $\xi \mapsto \xi_X$. -/
noncomputable def conservedModConstToUniform (D : Digraph X) (hD : IsConnectedLocallyFinite D)
    (ϕ : Digraph (S × S)) (s₀ : S) :
    ConservedQuantitiesModConst S ϕ →ₗ[ℝ] UniformFunctionsModConst S X D s₀ :=
  Submodule.liftQ (constConservedSubmodule S ϕ) (conservedToUniform D hD ϕ s₀)
    (by
      rintro ξ hξ
      rw [mem_constConservedSubmodule_iff] at hξ
      rcases hξ with ⟨c, hc⟩
      rw [LinearMap.mem_ker]
      change conservedUniformSum hD s₀ ξ.1 = 0
      simp only [conservedUniformSum, uniformlyLocalSumModConst_def, Submodule.Quotient.mk_eq_zero,
        mem_constUniformSubmodule_iff]
      refine ⟨0, ?_⟩
      ext η
      simp [uniformlyLocalSum_siteObservable_apply, hc])

@[simp]
theorem conservedModConstToUniform_mk (D : Digraph X) (hD : IsConnectedLocallyFinite D)
    (ϕ : Digraph (S × S)) (s₀ : S) (ξ : conservedQuantities S ϕ) :
    conservedModConstToUniform D hD ϕ s₀ (Submodule.Quotient.mk ξ) =
      conservedUniformSum hD s₀ ξ.1 := rfl

theorem changeBaseModConst_conservedModConstToUniform {D : Digraph X}
    (hD : IsConnectedLocallyFinite D) (ϕ : Digraph (S × S)) (s₀ s₁ : S)
    (Ξ : ConservedQuantitiesModConst S ϕ) :
    changeBaseModConst hD s₀ s₁ (conservedModConstToUniform D hD ϕ s₀ Ξ) =
      conservedModConstToUniform D hD ϕ s₁ Ξ := by
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ Ξ
  exact changeBaseModConst_uniformlyLocalSum hD s₀ s₁ (siteObservable_isUniformlyLocal D ξ.1)

/-- When $X$ is nonempty, $\xi \mapsto \xi_X$ is injective on $\mathrm{Consv}^\phi(S)$. -/
theorem conservedModConstToUniform_injective [Nonempty X] (D : Digraph X)
    (hD : IsConnectedLocallyFinite D) (ϕ : Digraph (S × S)) (s₀ : S) :
    Function.Injective (conservedModConstToUniform D hD ϕ s₀) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro Ξ hΞ
  obtain ⟨ξ, rfl, h0⟩ := exists_normalized_rep_conservedQuantitiesModConst s₀ Ξ
  rw [conservedModConstToUniform_mk, conservedUniformSum, uniformlyLocalSumModConst_def,
    Submodule.Quotient.mk_eq_zero, mem_constUniformSubmodule_iff] at hΞ
  obtain ⟨c, hc⟩ := hΞ
  have hc0 : c = 0 := by
    have := congrFun hc (baseFiniteConfig s₀)
    simp [uniformlyLocalSum_siteObservable_apply] at this
    exact this.symm
  subst hc0
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [Submodule.Quotient.mk_eq_zero, mem_constConservedSubmodule_iff]
  refine ⟨0, ?_⟩
  ext s
  by_cases hs : s = s₀
  · subst hs
    exact h0
  · let ηs : FiniteSupportConfig S X s₀ :=
      ⟨Function.update (baseConfig s₀) x₀ s, by
        refine (Set.finite_singleton x₀).subset fun z hz ↦ ?_
        simp only [mem_configSupport_iff, Function.update_apply, baseConfig_apply] at hz
        by_contra hzx
        exact hz (ite_eq_right hzx)⟩
    have hsupp : ηs.supp = {x₀} := by
      ext z
      rw [FiniteSupportConfig.mem_supp_iff]
      by_cases hzx : z = x₀
      · subst hzx
        simp [ηs, hs]
      · simp [ηs, hzx]
    have hval := congrFun hc ηs
    change uniformlyLocalSum s₀ (siteObservable ξ.1) ηs = 0 at hval
    rw [uniformlyLocalSum_siteObservable_apply, hsupp, Finset.sum_singleton] at hval
    simp only [ηs, Function.update_self, h0, sub_zero] at hval
    exact hval

end ConservedUniformEmbedding

end Papers.arxiv_2408_12886
