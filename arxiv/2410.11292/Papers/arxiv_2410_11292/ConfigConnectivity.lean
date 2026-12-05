module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.Interaction

/-!
# Configuration-Space Connectivity and Irreducible Quantification

Formalization of configuration transitions, irreducible quantification (`def:irreq`),
`lem:irred-q-implies-exchangeable`, and `lem:app-exchangeable` from Section 2 of
`arXiv:2410.11292v1`.

## Main declarations

- `Papers.arxiv_2410_11292.Interaction.configDigraph`: configuration digraph `(S^X, Φ_E)`.
- `Papers.arxiv_2410_11292.Interaction.configSum`: total conserved quantity `ξ_X(η)`.
- `Papers.arxiv_2410_11292.Interaction.IsIrreduciblyQuantified`: irreducible quantification
  (`def:irreq`).
- `Papers.arxiv_2410_11292.Interaction.IsIrreduciblyQuantified.isSeparable`,
  `Papers.arxiv_2410_11292.Interaction.IsIrreduciblyQuantified.isExchangeable_of_isSwapSymmetric`:
  corrected `lem:irred-q-implies-exchangeable` under `IsSwapSymmetric`.
- `Papers.arxiv_2410_11292.Interaction.configSwap_reachable_of_isExchangeable`:
  `lem:app-exchangeable`.

## Source correspondence

- `main.tex:304-340` (`def:irreq`, `lem:irred-q-implies-exchangeable`).
- `main.tex:344-372` (`lem:app-exchangeable`).
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Finset Function Relation

namespace Interaction

section ConfigAndIrredQ

variable {S : Type*} (I : Interaction S)

/-- Configuration-space transition digraph `(S^X, Φ_E)` on a simple graph `(X, G)`
(`main.tex:163-167, 304-308`). -/
def configDigraph {X : Type*} (G : SimpleGraph X) : Digraph (X → S) where
  Adj η η' := ∃ x y : X, G.Adj x y ∧ I.phi.Adj (η x, η y) (η' x, η' y) ∧
    ∀ z, z ≠ x → z ≠ y → η z = η' z

/-- Adjacency characterization for `I.configDigraph G`. -/
@[simp, grind =]
lemma configDigraph_adj {X : Type*} (G : SimpleGraph X) (η η' : X → S) :
    (I.configDigraph G).Adj η η' ↔
      ∃ x y : X, G.Adj x y ∧ I.phi.Adj (η x, η y) (η' x, η' y) ∧
        ∀ z, z ≠ x → z ≠ y → η z = η' z :=
  Iff.rfl

/-- `(S^X, Φ_E)` is symmetric (`main.tex:167, 308`). -/
theorem configDigraph_isSymmetric {X : Type*} (G : SimpleGraph X) :
    (I.configDigraph G).IsSymmetric := by
  rintro η η' ⟨x, y, hxy, hadj, heq⟩
  exact ⟨x, y, hxy, I.symm hadj, fun z hzx hzy ↦ (heq z hzx hzy).symm⟩

/-- `(S^X, Φ_E)` is loopless. -/
theorem configDigraph_isLoopless {X : Type*} (G : SimpleGraph X) :
    (I.configDigraph G).IsLoopless := by
  rintro η ⟨x, y, _, hadj, _⟩
  exact I.loopless (η x, η y) hadj

/-- Weakly connected component equality in `I.configDigraph G` is `ReflTransGen` of adjacency. -/
theorem configDigraph_toWCC_eq_iff {X : Type*} (G : SimpleGraph X) {η η' : X → S} :
    (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η' ↔
      ReflTransGen (I.configDigraph G).Adj η η' :=
  digraph_toWCC_eq_iff_reflTransGen (I.configDigraph_isSymmetric G) (I.configDigraph_isLoopless G)

/-- Closing `I` under site-swap leaves `configDigraph G` invariant for any symmetric `G`. -/
@[simp]
theorem configDigraph_swapClosure {X : Type*} (G : SimpleGraph X) :
    I.swapClosure.configDigraph G = I.configDigraph G := by
  ext η η'
  simp only [configDigraph_adj, swapClosure_adj, Prod.swap_prod_mk]
  constructor
  · rintro ⟨x, y, hxy, h1 | h2, hrest⟩
    · exact ⟨x, y, hxy, h1, hrest⟩
    · exact ⟨y, x, hxy.symm, h2, fun z hzy hzx ↦ hrest z hzx hzy⟩
  · rintro ⟨x, y, hxy, h1, hrest⟩
    exact ⟨x, y, hxy, Or.inl h1, hrest⟩

/-- Sum of a conserved quantity over all vertices of a finite graph `X`: `ξ_X(η) = ∑ x, ξ(η x)`
(`main.tex:158-162, 310-314`). -/
def configSum {X : Type*} [Fintype X] (ξ : S → ℝ) (η : X → S) : ℝ :=
  ∑ x : X, ξ (η x)

/-- Definitional unfolding of `Interaction.configSum`. -/
lemma configSum_def {X : Type*} [Fintype X] (ξ : S → ℝ) (η : X → S) :
    configSum ξ η = ∑ x : X, ξ (η x) :=
  rfl

/-- Adding a constant to `ξ` cancels when comparing `configSum` of two configurations on `X`. -/
theorem configSum_add_const_eq_iff {X : Type*} [Fintype X] (ξ : S → ℝ) (c : ℝ) (η η' : X → S) :
    configSum (fun s ↦ ξ s + c) η = configSum (fun s ↦ ξ s + c) η' ↔
      configSum ξ η = configSum ξ η' := by
  simp only [configSum, Finset.sum_add_distrib, add_left_inj, Finset.sum_const, nsmul_eq_mul]

/-- An interaction `(S, φ)` is irreducibly quantified if for every finite connected graph
`(X, E)` and all `η, η' ∈ S^X`, equality `ξ_X(η) = ξ_X(η')` for all conserved quantities `ξ`
forces `η` and `η'` to lie in the same connected component of `(S^X, Φ_E)` (`def:irreq`,
`main.tex:318`). -/
def IsIrreduciblyQuantified : Prop :=
  ∀ {X : Type} [Fintype X] (G : SimpleGraph X), G.Connected →
    ∀ η η' : X → S, (∀ ξ : I.mapPhi, configSum (ξ : S → ℝ) η = configSum (ξ : S → ℝ) η') →
      (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η'

/-- Definitional unfolding of `Interaction.IsIrreduciblyQuantified`. -/
lemma isIrreduciblyQuantified_def :
    I.IsIrreduciblyQuantified =
      ∀ {X : Type} [Fintype X] (G : SimpleGraph X), G.Connected →
        ∀ η η' : X → S, (∀ ξ : I.mapPhi, configSum (ξ : S → ℝ) η = configSum (ξ : S → ℝ) η') →
          (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η' :=
  rfl

/-- Characterization of `Interaction.IsIrreduciblyQuantified`. -/
lemma isIrreduciblyQuantified_iff :
    I.IsIrreduciblyQuantified ↔
      ∀ {X : Type} [Fintype X] (G : SimpleGraph X), G.Connected →
        ∀ η η' : X → S, (∀ ξ : I.mapPhi, configSum (ξ : S → ℝ) η = configSum (ξ : S → ℝ) η') →
          (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η' :=
  Iff.rfl

/-- Representative-free formulation of `IsIrreduciblyQuantified` modulo constants (`Consv^φ`). -/
theorem isIrreduciblyQuantified_iff_consvPhi :
    I.IsIrreduciblyQuantified ↔
      ∀ {X : Type} [Fintype X] (G : SimpleGraph X), G.Connected →
        ∀ η η' : X → S,
          (∀ q : I.consvPhi,
            ∃ ξ : I.mapPhi, Submodule.Quotient.mk ξ = q ∧
              configSum (ξ : S → ℝ) η = configSum (ξ : S → ℝ) η') →
          (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η' := by
  constructor
  · intro h X _ G hG η η' hq
    refine h G hG η η' fun ξ ↦ ?_
    obtain ⟨ξ', hmk, heq⟩ := hq (Submodule.Quotient.mk ξ)
    have hdiff : ξ - ξ' ∈ (constSubmodule S).comap I.mapPhi.subtype :=
      (Submodule.Quotient.eq _).mp hmk.symm
    rw [Submodule.mem_comap, Submodule.coe_subtype, mem_constSubmodule_iff] at hdiff
    obtain ⟨c, hc⟩ := hdiff
    have hxi : (ξ : S → ℝ) = fun s ↦ (ξ' : S → ℝ) s + c := by
      ext s
      have hs := congrFun hc s
      simp only [Submodule.coe_sub, Pi.sub_apply, Function.const_apply] at hs
      linarith
    rw [hxi, configSum_add_const_eq_iff]
    exact heq
  · intro h X _ G hG η η' hm
    refine h G hG η η' fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H ξ => exact ⟨ξ, rfl, hm ξ⟩

/-- `IsIrreduciblyQuantified` is invariant under `swapClosure`. -/
@[simp, grind =]
theorem isIrreduciblyQuantified_swapClosure_iff :
    I.swapClosure.IsIrreduciblyQuantified ↔ I.IsIrreduciblyQuantified := by
  simp only [isIrreduciblyQuantified_def]
  exact ⟨fun h _ _ G hG η η' hs ↦ by
      rw [← configDigraph_swapClosure (I := I)]
      exact h G hG η η' fun ξ ↦ hs ⟨ξ.1, mapPhi_swapClosure (I := I) ▸ ξ.2⟩,
    fun h _ _ G hG η η' hs ↦ by
      rw [configDigraph_swapClosure]
      exact h G hG η η' fun ξ ↦ hs ⟨ξ.1, (mapPhi_swapClosure (I := I)).symm ▸ ξ.2⟩⟩

/-- `IsIrreduciblyQuantified` transfers along arbitrary universe-polymorphic finite connected graphs
`(X : Type u, G : SimpleGraph X)`. -/
theorem IsIrreduciblyQuantified.forall_type {X : Type*} [Fintype X] {G : SimpleGraph X}
    (hI : I.IsIrreduciblyQuantified) (hG : G.Connected) (η η' : X → S)
    (hsum : ∀ ξ : I.mapPhi, configSum (ξ : S → ℝ) η = configSum (ξ : S → ℝ) η') :
    (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC η' := by
  let n := Fintype.card X
  let e : X ≃ Fin n := Fintype.equivFin X
  let G' : SimpleGraph (Fin n) := G.map e.toEmbedding
  have hG' : G'.Connected :=
    { preconnected := fun i j ↦ by
        obtain ⟨w⟩ := hG.preconnected (e.symm i) (e.symm j)
        let hom : G →g G' :=
          { toFun := e
            map_rel' := fun {a b} hab ↦ ⟨e.injective.ne (G.ne_of_adj hab), a, b, hab, rfl, rfl⟩ }
        have he1 : hom (e.symm i) = i := e.apply_symm_apply i
        have he2 : hom (e.symm j) = j := e.apply_symm_apply j
        rw [← he1, ← he2]
        exact SimpleGraph.Walk.reachable (w.map hom)
      nonempty := hG.nonempty.map e }
  let η₁ : Fin n → S := fun i ↦ η (e.symm i)
  let η₂ : Fin n → S := fun i ↦ η' (e.symm i)
  have hsum' : ∀ ξ : I.mapPhi, configSum (ξ : S → ℝ) η₁ = configSum (ξ : S → ℝ) η₂ := by
    intro ξ
    have he1 : configSum (ξ : S → ℝ) η₁ = configSum (ξ : S → ℝ) η := by
      simp only [configSum, η₁]
      exact e.symm.sum_comp (fun x ↦ (ξ : S → ℝ) (η x))
    have he2 : configSum (ξ : S → ℝ) η₂ = configSum (ξ : S → ℝ) η' := by
      simp only [configSum, η₂]
      exact e.symm.sum_comp (fun x ↦ (ξ : S → ℝ) (η' x))
    rw [he1, he2]
    exact hsum ξ
  have hwcc := hI G' hG' η₁ η₂ hsum'
  rw [configDigraph_toWCC_eq_iff I G'] at hwcc
  rw [configDigraph_toWCC_eq_iff I G]
  have transport : ∀ ζ₁ ζ₂ : Fin n → S,
      ReflTransGen (I.configDigraph G').Adj ζ₁ ζ₂ →
        ReflTransGen (I.configDigraph G).Adj (ζ₁ ∘ e) (ζ₂ ∘ e) := by
    intro ζ₁ ζ₂ hr
    induction hr with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      obtain ⟨i, j, hij, hadj, hrest⟩ := hbc
      have hij' : G.Adj (e.symm i) (e.symm j) := by
        rcases hij with ⟨_, x, y, hxy, hx, hy⟩
        change e x = i at hx
        change e y = j at hy
        have hx' : x = e.symm i := by rw [← hx, e.symm_apply_apply]
        have hy' : y = e.symm j := by rw [← hy, e.symm_apply_apply]
        simpa [hx', hy'] using hxy
      refine ⟨e.symm i, e.symm j, hij', ?_, fun z hzx hzy ↦ ?_⟩
      · simpa [Function.comp_apply] using hadj
      · exact hrest (e z) (fun h ↦ hzx (by simpa using congrArg e.symm h))
          (fun h ↦ hzy (by simpa using congrArg e.symm h))
  have hres := transport η₁ η₂ hwcc
  have h1 : η₁ ∘ e = η := by ext x; simp [η₁]
  have h2 : η₂ ∘ e = η' := by ext x; simp [η₂]
  rwa [h1, h2] at hres

private lemma congr_irredQ_fwd {A B : Type*} (J : Interaction A) (f : A ≃ B)
    (hJ : J.IsIrreduciblyQuantified) : (J.congr f).IsIrreduciblyQuantified := by
  intro X _ G hG η η' hsum
  have hsum' : ∀ ξ : J.mapPhi,
      configSum (ξ : A → ℝ) (fun x ↦ f.symm (η x)) =
        configSum (ξ : A → ℝ) (fun x ↦ f.symm (η' x)) := by
    intro ξ
    have hmem : (fun b ↦ (ξ : A → ℝ) (f.symm b)) ∈ (J.congr f).mapPhi :=
      fun a b c d hab ↦ ξ.2 (f.symm a) (f.symm b) (f.symm c) (f.symm d) hab
    exact hsum ⟨fun b ↦ (ξ : A → ℝ) (f.symm b), hmem⟩
  have hwcc := hJ G hG (fun x ↦ f.symm (η x)) (fun x ↦ f.symm (η' x)) hsum'
  rw [configDigraph_toWCC_eq_iff J G] at hwcc
  rw [configDigraph_toWCC_eq_iff (J.congr f) G]
  have hmap : ∀ ζ₁ ζ₂ : X → A,
      ReflTransGen (J.configDigraph G).Adj ζ₁ ζ₂ →
        ReflTransGen ((J.congr f).configDigraph G).Adj (fun x ↦ f (ζ₁ x)) (fun x ↦ f (ζ₂ x)) := by
    intro ζ₁ ζ₂ hr
    induction hr with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      obtain ⟨x, y, hxy, hadj, hrest⟩ := hbc
      exact ⟨x, y, hxy, by simpa [congr_adj] using hadj, fun z hx hy ↦ congrArg f (hrest z hx hy)⟩
  simpa [f.apply_symm_apply] using hmap (fun x ↦ f.symm (η x)) (fun x ↦ f.symm (η' x)) hwcc

/-- `Interaction.IsIrreduciblyQuantified` is preserved by state-space bijections. -/
theorem congr_isIrreduciblyQuantified_iff {S' : Type*} (e : S ≃ S') :
    (I.congr e).IsIrreduciblyQuantified ↔ I.IsIrreduciblyQuantified := by
  refine ⟨fun h ↦ ?_, fun h ↦ congr_irredQ_fwd I e h⟩
  have h1 : ((I.congr e).congr e.symm).IsIrreduciblyQuantified :=
    congr_irredQ_fwd (I.congr e) e.symm h
  have h2 : (I.congr e).congr e.symm = I := by
    ext ⟨s, t⟩ ⟨s', t'⟩
    simp [congr_adj]
  rwa [h2] at h1

/-- First half of `lem:irred-q-implies-exchangeable` (`main.tex:325-335`): every irreducibly
quantified interaction is separable (`|X| = 1`). -/
theorem IsIrreduciblyQuantified.isSeparable (hI : I.IsIrreduciblyQuantified) : I.IsSeparable := by
  intro s t hξ
  let G : SimpleGraph Unit := ⊥
  have hG : G.Connected := ⟨fun _ _ ↦ ⟨SimpleGraph.Walk.nil⟩⟩
  have hsum : ∀ ξ : I.mapPhi,
      configSum (ξ : S → ℝ) (fun _ : Unit ↦ s) = configSum (ξ : S → ℝ) (fun _ : Unit ↦ t) :=
    fun ξ ↦ by simp only [configSum, Finset.univ_unique, Finset.sum_singleton]; exact hξ ξ
  have hwcc := hI G hG (fun _ ↦ s) (fun _ ↦ t) hsum
  rw [configDigraph_toWCC_eq_iff I G, ReflTransGen.cases_head_iff] at hwcc
  rcases hwcc with heq | ⟨_, ⟨x, y, hxy, _⟩, _⟩
  · exact congrFun heq ()
  · exact ((SimpleGraph.bot_adj x y).mp hxy).elim

/-- Second half of `lem:irred-q-implies-exchangeable` (`main.tex:325-340`): under coordinate-swap
invariance (`IsSwapSymmetric`), every irreducibly quantified interaction is exchangeable (`K_2`). -/
theorem IsIrreduciblyQuantified.isExchangeable_of_isSwapSymmetric
    (hI : I.IsIrreduciblyQuantified) (hswap : I.IsSwapSymmetric) : I.IsExchangeable := by
  rw [isExchangeable_iff]
  intro s t
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected :=
    ⟨fun a b ↦ by
      rcases eq_or_ne a b with rfl | hne
      · exact ⟨SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons hne SimpleGraph.Walk.nil⟩⟩
  let η : Fin 2 → S := ![s, t]
  let η' : Fin 2 → S := ![t, s]
  have hsum : ∀ ξ : I.mapPhi, configSum (ξ : S → ℝ) η = configSum (ξ : S → ℝ) η' := by
    intro ξ
    simp only [configSum, Fin.sum_univ_two, η, η', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hwcc := hI G hG η η' hsum
  rw [configDigraph_toWCC_eq_iff I G] at hwcc
  have hmap : ∀ ζ₁ ζ₂ : Fin 2 → S,
      ReflTransGen (I.configDigraph G).Adj ζ₁ ζ₂ →
        ReflTransGen I.phi.Adj (ζ₁ 0, ζ₁ 1) (ζ₂ 0, ζ₂ 1) := by
    intro ζ₁ ζ₂ hr
    induction hr with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      obtain ⟨x, y, hxy, hadj, _⟩ := hbc
      fin_cases x <;> fin_cases y
      · exact (hxy rfl).elim
      · exact hadj
      · exact hswap _ _ _ _ hadj
      · exact (hxy rfl).elim
  simpa [η, η'] using hmap η η' hwcc

/-- Swap a configuration at vertices `x, y : X` (`η^{x, y}`, `main.tex:344-351`). -/
def configSwap {X : Type*} [DecidableEq X] (η : X → S) (x y : X) (z : X) : S :=
  η (Equiv.swap x y z)

/-- Values of `configSwap η x y` at `z`. -/
lemma configSwap_apply {X : Type*} [DecidableEq X] (η : X → S) (x y z : X) :
    configSwap η x y z = η (Equiv.swap x y z) :=
  rfl

/-- Swapping a site with itself leaves the configuration unchanged. -/
@[simp]
lemma configSwap_self {X : Type*} [DecidableEq X] (η : X → S) (x : X) :
    configSwap η x x = η := by
  ext z
  simp [configSwap]

/-- Values of `configSwap η x y` at `x`, `y`, and all other vertices. -/
lemma configSwap_eq_adj {X : Type*} [DecidableEq X] {x y : X} (_hne : x ≠ y) (η : X → S) :
    configSwap η x y x = η y ∧ configSwap η x y y = η x ∧
      ∀ z, z ≠ x → z ≠ y → configSwap η x y z = η z := by
  refine ⟨?_, ?_, fun z hzx hzy ↦ ?_⟩
  · simp [configSwap, Equiv.swap_apply_left]
  · simp [configSwap, Equiv.swap_apply_right]
  · simp [configSwap, Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma reachable_configSwap_of_adj {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (hI : I.IsExchangeable) {x y : X} (hadj : G.Adj x y) (η : X → S) :
    ReflTransGen (I.configDigraph G).Adj η (configSwap η x y) := by
  have hne : x ≠ y := G.ne_of_adj hadj
  have hpath := (isExchangeable_iff I).mp hI (η x) (η y)
  let mkCfg : S × S → X → S := fun p z ↦ if z = x then p.1 else if z = y then p.2 else η z
  have hlift : ∀ p q : S × S, ReflTransGen I.phi.Adj p q →
      ReflTransGen (I.configDigraph G).Adj (mkCfg p) (mkCfg q) := by
    intro p q hr
    induction hr with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      refine ⟨x, y, hadj, ?_, fun z hzx hzy ↦ ?_⟩
      · simpa [mkCfg, hne.symm] using hbc
      · simp [mkCfg, hzx, hzy]
  have h0 : mkCfg (η x, η y) = η := by
    ext z
    dsimp only [mkCfg]
    split_ifs with h1 h2 <;> simp_all
  have h1 : mkCfg (η y, η x) = configSwap η x y := by
    ext z
    dsimp only [mkCfg, configSwap]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hres := hlift (η x, η y) (η y, η x) hpath
  rwa [h0, h1] at hres

/-- `lem:app-exchangeable` (`main.tex:354-372`): in an exchangeable interaction on a connected
graph `(X, E)`, swapping any two sites `η ↦ η^{x, y}` stays in the same connected component of
`(S^X, Φ_E)`. -/
theorem configSwap_reachable_of_isExchangeable {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (hI : I.IsExchangeable) (hG : G.Connected) (η : X → S) (x y : X) :
    ReflTransGen (I.configDigraph G).Adj η (configSwap η x y) := by
  obtain ⟨w⟩ := hG.preconnected x y
  clear hG
  induction w generalizing η with
  | nil =>
    rw [configSwap_self]
  | @cons u v z hadj p ih =>
    by_cases huz : u = z
    · subst huz
      rw [configSwap_self]
    · by_cases hvz : v = z
      · subst hvz
        exact reachable_configSwap_of_adj I hI hadj η
      · have huv : u ≠ v := G.ne_of_adj hadj
        have hstep1 := reachable_configSwap_of_adj I hI hadj η
        have hstep2 := ih (configSwap η u v)
        have hstep3 := reachable_configSwap_of_adj I hI hadj (configSwap (configSwap η u v) v z)
        have hfinal : configSwap (configSwap (configSwap η u v) v z) u v = configSwap η u z := by
          ext a
          simp only [configSwap]
          have hswap : Equiv.swap u v (Equiv.swap v z (Equiv.swap u v a)) = Equiv.swap u z a := by
            simp only [Equiv.swap_apply_def]
            split_ifs <;> simp_all
          rw [hswap]
        rw [← hfinal]
        exact hstep1.trans (hstep2.trans hstep3)

/-- Connected-component form of `lem:app-exchangeable`. -/
theorem configSwap_toWCC_eq_of_isExchangeable {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (hI : I.IsExchangeable) (hG : G.Connected) (η : X → S) (x y : X) :
    (I.configDigraph G).toWCC η = (I.configDigraph G).toWCC (configSwap η x y) :=
  Digraph.toWCC_eq_of_reflTransGen (configSwap_reachable_of_isExchangeable I hI hG η x y)

end ConfigAndIrredQ

end Interaction

end Papers.arxiv_2410_11292
