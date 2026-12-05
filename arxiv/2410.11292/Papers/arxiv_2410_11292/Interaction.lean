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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Interactions, Exchangeability, Conserved Quantities, and Separability

Core definitions and basic structural theory from Sections 1 and 2 of Hidetada Wachi,
*Decision problem on interactions* (`arXiv:2410.11292v1`).

## Main declarations

- `Papers.arxiv_2410_11292.Interaction`: loopless symmetric digraph `(S × S, φ)`
  (`def:interaction`).
- `Papers.arxiv_2410_11292.Interaction.IsSwapSymmetric`,
  `Papers.arxiv_2410_11292.Interaction.swapClosure`: site-swap symmetry and swap closure.
- `Papers.arxiv_2410_11292.Interaction.IsExchangeable`: exchangeability (`def:interaction`).
- `Papers.arxiv_2410_11292.Interaction.IsConserved`,
  `Papers.arxiv_2410_11292.Interaction.mapPhi`,
  `Papers.arxiv_2410_11292.Interaction.consvPhi`,
  `Papers.arxiv_2410_11292.Interaction.consvBaseEquiv`,
  `Papers.arxiv_2410_11292.Interaction.IsSeparable`: conserved quantities, quotient modulo
  constants, basepoint isomorphism (`rem:basis`), and separability (`def:separable`).
- `Papers.arxiv_2410_11292.ofArcList`, `Papers.arxiv_2410_11292.exists_ofArcList_eq`:
  computable arc-list encoding of interactions on `Fin n`.

## Source correspondence

- `main.tex:144-148`, `225-231` (`def:interaction`): `Interaction`, `Interaction.IsExchangeable`.
- `main.tex:257-264` (`def:conserved-quantity`): `Interaction.IsConserved`, `Interaction.mapPhi`,
  `Interaction.consvPhi`.
- `main.tex:274` (`rem:basis`): `Interaction.consvBaseEquiv`.
- `main.tex:278-285` (`def:separable`): `Interaction.IsSeparable`,
  `Interaction.isSeparable_iff_consvPhi`.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Finset Function Relation

/-! ### 1. Interactions and Exchangeability -/

/-- An interaction `(S, φ)` on a state space `S`, modeled as a loopless symmetric digraph
`phi : Digraph (S × S)` (`def:interaction`, `main.tex:144-148, 157, 225-231`). -/
@[ext]
structure Interaction (S : Type*) where
  /-- The directed graph of allowed two-site state transitions on `S × S`. -/
  phi : Digraph (S × S)
  /-- Transition availability is symmetric. -/
  symm : phi.IsSymmetric
  /-- Transitions have no self-loops. -/
  loopless : phi.IsLoopless

/-- Weakly connected component equality in a loopless symmetric digraph is `ReflTransGen` of
adjacency. -/
theorem digraph_toWCC_eq_iff_reflTransGen {V : Type*} {D : Digraph V} (hs : D.IsSymmetric)
    (hl : D.IsLoopless) {u v : V} : D.toWCC u = D.toWCC v ↔ ReflTransGen D.Adj u v := by
  rw [Digraph.toWCC_eq_iff_reachable]
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact .refl
    | @cons a b c hadj _ ih =>
      have hadj' : D.Adj a b := hadj.2.elim id (fun h ↦ hs h)
      exact .head hadj' ih
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      exact ih.trans (SimpleGraph.Adj.reachable ⟨fun heq ↦ hl b (heq ▸ hbc), Or.inl hbc⟩)

namespace Interaction

section Basic

variable {S : Type*} (I : Interaction S)

/-- Symmetric adjacency relation on `I.phi`. -/
theorem symm_adj {u v : S × S} (h : I.phi.Adj u v) : I.phi.Adj v u :=
  I.symm h

/-- Symmetric adjacency equivalence on `I.phi`. -/
theorem adj_comm {u v : S × S} : I.phi.Adj u v ↔ I.phi.Adj v u :=
  ⟨I.symm_adj, I.symm_adj⟩

/-- Distinctness of endpoints of any transition edge. -/
theorem ne_of_adj {u v : S × S} (h : I.phi.Adj u v) : u ≠ v :=
  I.loopless.ne_of_adj h

/-- Connected-component equality in `I.phi` is `ReflTransGen I.phi.Adj`. -/
theorem toWCC_eq_iff_reflTransGen {u v : S × S} :
    I.phi.toWCC u = I.phi.toWCC v ↔ ReflTransGen I.phi.Adj u v :=
  digraph_toWCC_eq_iff_reflTransGen I.symm I.loopless

/-- Site-swap symmetry of an interaction: `((s, t), (s', t')) ∈ φ → ((t, s), (t', s')) ∈ φ`.
This property holds in all diagrams of Section 4 and is tacitly assumed in `main.tex:337`. -/
def IsSwapSymmetric : Prop :=
  ∀ s t s' t' : S, I.phi.Adj (s, t) (s', t') → I.phi.Adj (t, s) (t', s')

/-- Definitional unfolding of `Interaction.IsSwapSymmetric`. -/
lemma isSwapSymmetric_def :
    I.IsSwapSymmetric =
      ∀ s t s' t' : S, I.phi.Adj (s, t) (s', t') → I.phi.Adj (t, s) (t', s') :=
  rfl

/-- Characterization of `Interaction.IsSwapSymmetric`. -/
@[simp, grind =]
lemma isSwapSymmetric_iff :
    I.IsSwapSymmetric ↔
      ∀ s t s' t' : S, I.phi.Adj (s, t) (s', t') → I.phi.Adj (t, s) (t', s') :=
  Iff.rfl

/-- Closure of `I` under swapping the two sites `(s, t) ↦ (t, s)`. -/
def swapClosure : Interaction S where
  phi := { Adj u v := I.phi.Adj u v ∨ I.phi.Adj u.swap v.swap }
  symm _ _ h := h.elim (fun h1 ↦ Or.inl (I.symm h1)) (fun h2 ↦ Or.inr (I.symm h2))
  loopless _ h := h.elim (fun h1 ↦ I.loopless _ h1) (fun h2 ↦ I.loopless _ h2)

/-- Adjacency in `I.swapClosure`. -/
@[simp, grind =]
lemma swapClosure_adj (u v : S × S) :
    I.swapClosure.phi.Adj u v ↔ I.phi.Adj u v ∨ I.phi.Adj u.swap v.swap :=
  Iff.rfl

/-- `I.swapClosure` is always swap-symmetric. -/
theorem isSwapSymmetric_swapClosure : I.swapClosure.IsSwapSymmetric := by
  intro s t s' t' h
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

/-- If `I` is swap-symmetric, `I.swapClosure = I`. -/
theorem swapClosure_eq_self (h : I.IsSwapSymmetric) : I.swapClosure = I := by
  ext ⟨s, t⟩ ⟨s', t'⟩
  simp only [swapClosure_adj, Prod.swap_prod_mk]
  exact ⟨fun h0 ↦ h0.elim id (fun h1 ↦ h t s t' s' h1), Or.inl⟩

/-- An interaction `(S, φ)` is exchangeable when `(s, t)` and `(t, s)` lie in the same connected
component of `(S × S, φ)` for all `s, t : S` (`def:interaction`, `main.tex:229`). -/
def IsExchangeable : Prop :=
  ∀ s t : S, I.phi.toWCC (s, t) = I.phi.toWCC (t, s)

/-- Definitional unfolding of `Interaction.IsExchangeable`. -/
lemma isExchangeable_def :
    I.IsExchangeable = ∀ s t : S, I.phi.toWCC (s, t) = I.phi.toWCC (t, s) :=
  rfl

/-- Path characterization of `Interaction.IsExchangeable`. -/
@[simp, grind =]
theorem isExchangeable_iff :
    I.IsExchangeable ↔ ∀ s t : S, ReflTransGen I.phi.Adj (s, t) (t, s) := by
  simp only [IsExchangeable, I.toWCC_eq_iff_reflTransGen]

/-- Any exchangeable interaction has `I.swapClosure` exchangeable. -/
theorem IsExchangeable.swapClosure (h : I.IsExchangeable) : I.swapClosure.IsExchangeable := by
  rw [isExchangeable_iff] at h ⊢
  have hmono : ∀ u v : S × S, ReflTransGen I.phi.Adj u v →
      ReflTransGen I.swapClosure.phi.Adj u v := by
    intro u v huv
    induction huv with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (Or.inl hbc)
  intro s t
  exact hmono (s, t) (t, s) (h s t)

/-- Equivalences `e : S ≃ S'` transport interactions via `Equiv.prodCongr e e`. -/
def congr {S' : Type*} (e : S ≃ S') : Interaction S' where
  phi :=
    { Adj u v := I.phi.Adj (e.symm u.1, e.symm u.2) (e.symm v.1, e.symm v.2) }
  symm _ _ h := I.symm h
  loopless _ h := I.loopless _ h

/-- Adjacency in `I.congr e`. -/
@[simp, grind =]
lemma congr_adj {S' : Type*} (e : S ≃ S') (u v : S' × S') :
    (I.congr e).phi.Adj u v ↔ I.phi.Adj (e.symm u.1, e.symm u.2) (e.symm v.1, e.symm v.2) :=
  Iff.rfl

/-- `Interaction.IsExchangeable` is preserved by state-space bijections. -/
theorem congr_isExchangeable_iff {S' : Type*} (e : S ≃ S') :
    (I.congr e).IsExchangeable ↔ I.IsExchangeable := by
  simp only [isExchangeable_iff]
  have fwd : ∀ u v : S × S, ReflTransGen I.phi.Adj u v →
      ReflTransGen (I.congr e).phi.Adj (e u.1, e u.2) (e v.1, e v.2) := by
    intro u v huv
    induction huv with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      exact ih.tail (by simpa [congr_adj] using hbc)
  have bwd : ∀ u v : S' × S', ReflTransGen (I.congr e).phi.Adj u v →
      ReflTransGen I.phi.Adj (e.symm u.1, e.symm u.2) (e.symm v.1, e.symm v.2) := by
    intro u v huv
    induction huv with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      exact ih.tail hbc
  constructor
  · intro h s t
    have h1 := bwd (e s, e t) (e t, e s) (h (e s) (e t))
    simpa [e.symm_apply_apply] using h1
  · intro h s' t'
    have h1 := fwd (e.symm s', e.symm t') (e.symm t', e.symm s') (h (e.symm s') (e.symm t'))
    simpa [e.apply_symm_apply] using h1

end Basic

/-! ### 2. Conserved Quantities, Quotient Space, and Separability -/

section ConservedQuantities

variable {S : Type*} (I : Interaction S)

/-- A function `ξ : S → ℝ` is a conserved quantity for `(S, φ)` if
`ξ s + ξ t = ξ s' + ξ t'` whenever `((s, t), (s', t')) ∈ φ` (`def:conserved-quantity`). -/
def IsConserved (ξ : S → ℝ) : Prop :=
  ∀ s t s' t' : S, I.phi.Adj (s, t) (s', t') → ξ s + ξ t = ξ s' + ξ t'

/-- Definitional unfolding of `Interaction.IsConserved`. -/
lemma isConserved_def (ξ : S → ℝ) :
    I.IsConserved ξ =
      ∀ s t s' t' : S, I.phi.Adj (s, t) (s', t') → ξ s + ξ t = ξ s' + ξ t' :=
  rfl

/-- Characterization of `Interaction.IsConserved`. -/
@[grind =]
lemma isConserved_iff {ξ : S → ℝ} :
    I.IsConserved ξ ↔
      ∀ s t s' t' : S, I.phi.Adj (s, t) (s', t') → ξ s + ξ t = ξ s' + ξ t' :=
  Iff.rfl

/-- Constant functions are conserved quantities. -/
theorem isConserved_const (c : ℝ) : I.IsConserved (Function.const S c) := by
  intro _ _ _ _ _
  rfl

/-- `I.swapClosure` has the exact same conserved quantities as `I`. -/
@[simp, grind =]
theorem isConserved_swapClosure_iff {ξ : S → ℝ} :
    I.swapClosure.IsConserved ξ ↔ I.IsConserved ξ := by
  simp only [isConserved_iff, swapClosure_adj, Prod.swap_prod_mk]
  refine ⟨fun h s t s' t' hadj ↦ h s t s' t' (Or.inl hadj),
    fun h s t s' t' hadj ↦ hadj.elim (h s t s' t') (fun h2 ↦ ?_)⟩
  have h' := h t s t' s' h2
  linarith

/-- The `ℝ`-vector space `Map^φ(S, ℝ)` of conserved quantities (`def:conserved-quantity`). -/
def mapPhi : Submodule ℝ (S → ℝ) where
  carrier := {ξ : S → ℝ | I.IsConserved ξ}
  zero_mem' := fun _ _ _ _ _ ↦ by simp
  add_mem' {ξ₁ ξ₂} h₁ h₂ := fun s t s' t' hadj ↦ by
    have a1 := h₁ s t s' t' hadj
    have a2 := h₂ s t s' t' hadj
    simp only [Pi.add_apply]
    linarith
  smul_mem' c {ξ} h := fun s t s' t' hadj ↦ by
    have a := h s t s' t' hadj
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, a, mul_add]

/-- Membership in `I.mapPhi`. -/
@[simp, grind =]
lemma mem_mapPhi_iff {ξ : S → ℝ} : ξ ∈ I.mapPhi ↔ I.IsConserved ξ :=
  Iff.rfl

/-- `I.swapClosure.mapPhi = I.mapPhi`. -/
@[simp]
theorem mapPhi_swapClosure : I.swapClosure.mapPhi = I.mapPhi := by
  ext ξ
  rw [mem_mapPhi_iff, mem_mapPhi_iff, isConserved_swapClosure_iff]

/-- The subspace of constant functions `S → ℝ`. -/
def constSubmodule (S : Type*) : Submodule ℝ (S → ℝ) :=
  Submodule.span ℝ {Function.const S (1 : ℝ)}

/-- Every constant function belongs to `constSubmodule S`. -/
lemma const_mem_constSubmodule (c : ℝ) : Function.const S c ∈ constSubmodule S := by
  have h : Function.const S c = c • Function.const S (1 : ℝ) := by
    ext x
    simp
  rw [h]
  exact Submodule.smul_mem _ c (Submodule.subset_span rfl)

/-- Membership in `constSubmodule S`. -/
lemma mem_constSubmodule_iff {ξ : S → ℝ} :
    ξ ∈ constSubmodule S ↔ ∃ c : ℝ, ξ = Function.const S c := by
  rw [constSubmodule, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, by ext x; simpa using (congrFun hc x).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by subst hc; ext x; simp⟩⟩

/-- Constant functions lie inside `I.mapPhi`. -/
theorem constSubmodule_le_mapPhi : constSubmodule S ≤ I.mapPhi := by
  intro ξ hξ
  rcases mem_constSubmodule_iff.mp hξ with ⟨c, rfl⟩
  exact I.isConserved_const c

/-- The space `Consv^φ(S) = Map^φ(S, ℝ) / Constants` (`def:conserved-quantity`). -/
abbrev consvPhi : Type _ :=
  I.mapPhi ⧸ (constSubmodule S).comap I.mapPhi.subtype

/-- Evaluation difference `ξ ↦ ξ s - ξ t` descends to `I.consvPhi` (`main.tex:284`). -/
def consvDiff (s t : S) : I.consvPhi →ₗ[ℝ] ℝ :=
  Submodule.liftQ ((constSubmodule S).comap I.mapPhi.subtype)
    ((LinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s -
      LinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) t).comp I.mapPhi.subtype)
    (fun ⟨ξ, _⟩ hξ ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, mem_constSubmodule_iff] at hξ
      obtain ⟨c, hc⟩ := hξ
      have hc' : ξ = Function.const S c := hc
      change ξ s - ξ t = 0
      rw [hc']
      simp)

/-- Evaluation of `consvDiff` on quotient representatives. -/
@[simp, grind =]
lemma consvDiff_mk (s t : S) (ξ : I.mapPhi) :
    I.consvDiff s t (Submodule.Quotient.mk ξ) = (ξ : S → ℝ) s - (ξ : S → ℝ) t :=
  rfl

/-- Fixing a basepoint `s₀ : S`, `Consv^φ(S)` is linearly isomorphic to the subspace
`{ξ ∈ Map^φ(S, ℝ) | ξ s₀ = 0}` (`rem:basis`, `main.tex:274`). -/
noncomputable def consvBaseEquiv (s₀ : S) :
    I.consvPhi ≃ₗ[ℝ]
      (I.mapPhi ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s₀) :
        Submodule ℝ (S → ℝ)) :=
  let sub : I.mapPhi →ₗ[ℝ]
      (I.mapPhi ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s₀) :
        Submodule ℝ (S → ℝ)) :=
    { toFun := fun ξ ↦ ⟨(ξ : S → ℝ) - Function.const S ((ξ : S → ℝ) s₀),
        ⟨sub_mem ξ.2 (I.constSubmodule_le_mapPhi (const_mem_constSubmodule _)),
          by simp [LinearMap.mem_ker]⟩⟩
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext x
        simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply, Function.const_apply]
        ring
      map_smul' := fun c ξ ↦ by
        ext x
        simp only [SetLike.val_smul, Pi.smul_apply, Pi.sub_apply, Function.const_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
  LinearEquiv.ofBijective
    (Submodule.liftQ _ sub
      (fun ⟨ξ, _⟩ hc ↦ by
        rw [Submodule.mem_comap, Submodule.coe_subtype, mem_constSubmodule_iff] at hc
        obtain ⟨c, rfl⟩ := hc
        rw [LinearMap.mem_ker]
        ext x
        simp [sub]))
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
      intro ⟨ξ, _⟩ hker
      rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero] at hker
      have hc : (ξ : S → ℝ) = Function.const S ((ξ : S → ℝ) s₀) := sub_eq_zero.mp hker
      rw [Submodule.mem_comap, Submodule.coe_subtype, mem_constSubmodule_iff]
      exact ⟨(ξ : S → ℝ) s₀, hc⟩,
    fun ⟨f, hf₁, hf₂⟩ ↦ by
      refine ⟨Submodule.Quotient.mk ⟨f, hf₁⟩, Subtype.ext ?_⟩
      have hf0 : f s₀ = 0 := by simpa [LinearMap.mem_ker] using hf₂
      ext x
      simp [sub, hf0]⟩

/-- An interaction `(S, φ)` is separable if distinct states are separated by conserved quantities
(`def:separable`, `main.tex:278-281`). -/
def IsSeparable : Prop :=
  ∀ s t : S, (∀ ξ : I.mapPhi, (ξ : S → ℝ) s = (ξ : S → ℝ) t) → s = t

/-- Definitional unfolding of `Interaction.IsSeparable`. -/
lemma isSeparable_def :
    I.IsSeparable = ∀ s t : S, (∀ ξ : I.mapPhi, (ξ : S → ℝ) s = (ξ : S → ℝ) t) → s = t :=
  rfl

/-- Characterization of `Interaction.IsSeparable`. -/
lemma isSeparable_iff :
    I.IsSeparable ↔ ∀ s t : S, (∀ ξ : I.mapPhi, (ξ : S → ℝ) s = (ξ : S → ℝ) t) → s = t :=
  Iff.rfl

/-- Separability formulated on `I.consvPhi` (`main.tex:280, 284`). -/
theorem isSeparable_iff_consvPhi :
    I.IsSeparable ↔ ∀ s t : S, (∀ ξ : I.consvPhi, I.consvDiff s t ξ = 0) → s = t := by
  simp only [IsSeparable]
  constructor
  · intro h s t hq
    exact h s t fun ξ ↦ sub_eq_zero.mp (hq (Submodule.Quotient.mk ξ))
  · intro h s t hm
    refine h s t fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H ξ => exact sub_eq_zero.mpr (hm ξ)

/-- `I.swapClosure` is separable iff `I` is separable. -/
@[simp, grind =]
theorem isSeparable_swapClosure_iff : I.swapClosure.IsSeparable ↔ I.IsSeparable := by
  simp [IsSeparable]

/-- `Interaction.IsSeparable` is preserved by state-space bijections. -/
theorem congr_isSeparable_iff {S' : Type*} (e : S ≃ S') :
    (I.congr e).IsSeparable ↔ I.IsSeparable := by
  constructor
  · intro h s t hξ
    apply e.injective
    refine h (e s) (e t) fun η ↦ ?_
    have h1 : (fun x ↦ (η : S' → ℝ) (e x)) ∈ I.mapPhi := fun a b c d hab ↦ by
      have hab' : (I.congr e).phi.Adj (e a, e b) (e c, e d) := by simpa [congr_adj] using hab
      exact η.2 (e a) (e b) (e c) (e d) hab'
    exact hξ ⟨fun x ↦ (η : S' → ℝ) (e x), h1⟩
  · intro h s' t' hξ
    rw [← e.apply_symm_apply s', ← e.apply_symm_apply t']
    congr 1
    refine h (e.symm s') (e.symm t') fun η ↦ ?_
    have h1 : (fun x ↦ (η : S → ℝ) (e.symm x)) ∈ (I.congr e).mapPhi :=
      fun a b c d hab ↦ η.2 (e.symm a) (e.symm b) (e.symm c) (e.symm d) hab
    exact hξ ⟨fun x ↦ (η : S → ℝ) (e.symm x), h1⟩

end ConservedQuantities

end Interaction

/-! ### 3. Arc-List Encoding of Finite Interactions -/

section ArcListEncoding

/-- Decode a list of arc tuples `((s, t), (s', t'))` into a loopless symmetric interaction on
`Fin n`. Out-of-bounds indices and self-loops are ignored; edges are symmetrized. -/
def ofArcList (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Interaction (Fin n) where
  phi :=
    { Adj u v := u ≠ v ∧
        (((u.1.1, u.2.1), (v.1.1, v.2.1)) ∈ L ∨ ((v.1.1, v.2.1), (u.1.1, u.2.1)) ∈ L) }
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

/-- Adjacency characterization for `ofArcList n L`. -/
@[simp, grind =]
lemma ofArcList_adj (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (u v : Fin n × Fin n) :
    (ofArcList n L).phi.Adj u v ↔
      u ≠ v ∧ (((u.1.1, u.2.1), (v.1.1, v.2.1)) ∈ L ∨ ((v.1.1, v.2.1), (u.1.1, u.2.1)) ∈ L) :=
  Iff.rfl

/-- Every interaction on `Fin n` is realized by `ofArcList n L` for a finite list `L`. -/
theorem exists_ofArcList_eq {n : ℕ} (I : Interaction (Fin n)) :
    ∃ L : List ((ℕ × ℕ) × (ℕ × ℕ)), ofArcList n L = I := by
  classical
  let allPairs := (List.finRange n).product (List.finRange n)
  let edgeList := (allPairs.product allPairs).filter fun p ↦ decide (I.phi.Adj p.1 p.2)
  refine ⟨edgeList.map fun p ↦ ((p.1.1.1, p.1.2.1), (p.2.1.1, p.2.2.1)), ?_⟩
  ext u v
  simp only [ofArcList_adj, List.mem_map]
  constructor
  · rintro ⟨_, (⟨p, hp, hpeq⟩ | ⟨p, hp, hpeq⟩)⟩
    · simp only [edgeList, List.mem_filter, decide_eq_true_eq] at hp
      have hpu := congrArg Prod.fst hpeq
      have hpv := congrArg Prod.snd hpeq
      have hp1 : p.1 = u := Prod.ext (Fin.ext (congrArg Prod.fst hpu))
        (Fin.ext (congrArg Prod.snd hpu))
      have hp2 : p.2 = v := Prod.ext (Fin.ext (congrArg Prod.fst hpv))
        (Fin.ext (congrArg Prod.snd hpv))
      simpa [← hp1, ← hp2] using hp.2
    · simp only [edgeList, List.mem_filter, decide_eq_true_eq] at hp
      have hpu := congrArg Prod.fst hpeq
      have hpv := congrArg Prod.snd hpeq
      have hp1 : p.1 = v := Prod.ext (Fin.ext (congrArg Prod.fst hpu))
        (Fin.ext (congrArg Prod.snd hpu))
      have hp2 : p.2 = u := Prod.ext (Fin.ext (congrArg Prod.fst hpv))
        (Fin.ext (congrArg Prod.snd hpv))
      exact I.symm (by simpa [← hp1, ← hp2] using hp.2)
  · intro hadj
    rcases u with ⟨u1, u2⟩
    rcases v with ⟨v1, v2⟩
    refine ⟨I.ne_of_adj hadj, Or.inl ⟨((u1, u2), (v1, v2)), ?_, rfl⟩⟩
    simp [edgeList, allPairs, hadj]

end ArcListEncoding

end Papers.arxiv_2410_11292
