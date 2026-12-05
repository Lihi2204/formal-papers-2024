module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Won Cho, Victoria Gould, Nik Ruškuc,
   Dandan Yang, "Graph products of residually finite monoids are residually finite",
   arXiv:2403.13614, https://arxiv.org/abs/2403.13614, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.07.057. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.SemigroupGraphProduct
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Papers.arxiv_2403_13614.FiniteCase
public import Papers.arxiv_2403_13614.Prelims

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets

/-!
# Residual Finiteness of Graph Products of Monoids and Semigroups

This module formalizes Section 1 and Section 5 of Cho, Gould, Ruškuc, and Yang (`arXiv:2403.13614`):
the main theorem that a graph product of monoids is residually finite if and only if every vertex
monoid is residually finite, its corollaries for free products and restricted direct products of
monoids, the corresponding theorem for graph products of semigroups and Golubov's corollary for
free products of semigroups, and concrete intended-domain instantiations on non-abelian graph
products of infinite residually finite monoids, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_13614.isResiduallyFinite_monoidGraphProduct_iff`.
- `Papers.arxiv_2403_13614.isResiduallyFinite_monoidCoprodI_iff`,
  `Papers.arxiv_2403_13614.isResiduallyFinite_restrictedProd_iff`,
  `Papers.arxiv_2403_13614.isResiduallyFinite_pi_monoid_iff`.
- `Papers.arxiv_2403_13614.isResiduallyFinite_semigroupGraphProduct_iff`,
  `Papers.arxiv_2403_13614.isResiduallyFinite_semigroupCoprodI_iff`.
- `Papers.arxiv_2403_13614.exists_nontrivial_noncomm_residuallyFinite_monoidGraphProduct`.

## Source correspondence

- `main.tex`, Section 1 & Section 5 (`The main results`,
  Theorem 5.1 – Corollary 5.5):
  - Section 1 unnumbered Theorem & `\label{thm:main}`:
    `isResiduallyFinite_monoidGraphProduct_iff`.
  - Section 5 Corollary (free and restricted direct products of monoids):
    `isResiduallyFinite_monoidCoprodI_iff`, `isResiduallyFinite_restrictedProd_iff`,
    `isResiduallyFinite_pi_monoid_iff`.
  - `\label{defn:graphprodsemigroups}`: `SimpleGraph.SemigroupGraphProduct`.
  - `\label{cor:semigroups}`: `isResiduallyFinite_semigroupGraphProduct_iff`.
  - Section 5 Corollary (Golubov): `isResiduallyFinite_semigroupCoprodI_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13614

open SimpleGraph SimpleGraph.MonoidGraphProduct

section Helpers

private lemma monoid_exists_finite_monoidHom_ne {M : Type*} [Monoid M]
    (hM : Semigroup.IsResiduallyFinite M) {a b : M} (hab : a ≠ b) :
    ∃ (N : Type) (_ : Monoid N) (_ : Finite N) (ψ : M →* N), ψ a ≠ ψ b := by
  obtain ⟨P, instSem, instFin, φ, hφ⟩ :=
    Semigroup.isResiduallyFinite_iff_exists_hom.mp hM a b hab
  let _ : Semigroup P := instSem
  let _ : Finite P := instFin
  let S : Set P := Set.range φ
  let instMonS : Monoid S :=
    { mul := fun x y ↦ ⟨x.1 * y.1, by
        obtain ⟨mx, hmx⟩ := x.2
        obtain ⟨my, hmy⟩ := y.2
        exact ⟨mx * my, by rw [← hmx, ← hmy, ← map_mul φ]⟩⟩
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
      one := ⟨φ 1, ⟨1, rfl⟩⟩
      one_mul := fun x ↦ Subtype.ext <| by
        obtain ⟨mx, hmx⟩ := x.2
        change (φ 1) * x.1 = x.1
        rw [← hmx, ← map_mul φ, one_mul]
      mul_one := fun x ↦ Subtype.ext <| by
        obtain ⟨mx, hmx⟩ := x.2
        change x.1 * (φ 1) = x.1
        rw [← hmx, ← map_mul φ, mul_one] }
  let ψ : M →* S :=
    { toFun := fun m ↦ ⟨φ m, ⟨m, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun s t ↦ Subtype.ext (map_mul φ s t) }
  refine ⟨S, instMonS, inferInstance, ψ, fun heq ↦ hφ (congrArg Subtype.val heq)⟩

private lemma monoid_exists_finite_monoidHom_injOn.{u} {M : Type u} [Monoid M]
    (hM : Semigroup.IsResiduallyFinite M) (S : Finset M) :
    ∃ (N : Type u) (_ : Monoid N) (_ : Finite N) (ψ : M →* N), Set.InjOn ψ (S : Set M) := by
  classical
  let pairs : Finset (M × M) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
  have hex : ∀ p : pairs, ∃ (N : Type) (_ : Monoid N) (_ : Finite N) (ψ : M →* N),
      ψ p.1.1 ≠ ψ p.1.2 := fun p ↦
    monoid_exists_finite_monoidHom_ne hM (Finset.mem_filter.mp p.2).2
  let N : pairs → Type := fun p ↦ Classical.choose (hex p)
  let _ : ∀ p : pairs, Monoid (N p) := fun p ↦ Classical.choose (Classical.choose_spec (hex p))
  let _ : ∀ p : pairs, Finite (N p) := fun p ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex p)))
  let ψ : ∀ p : pairs, M →* N p := fun p ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex p))))
  have hψ : ∀ p : pairs, ψ p p.1.1 ≠ ψ p p.1.2 := fun p ↦
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex p))))
  refine ⟨∀ p : pairs, N p, inferInstance, inferInstance, MonoidHom.pi ψ, ?_⟩
  intro x hx y hy heq
  by_contra hxy
  have hp : (x, y) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩, hxy⟩
  let p0 : pairs := ⟨(x, y), hp⟩
  exact hψ p0 (congrFun heq p0)

private lemma isReducedWord_of_map_fst_eq' {V : Type*} {Γ : SimpleGraph V}
    {M₁ M₂ : V → Type*} [∀ v, One (M₁ v)] [∀ v, One (M₂ v)]
    {W₁ : List (Syllable M₁)} {W₂ : List (Syllable M₂)}
    (hmap : W₁.map Sigma.fst = W₂.map Sigma.fst) (hred : IsReducedWord Γ W₁) :
    IsReducedWord Γ W₂ := by
  have hlen : W₁.length = W₂.length := by
    have h1 := congrArg List.length hmap
    simpa only [List.length_map] using h1
  have hfst_eq : ∀ (m : ℕ) (hm₁ : m < W₁.length) (hm₂ : m < W₂.length),
      (W₁[m]'hm₁).1 = (W₂[m]'hm₂).1 := by
    intro m hm₁ hm₂
    have hopt := congrArg (fun l : List V ↦ l[m]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hm₁,
      List.getElem?_eq_getElem hm₂] at hopt
    exact Option.some.inj hopt
  intro i j hij hv
  have hi₁ : i.1 < W₁.length := by rw [hlen]; exact i.2
  have hj₁ : j.1 < W₁.length := by rw [hlen]; exact j.2
  have hv₁ : (W₁[i.1]'hi₁).1 = (W₁[j.1]'hj₁).1 :=
    (hfst_eq i.1 hi₁ i.2).trans (hv.trans (hfst_eq j.1 hj₁ j.2).symm)
  obtain ⟨k, hik, hkj, hnotadj⟩ := hred ⟨i.1, hi₁⟩ ⟨j.1, hj₁⟩ hij hv₁
  have hk₂ : k.1 < W₂.length := by rw [← hlen]; exact k.2
  refine ⟨⟨k.1, hk₂⟩, hik, hkj, ?_⟩
  change ¬ Γ.Adj (W₂[i.1]).1 (W₂[k.1]'hk₂).1
  rw [← hfst_eq i.1 hi₁ i.2, ← hfst_eq k.1 k.2 hk₂]
  exact hnotadj

private noncomputable def mapSyllables {V : Type*} {M M' : V → Type*}
    [∀ v, Monoid (M v)] [∀ v, Monoid (M' v)]
    (θ : ∀ v, M v →* M' v) (S : ∀ v, Finset (M v))
    (hS_one : ∀ v, (1 : M v) ∈ S v)
    (hinj : ∀ v, Set.InjOn (θ v) (S v : Set (M v))) :
    ∀ (W : List (Syllable M)), (∀ s ∈ W, s.2.1 ∈ S s.1) → List (Syllable M')
  | [], _ => []
  | s :: W, hW =>
    have hs : s.2.1 ∈ S s.1 := hW s List.mem_cons_self
    have hne1 : θ s.1 s.2.1 ≠ 1 := fun h1 ↦
      s.2.2 (hinj s.1 (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr (hS_one s.1))
        (h1.trans (map_one _).symm))
    ⟨s.1, ⟨θ s.1 s.2.1, hne1⟩⟩ ::
      mapSyllables θ S hS_one hinj W (fun t ht ↦ hW t (List.mem_cons_of_mem s ht))

private lemma mapSyllables_map_fst {V : Type*} {M M' : V → Type*}
    [∀ v, Monoid (M v)] [∀ v, Monoid (M' v)]
    (θ : ∀ v, M v →* M' v) (S : ∀ v, Finset (M v))
    (hS_one : ∀ v, (1 : M v) ∈ S v)
    (hinj : ∀ v, Set.InjOn (θ v) (S v : Set (M v)))
    (W : List (Syllable M)) (hW : ∀ s ∈ W, s.2.1 ∈ S s.1) :
    (mapSyllables θ S hS_one hinj W hW).map Sigma.fst = W.map Sigma.fst := by
  induction W with
  | nil => rfl
  | cons s W ih => simp [mapSyllables, ih]

private lemma evalWord_mapSyllables {V : Type*} {Γ : SimpleGraph V}
    {M M' : V → Type*} [∀ v, Monoid (M v)] [∀ v, Monoid (M' v)]
    (θ : ∀ v, M v →* M' v) (S : ∀ v, Finset (M v))
    (hS_one : ∀ v, (1 : M v) ∈ S v)
    (hinj : ∀ v, Set.InjOn (θ v) (S v : Set (M v)))
    (W : List (Syllable M)) (hW : ∀ s ∈ W, s.2.1 ∈ S s.1) :
    evalWord Γ (mapSyllables θ S hS_one hinj W hW) =
      MonoidGraphProduct.map θ (evalWord Γ W) := by
  induction W with
  | nil => simp [mapSyllables]
  | cons s W ih =>
    simp [mapSyllables, evalWord_cons, map_of, ih]

private lemma mapSyllables_injective {V : Type*} {M M' : V → Type*}
    [∀ v, Monoid (M v)] [∀ v, Monoid (M' v)]
    (θ : ∀ v, M v →* M' v) (S : ∀ v, Finset (M v))
    (hS_one : ∀ v, (1 : M v) ∈ S v)
    (hinj : ∀ v, Set.InjOn (θ v) (S v : Set (M v)))
    {W₁ W₂ : List (Syllable M)} (hW₁ : ∀ s ∈ W₁, s.2.1 ∈ S s.1) (hW₂ : ∀ s ∈ W₂, s.2.1 ∈ S s.1)
    (heq : mapSyllables θ S hS_one hinj W₁ hW₁ = mapSyllables θ S hS_one hinj W₂ hW₂) :
    W₁ = W₂ := by
  induction W₁ generalizing W₂ with
  | nil =>
    cases W₂ with
    | nil => rfl
    | cons _ _ => simp [mapSyllables] at heq
  | cons s₁ W₁ ih =>
    cases W₂ with
    | nil => simp [mapSyllables] at heq
    | cons s₂ W₂ =>
      simp only [mapSyllables, List.cons.injEq] at heq
      obtain ⟨hs_eq, htail_eq⟩ := heq
      have hv_eq : s₁.1 = s₂.1 := congrArg (Sigma.fst : Syllable M' → V) hs_eq
      rcases s₁ with ⟨v₁, ⟨x₁, hx₁⟩⟩
      rcases s₂ with ⟨v₂, ⟨x₂, hx₂⟩⟩
      dsimp only at hv_eq
      subst hv_eq
      have hval_eq : θ v₁ x₁ = θ v₁ x₂ :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hs_eq).2)
      have hx_eq : x₁ = x₂ :=
        hinj v₁ (Finset.mem_coe.mpr (hW₁ _ List.mem_cons_self))
          (Finset.mem_coe.mpr (hW₂ _ List.mem_cons_self)) hval_eq
      subst hx_eq
      rw [ih _ _ htail_eq]

private lemma shuffleStep_of_mapSyllables {V : Type*} {Γ : SimpleGraph V}
    {M M' : V → Type*} [∀ v, Monoid (M v)] [∀ v, Monoid (M' v)]
    (θ : ∀ v, M v →* M' v) (S : ∀ v, Finset (M v))
    (hS_one : ∀ v, (1 : M v) ∈ S v)
    (hinj : ∀ v, Set.InjOn (θ v) (S v : Set (M v)))
    {W : List (Syllable M)} (hW : ∀ s ∈ W, s.2.1 ∈ S s.1)
    {B' : List (Syllable M')} (hstep : ShuffleStep Γ (mapSyllables θ S hS_one hinj W hW) B') :
    ∃ (W' : List (Syllable M)) (hW' : ∀ s ∈ W', s.2.1 ∈ S s.1),
      ShuffleStep Γ W W' ∧ mapSyllables θ S hS_one hinj W' hW' = B' := by
  generalize hA' : mapSyllables θ S hS_one hinj W hW = A' at hstep
  induction hstep generalizing W with
  | swap pre suf s' t' hadj =>
    have hlen : W.length = (pre ++ s' :: t' :: suf).length := by
      have h1 := congrArg (fun l : List (Syllable M') ↦ (l.map Sigma.fst).length) hA'
      rw [mapSyllables_map_fst] at h1
      simpa only [List.length_map] using h1
    have hsplit : pre.length + 2 ≤ W.length := by simp [hlen]
    let L := W.take pre.length
    let R := W.drop (pre.length + 2)
    have hL_len : L.length = pre.length := List.length_take_of_le (by omega)
    have hW_eq : W = L ++ W[pre.length] :: W[pre.length + 1] :: R := by
      have h1 : W = W.take pre.length ++ W.drop pre.length := (List.take_append_drop _ W).symm
      have h2 : W.drop pre.length = W[pre.length] :: W.drop (pre.length + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have h3 : W.drop (pre.length + 1) = W[pre.length + 1] :: W.drop (pre.length + 2) :=
        List.drop_eq_getElem_cons (by omega)
      conv_lhs => rw [h1, h2, h3]
    set s := W[pre.length]
    set t := W[pre.length + 1]
    have hfst_eq : (mapSyllables θ S hS_one hinj W hW).map Sigma.fst =
        (pre ++ s' :: t' :: suf).map Sigma.fst := congrArg (List.map Sigma.fst) hA'
    rw [mapSyllables_map_fst, hW_eq] at hfst_eq
    simp only [List.map_append, List.map_cons] at hfst_eq
    have hL_fst : L.map Sigma.fst = pre.map Sigma.fst :=
      List.append_inj_left hfst_eq (by simp [hL_len])
    have htail_fst := List.append_inj_right hfst_eq (by simp [hL_len])
    simp only [List.cons.injEq] at htail_fst
    have hadj_st : Γ.Adj s.1 t.1 := by
      rw [htail_fst.1, htail_fst.2.1]; exact hadj
    let W' := L ++ t :: s :: R
    have hW'_mem : ∀ u ∈ W', u.2.1 ∈ S u.1 := fun u hu ↦
      hW u (hW_eq ▸ by
        simp only [W', List.mem_append, List.mem_cons] at hu ⊢
        rcases hu with h1 | rfl | rfl | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr h2)))
    refine ⟨W', hW'_mem, hW_eq ▸ ShuffleStep.swap L R s t hadj_st, ?_⟩
    have hL_S : ∀ u ∈ L, u.2.1 ∈ S u.1 := fun u hu ↦
      hW u (hW_eq ▸ List.mem_append_left _ hu)
    have hs_S : s.2.1 ∈ S s.1 := hW s (hW_eq ▸ List.mem_append_right _ List.mem_cons_self)
    have ht_S : t.2.1 ∈ S t.1 :=
      hW t (hW_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem s List.mem_cons_self))
    have hR_S : ∀ u ∈ R, u.2.1 ∈ S u.1 := fun u hu ↦
      hW u (hW_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem s (List.mem_cons_of_mem t hu)))
    have hmap_decomp : ∀ (A B : List (Syllable M)) (hAB : ∀ u ∈ A ++ B, u.2.1 ∈ S u.1),
        mapSyllables θ S hS_one hinj (A ++ B) hAB =
          mapSyllables θ S hS_one hinj A (fun u hu ↦ hAB u (List.mem_append_left _ hu)) ++
          mapSyllables θ S hS_one hinj B (fun u hu ↦ hAB u (List.mem_append_right _ hu)) := by
      intro A B hAB
      induction A with
      | nil => rfl
      | cons a A ihA => simp [mapSyllables, ihA]
    have hmap_congr : ∀ {U₁ U₂ : List (Syllable M)}
        (hU₁ : ∀ u ∈ U₁, u.2.1 ∈ S u.1) (hU₂ : ∀ u ∈ U₂, u.2.1 ∈ S u.1),
        U₁ = U₂ → mapSyllables θ S hS_one hinj U₁ hU₁ = mapSyllables θ S hS_one hinj U₂ hU₂ := by
      rintro U _ _ _ rfl; rfl
    have hA'_split :
        mapSyllables θ S hS_one hinj (L ++ s :: t :: R) (fun u hu ↦ hW u (hW_eq ▸ hu)) =
          pre ++ s' :: t' :: suf :=
      (hmap_congr _ hW hW_eq.symm).trans hA'
    rw [hmap_decomp L (s :: t :: R)] at hA'_split
    rw [mapSyllables, mapSyllables] at hA'_split
    have hL'_len : (mapSyllables θ S hS_one hinj L hL_S).length = pre.length := by
      have h1 := congrArg List.length (mapSyllables_map_fst θ S hS_one hinj L hL_S)
      simpa only [List.length_map, hL_len] using h1
    have hpre_eq : mapSyllables θ S hS_one hinj L hL_S = pre :=
      List.append_inj_left hA'_split hL'_len
    have hrest_eq := List.append_inj_right hA'_split hL'_len
    simp only [List.cons.injEq] at hrest_eq
    rw [hmap_decomp L (t :: s :: R)]
    rw [mapSyllables, mapSyllables]
    simp only [hpre_eq, hrest_eq.1, hrest_eq.2.1, hrest_eq.2.2]

private lemma shuffleEquiv_of_mapSyllables {V : Type*} {Γ : SimpleGraph V}
    {M M' : V → Type*} [∀ v, Monoid (M v)] [∀ v, Monoid (M' v)]
    (θ : ∀ v, M v →* M' v) (S : ∀ v, Finset (M v))
    (hS_one : ∀ v, (1 : M v) ∈ S v)
    (hinj : ∀ v, Set.InjOn (θ v) (S v : Set (M v)))
    {W₁ W₂ : List (Syllable M)} (hW₁ : ∀ s ∈ W₁, s.2.1 ∈ S s.1) (hW₂ : ∀ s ∈ W₂, s.2.1 ∈ S s.1)
    (hsh : ShuffleEquiv Γ (mapSyllables θ S hS_one hinj W₁ hW₁)
      (mapSyllables θ S hS_one hinj W₂ hW₂)) :
    ShuffleEquiv Γ W₁ W₂ := by
  rw [shuffleEquiv_iff_reflTransGen] at hsh
  suffices h : ∀ B' : List (Syllable M'),
      Relation.ReflTransGen (ShuffleStep Γ) (mapSyllables θ S hS_one hinj W₁ hW₁) B' →
      ∃ (W' : List (Syllable M)) (hW' : ∀ s ∈ W', s.2.1 ∈ S s.1),
        ShuffleEquiv Γ W₁ W' ∧ mapSyllables θ S hS_one hinj W' hW' = B' by
    obtain ⟨W', hW', hsh', heq'⟩ := h _ hsh
    exact (mapSyllables_injective θ S hS_one hinj hW' hW₂ heq') ▸ hsh'
  intro B' hrt
  induction hrt with
  | refl => exact ⟨W₁, hW₁, ShuffleEquiv.refl W₁, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨W', hW', hsh', rfl⟩ := ih
    obtain ⟨W'', hW'', hstep', rfl⟩ := shuffleStep_of_mapSyllables θ S hS_one hinj hW' hstep
    exact ⟨W'', hW'', hsh'.trans (ShuffleEquiv.of_step hstep'), rfl⟩

end Helpers

section MainTheorems

variable {V : Type*} {Γ : SimpleGraph V} {M : V → Type*} [∀ v, Monoid (M v)]

/-- A graph product of monoids `MonoidGraphProduct Γ M` is residually finite if and only if
each vertex monoid `M v` is residually finite. -/
theorem isResiduallyFinite_monoidGraphProduct_iff :
    Semigroup.IsResiduallyFinite (MonoidGraphProduct Γ M) ↔
      ∀ v : V, Semigroup.IsResiduallyFinite (M v) := by
  refine ⟨fun hGP v ↦
    hGP.of_injective (MonoidGraphProduct.of Γ M v).toMulHom
      (MonoidGraphProduct.of_injective Γ M v), fun hM ↦ ?_⟩
  classical
  rw [Semigroup.isResiduallyFinite_iff_exists_hom]
  intro g₁ g₂ hne
  obtain ⟨W₁, hW₁_red, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g₁
  obtain ⟨W₂, hW₂_red, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g₂
  let V' : Finset V := wordSupport W₁ ∪ wordSupport W₂
  let S : ∀ v : V, Finset (M v) := fun v ↦
    insert 1 ((W₁.filterMap fun s ↦ if h : s.1 = v then some (h ▸ s.2.1) else none).toFinset ∪
      (W₂.filterMap fun s ↦ if h : s.1 = v then some (h ▸ s.2.1) else none).toFinset)
  have hS_one : ∀ v : V, (1 : M v) ∈ S v := fun v ↦ Finset.mem_insert_self 1 _
  have hW₁_S : ∀ s ∈ W₁, s.2.1 ∈ S s.1 := fun s hs ↦ by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨s, hs, by simp⟩
  have hW₂_S : ∀ s ∈ W₂, s.2.1 ∈ S s.1 := fun s hs ↦ by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨s, hs, by simp⟩
  have hex_hom : ∀ v : V, ∃ (N : Type _) (_ : Monoid N) (_ : Finite N) (ψ : M v →* N),
      Set.InjOn ψ (S v : Set (M v)) := fun v ↦
    monoid_exists_finite_monoidHom_injOn (hM v) (S v)
  let M' : V → Type _ := fun v ↦ Classical.choose (hex_hom v)
  let _ : ∀ v : V, Monoid (M' v) := fun v ↦ Classical.choose (Classical.choose_spec (hex_hom v))
  let _ : ∀ v : V, Finite (M' v) := fun v ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_hom v)))
  let θ : ∀ v : V, M v →* M' v := fun v ↦
    Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_hom v))))
  have hinj : ∀ v : V, Set.InjOn (θ v) (S v : Set (M v)) := fun v ↦
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_hom v))))
  let W₁' := mapSyllables θ S hS_one hinj W₁ hW₁_S
  let W₂' := mapSyllables θ S hS_one hinj W₂ hW₂_S
  have hW₁'_red : IsReducedWord Γ W₁' :=
    isReducedWord_of_map_fst_eq' (mapSyllables_map_fst θ S hS_one hinj W₁ hW₁_S).symm hW₁_red
  have hW₂'_red : IsReducedWord Γ W₂' :=
    isReducedWord_of_map_fst_eq' (mapSyllables_map_fst θ S hS_one hinj W₂ hW₂_S).symm hW₂_red
  have hmap_ne : MonoidGraphProduct.map θ (evalWord Γ W₁) ≠
      MonoidGraphProduct.map θ (evalWord Γ W₂) := by
    intro heq
    rw [← evalWord_mapSyllables θ S hS_one hinj W₁ hW₁_S,
      ← evalWord_mapSyllables θ S hS_one hinj W₂ hW₂_S,
      evalWord_eq_evalWord_iff hW₁'_red hW₂'_red] at heq
    have hsh := shuffleEquiv_of_mapSyllables θ S hS_one hinj hW₁_S hW₂_S heq
    exact hne hsh.evalWord_eq
  let U : Set V := (V' : Set V)
  let _ : Finite U := V'.finite_toSet
  let Γ' : SimpleGraph U := SimpleGraph.induce U Γ
  let M'' : U → Type _ := fun u ↦ M' u.1
  have hret_ne : retractHom Γ M' U (MonoidGraphProduct.map θ (evalWord Γ W₁)) ≠
      retractHom Γ M' U (MonoidGraphProduct.map θ (evalWord Γ W₂)) := by
    intro heq
    have h1 : induceHom Γ M' U (retractHom Γ M' U (MonoidGraphProduct.map θ (evalWord Γ W₁))) =
        MonoidGraphProduct.map θ (evalWord Γ W₁) := by
      rw [← evalWord_mapSyllables θ S hS_one hinj W₁ hW₁_S]
      refine induceHom_retractHom_eq_self_of_support_subset ?_
      rw [support_evalWord_of_isReducedWord hW₁'_red]
      intro v hv
      obtain ⟨s, hs, rfl⟩ := mem_wordSupport_iff.mp hv
      have hv_orig : s.1 ∈ wordSupport W₁ := by
        have hmem_fst : s.1 ∈ W₁.map Sigma.fst := by
          rw [← mapSyllables_map_fst θ S hS_one hinj W₁ hW₁_S]
          exact List.mem_map_of_mem hs
        obtain ⟨t, ht, htv⟩ := List.mem_map.mp hmem_fst
        exact mem_wordSupport_iff.mpr ⟨t, ht, htv⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ hv_orig)
    have h2 : induceHom Γ M' U (retractHom Γ M' U (MonoidGraphProduct.map θ (evalWord Γ W₂))) =
        MonoidGraphProduct.map θ (evalWord Γ W₂) := by
      rw [← evalWord_mapSyllables θ S hS_one hinj W₂ hW₂_S]
      refine induceHom_retractHom_eq_self_of_support_subset ?_
      rw [support_evalWord_of_isReducedWord hW₂'_red]
      intro v hv
      obtain ⟨s, hs, rfl⟩ := mem_wordSupport_iff.mp hv
      have hv_orig : s.1 ∈ wordSupport W₂ := by
        have hmem_fst : s.1 ∈ W₂.map Sigma.fst := by
          rw [← mapSyllables_map_fst θ S hS_one hinj W₂ hW₂_S]
          exact List.mem_map_of_mem hs
        obtain ⟨t, ht, htv⟩ := List.mem_map.mp hmem_fst
        exact mem_wordSupport_iff.mpr ⟨t, ht, htv⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ hv_orig)
    exact hmap_ne (h1.symm.trans ((congrArg (induceHom Γ M' U) heq).trans h2))
  have hfin_GP : Semigroup.IsResiduallyFinite (MonoidGraphProduct Γ' M'') :=
    isResiduallyFinite_monoidGraphProduct_of_finite Γ' M''
  obtain ⟨Q, instSemQ, instFinQ, ψ, hψ⟩ :=
    Semigroup.isResiduallyFinite_iff_exists_hom.mp hfin_GP _ _ hret_ne
  exact ⟨Q, instSemQ, instFinQ,
    ψ.comp ((retractHom Γ M' U).comp (MonoidGraphProduct.map θ)).toMulHom, hψ⟩

/-- An indexed free product of monoids `Monoid.CoprodI M` is residually finite if and only if each
vertex monoid `M v` is residually finite. -/
theorem isResiduallyFinite_monoidCoprodI_iff :
    Semigroup.IsResiduallyFinite (Monoid.CoprodI M) ↔
      ∀ v : V, Semigroup.IsResiduallyFinite (M v) := by
  rw [← Semigroup.isResiduallyFinite_congr (botEquivCoprodI M),
    isResiduallyFinite_monoidGraphProduct_iff]

/-- The restricted direct product `RestrictedProd M` of a family of monoids is residually finite if
and only if each vertex monoid `M v` is residually finite. -/
theorem isResiduallyFinite_restrictedProd_iff :
    Semigroup.IsResiduallyFinite (RestrictedProd M) ↔
      ∀ v : V, Semigroup.IsResiduallyFinite (M v) := by
  rw [← Semigroup.isResiduallyFinite_congr (topEquivRestrictedProd M),
    isResiduallyFinite_monoidGraphProduct_iff]

/-- For a finite index type `V`, the direct product `∀ v, M v` is residually finite if and only if
each `M v` is residually finite. -/
theorem isResiduallyFinite_pi_monoid_iff [Finite V] :
    Semigroup.IsResiduallyFinite (∀ v : V, M v) ↔
      ∀ v : V, Semigroup.IsResiduallyFinite (M v) := by
  rw [← Semigroup.isResiduallyFinite_congr (topEquivPi M),
    isResiduallyFinite_monoidGraphProduct_iff]

/-- A graph product of semigroups `SemigroupGraphProduct Γ S` is residually finite if and only if
each vertex semigroup `S v` is residually finite. -/
theorem isResiduallyFinite_semigroupGraphProduct_iff {S : V → Type*} [∀ v, Semigroup (S v)] :
    Semigroup.IsResiduallyFinite (SemigroupGraphProduct Γ S) ↔
      ∀ v : V, Semigroup.IsResiduallyFinite (S v) := by
  refine ⟨fun hGP v ↦
    hGP.of_injective (SemigroupGraphProduct.of Γ S v)
      (SemigroupGraphProduct.of_injective Γ S v), fun hS ↦ ?_⟩
  have hWithOne : ∀ v : V, Semigroup.IsResiduallyFinite (WithOne (S v)) := fun v ↦
    Semigroup.isResiduallyFinite_withOne_iff.mpr (hS v)
  have hMonGP : Semigroup.IsResiduallyFinite (MonoidGraphProduct Γ (fun v ↦ WithOne (S v))) :=
    isResiduallyFinite_monoidGraphProduct_iff.mpr hWithOne
  exact hMonGP.of_injective (SemigroupGraphProduct.toWithOne Γ S)
    (SemigroupGraphProduct.toWithOne_injective Γ S)

/-- An indexed free product of semigroups `Semigroup.CoprodI S` is residually finite if and only if
all vertex semigroups `S v` are residually finite. -/
theorem isResiduallyFinite_semigroupCoprodI_iff {S : V → Type*} [∀ v, Semigroup (S v)] :
    Semigroup.IsResiduallyFinite (Semigroup.CoprodI S) ↔
      ∀ v : V, Semigroup.IsResiduallyFinite (S v) := by
  rw [← Semigroup.isResiduallyFinite_congr (SemigroupGraphProduct.botEquivCoprodI S),
    isResiduallyFinite_semigroupGraphProduct_iff]

end MainTheorems

section IntendedDomainWitnesses

/-- The path graph `P₃` on `Fin 3` with edges `0 — 1` and `1 — 2`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun {i j} h ↦ by
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> simp [hi, hj]⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Vertex monoid assignment on `Fin 3` placing infinite free monoids at each vertex. -/
abbrev path3VertexMonoids : Fin 3 → Type
  | 0 => FreeMonoid Bool
  | 1 => FreeMonoid Unit
  | 2 => FreeMonoid Bool

instance instMonoidPath3VertexMonoids (v : Fin 3) : Monoid (path3VertexMonoids v) := by
  rcases v with ⟨_ | _ | _ | k, hk⟩
  · infer_instance
  · infer_instance
  · infer_instance
  · omega

private lemma finite_bounded_list {α : Type} [Finite α] (n : ℕ) :
    Finite {l : List α // l.length < n} := by
  let encode : {l : List α // l.length < n} → Fin n × (Fin n → Option α) :=
    fun l ↦ (⟨l.1.length, l.2⟩, fun i ↦ l.1[i.1]?)
  refine Finite.of_injective encode fun l₁ l₂ heq ↦ ?_
  have hlen : l₁.1.length = l₂.1.length := congrArg Fin.val (Prod.mk.inj heq).1
  refine Subtype.ext (List.ext_getElem? fun i ↦ ?_)
  by_cases hi : i < l₁.1.length
  · exact congrFun (Prod.mk.inj heq).2 ⟨i, lt_trans hi l₁.2⟩
  · rw [List.getElem?_eq_none (Nat.not_lt.mp hi),
      List.getElem?_eq_none (hlen ▸ Nat.not_lt.mp hi)]

private lemma isResiduallyFinite_freeMonoid {α : Type} [Finite α] :
    Semigroup.IsResiduallyFinite (FreeMonoid α) := by
  classical
  rw [Semigroup.isResiduallyFinite_iff_exists_hom]
  intro u w huw
  let n : ℕ := max (FreeMonoid.toList u).length (FreeMonoid.toList w).length + 1
  let State := Option {l : List α // l.length < n}
  have _ : Finite State := Option.finite_iff.mpr (finite_bounded_list n)
  let act : RightMonoidAction (FreeMonoid α) State :=
    { rmul := fun state x ↦ match state with
        | none => none
        | some ⟨l, _⟩ =>
          if h : (l ++ FreeMonoid.toList x).length < n then
            some ⟨l ++ FreeMonoid.toList x, h⟩
          else none
      rmul_one := fun state ↦ by
        cases state with
        | none => rfl
        | some l =>
          rcases l with ⟨l, hl⟩
          simp only [FreeMonoid.toList_one, List.append_nil]
          split_ifs
          rfl
      rmul_mul := fun state s t ↦ by
        cases state with
        | none => rfl
        | some l =>
          rcases l with ⟨l, hl⟩
          dsimp only
          have hls : (l ++ s.toList).length = l.length + s.toList.length := List.length_append
          simp only [FreeMonoid.toList_mul, List.length_append]
          split_ifs <;> (try dsimp only) <;> (try split_ifs) <;>
            first | rfl | simp only [List.append_assoc] | omega }
  have hfinEnd : Finite (Function.End State)ᵐᵒᵖ :=
    Finite.of_equiv (State → State) MulOpposite.opEquiv
  refine ⟨(Function.End State)ᵐᵒᵖ, inferInstance, hfinEnd,
    act.toEndMulOppositeHom, fun heq ↦ huw ?_⟩
  have hn0 : 0 < n := Nat.succ_pos _
  have hu_lt : ([] ++ FreeMonoid.toList u).length < n := by
    simp only [List.nil_append, n]; omega
  have hw_lt : ([] ++ FreeMonoid.toList w).length < n := by
    simp only [List.nil_append, n]; omega
  have h1 : act.rmul (some ⟨[], hn0⟩) u = act.rmul (some ⟨[], hn0⟩) w :=
    congrArg (fun f : (Function.End State)ᵐᵒᵖ ↦ f.unop (some ⟨[], hn0⟩)) heq
  dsimp only [act] at h1
  split_ifs at h1
  have h1' : FreeMonoid.toList u = FreeMonoid.toList w := by
    simpa only [List.nil_append] using congrArg Subtype.val (Option.some.inj h1)
  simpa using congrArg FreeMonoid.ofList h1'

/-- Concrete intended-domain non-vacuity witness: over the path graph `P₃` (`0 — 1 — 2`) with
infinite vertex monoids `FreeMonoid Bool`, `FreeMonoid Unit`, and `FreeMonoid Bool`, the graph
product is residually finite, non-commutative, admits an element of block length `2` (product of
generators at non-adjacent vertices `0` and `2`), and admits an element of block length `1`
(product of generators at adjacent vertices `0` and `1`). -/
theorem exists_nontrivial_noncomm_residuallyFinite_monoidGraphProduct :
    Semigroup.IsResiduallyFinite (MonoidGraphProduct path3Graph path3VertexMonoids) ∧
      (∃ a b : MonoidGraphProduct path3Graph path3VertexMonoids, a * b ≠ b * a) ∧
      (∃ g₂ : MonoidGraphProduct path3Graph path3VertexMonoids, blockLength path3Graph g₂ = 2) ∧
      (∃ g₁ : MonoidGraphProduct path3Graph path3VertexMonoids, blockLength path3Graph g₁ = 1) := by
  have hRF : Semigroup.IsResiduallyFinite (MonoidGraphProduct path3Graph path3VertexMonoids) :=
    isResiduallyFinite_monoidGraphProduct_iff.mpr fun v ↦ by
      rcases v with ⟨_ | _ | _ | k, hk⟩
      · exact isResiduallyFinite_freeMonoid
      · exact isResiduallyFinite_freeMonoid
      · exact isResiduallyFinite_freeMonoid
      · omega
  let x₀ : path3VertexMonoids 0 := FreeMonoid.of true
  let x₁ : path3VertexMonoids 1 := FreeMonoid.of ()
  let x₂ : path3VertexMonoids 2 := FreeMonoid.of true
  have hx₀ : x₀ ≠ 1 := by
    intro h; have := congrArg FreeMonoid.toList h; simp [x₀] at this
  have hx₁ : x₁ ≠ 1 := by
    intro h; have := congrArg FreeMonoid.toList h; simp [x₁] at this
  have hx₂ : x₂ ≠ 1 := by
    intro h; have := congrArg FreeMonoid.toList h; simp [x₂] at this
  let s₀ : Syllable path3VertexMonoids := ⟨0, ⟨x₀, hx₀⟩⟩
  let s₁ : Syllable path3VertexMonoids := ⟨1, ⟨x₁, hx₁⟩⟩
  let s₂ : Syllable path3VertexMonoids := ⟨2, ⟨x₂, hx₂⟩⟩
  have hnotadj02 : ¬ path3Graph.Adj 0 2 := by
    intro h; dsimp only [path3Graph] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  have hadj01 : path3Graph.Adj 0 1 := Or.inl (And.intro rfl rfl)
  have hne02 : (0 : Fin 3) ≠ 2 := by decide
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hred02 : IsReducedWord path3Graph [s₀, s₂] := by
    intro i j hij hv
    fin_cases i <;> fin_cases j <;> simp at hij
    exact (hne02 hv).elim
  have hred20 : IsReducedWord path3Graph [s₂, s₀] := by
    intro i j hij hv
    fin_cases i <;> fin_cases j <;> simp at hij
    exact (hne02 hv.symm).elim
  have hnoncomm : of path3Graph path3VertexMonoids 0 x₀ * of path3Graph path3VertexMonoids 2 x₂ ≠
      of path3Graph path3VertexMonoids 2 x₂ * of path3Graph path3VertexMonoids 0 x₀ := by
    intro heq
    have heval : evalWord path3Graph [s₀, s₂] = evalWord path3Graph [s₂, s₀] := by
      simpa [s₀, s₂, evalWord_cons, evalWord_singleton] using heq
    have hsh := (evalWord_eq_evalWord_iff hred02 hred20).mp heval
    rw [shuffleEquiv_iff_reflTransGen] at hsh
    generalize hW_target : [s₂, s₀] = W_target at hsh
    cases hsh with
    | refl =>
      have := congrArg List.head? hW_target
      simp [s₀, s₂] at this
    | tail _ hstep =>
      cases hstep with
      | swap pre suf a b hadj =>
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hW_target
          rcases hW_target with ⟨rfl, rfl, rfl⟩
          exact hnotadj02 (by simpa [s₀, s₂] using hadj)
        | cons _ pre' =>
          have hlen := congrArg List.length hW_target
          simp at hlen
          omega
  have hlfnf2 : IsLFNF path3Graph [[s₀], [s₂]] := by
    refine ⟨by simpa using hred02, ?_, ?_, ?_⟩
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact isCompleteBlock_singleton _ _
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp
    · intro i hi α hα
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, wordSupport_singleton,
        Finset.mem_singleton] at hα ⊢
      subst hα
      exact ⟨0, rfl, fun h ↦ hnotadj02 h.symm⟩
  have hcb01 : IsCompleteBlock path3Graph [s₀, s₁] := by
    rw [isCompleteBlock_iff_clique_and_nodup]
    refine ⟨?_, by simp [s₀, s₁, hne01]⟩
    intro u hu w hw huw
    have hsupp : (wordSupport [s₀, s₁] : Set (Fin 3)) = {0, 1} := by
      ext v; simp [s₀, s₁, mem_wordSupport_iff, eq_comm]
    rw [hsupp, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (huw rfl).elim
    · exact hadj01
    · exact hadj01.symm
    · exact (huw rfl).elim
  have hlfnf1 : IsLFNF path3Graph [[s₀, s₁]] :=
    isLFNF_singleton_iff.mpr ⟨hcb01, List.cons_ne_nil _ _⟩
  exact ⟨hRF,
    ⟨of path3Graph path3VertexMonoids 0 x₀, of path3Graph path3VertexMonoids 2 x₂, hnoncomm⟩,
    ⟨evalWord path3Graph [[s₀], [s₂]].flatten, blockLength_evalWord_of_isLFNF hlfnf2⟩,
    ⟨evalWord path3Graph [[s₀, s₁]].flatten, blockLength_evalWord_of_isLFNF hlfnf1⟩⟩

end IntendedDomainWitnesses

end Papers.arxiv_2403_13614

end
