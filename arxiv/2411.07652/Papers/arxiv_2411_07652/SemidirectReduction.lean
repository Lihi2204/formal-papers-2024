module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07652.DobsonClassification
public import Papers.arxiv_2411_07652.Extensions

/-!
# Connected Haar Graph Semidirect Cayley Reduction (Section 4, Case 3)

This module formalizes Section 4 Case 3 (semidirect Cayley reductions: Lemma 4.10, Figure 1, and
Corollary 4.11) of Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1) under standard
Lean axioms, together with a finite counterexample on `Multiplicative (ZMod 5)` certifying the
repaired shift sign and `{1}` inclusion hypotheses.

## Main declarations

* `Papers.«arxiv-2411.07652».cayleyDigraphClass`,
  `Papers.«arxiv-2411.07652».mem_cayleyDigraphClass_iff_isCayleyObject`
* `Papers.«arxiv-2411.07652».case3ABCIExtension`,
  `Papers.«arxiv-2411.07652».case3ABCIExtension_apply_zero_one`
* `Papers.«arxiv-2411.07652».case3_connected_of_isCayleySemidirectAut`
* `Papers.«arxiv-2411.07652».case3_figure1_solving_map`
* `Papers.«arxiv-2411.07652».case3_isABCIExtensionHaarGraph`,
  `Papers.«arxiv-2411.07652».case3_abelian_isABCIExtensionHaarGraph`
* `Papers.«arxiv-2411.07652».case3_isABCIGraph_of_isCIDigraph`,
  `Papers.«arxiv-2411.07652».case3_abelian_isABCIGraph_of_isCIDigraph`
* `Papers.«arxiv-2411.07652».lemma_4_10_sign_and_one_counterexample`

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Lemma 4.10 (`\label{Reduction in Case 3}`, Figure 1 `\label{maps 1}`, L787–805):
    `case3ABCIExtension`, `case3_figure1_solving_map`, `case3_isABCIExtensionHaarGraph`,
    `case3_abelian_isABCIExtensionHaarGraph`, `lemma_4_10_sign_and_one_counterexample`.
  * Section 4, Corollary 4.11 (`\label{Stable CI}`, L807–815):
    `case3_isABCIGraph_of_isCIDigraph`, `case3_abelian_isABCIGraph_of_isCIDigraph`.

## Formalization notes

* **Lemma 4.10 (`\label{Reduction in Case 3}`)**: Under Lemma 2.1's definition
  `haarRightUpper a (1, x) = (1, x * a⁻¹)`, `\bar{a}^{-1}(\mathrm{Haar}(G, S)) =
  \mathrm{Haar}(G, S \cdot \{a\})`, so the first equality in L788 should conjugate
  `\mathrm{Aut}(\mathrm{Cay}(G, Sa))` rather than `\mathrm{Aut}(\mathrm{Cay}(G, S))`, and
  `\widehat{T}\bar{a}^{-1}` need not contain `1` when `a ≠ 1`
  (`lemma_4_10_sign_and_one_counterexample` on `Multiplicative (ZMod 5)`). Adjoining `{1}` yields
  `case3ABCIExtension G a T`, which is an `ABCI`-extension with identical solving set.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise Papers.arxiv_2411_07652

/-! ### Case 3: Semidirect Cayley Reduction (Lemma 4.10, Figure 1, Corollary 4.11) -/

section Case3SemidirectReduction

/-- The class `Set.range (Digraph.cayley G)` of all Cayley digraphs on `G`. -/
def cayleyDigraphClass (G : Type*) [Group G] : Set (Digraph G) :=
  Set.range (Digraph.cayley G)

/-- Definitional unfolding of `cayleyDigraphClass`. -/
lemma cayleyDigraphClass_def (G : Type*) [Group G] :
    cayleyDigraphClass G = Set.range (Digraph.cayley G) := rfl

/-- Membership in `cayleyDigraphClass G`. -/
@[simp, grind =]
theorem mem_cayleyDigraphClass_iff {G : Type*} [Group G] {D : Digraph G} :
    D ∈ cayleyDigraphClass G ↔ ∃ S : Set G, Digraph.cayley G S = D := Iff.rfl

/-- Intrinsic characterization: `D ∈ cayleyDigraphClass G` iff `IsCayleyObject G D`. -/
theorem mem_cayleyDigraphClass_iff_isCayleyObject {G : Type*} [Group G] {D : Digraph G} :
    D ∈ cayleyDigraphClass G ↔ IsCayleyObject G D :=
  ⟨by rintro ⟨S, rfl⟩; exact isCayleyObject_cayleyDigraph G S,
    fun hD ↦ ⟨{g : G | D.Adj 1 g}, (eq_cayleyDigraph_of_isCayleyObject hD).symm⟩⟩

/-- Case 3 ABCI-extension lift `{1} ∪ {haarLiftPerm t * (haarRightUpper a)⁻¹ | t ∈ T}` associated
to a shift `a : G` and a CI-extension `T : Set (Equiv.Perm G)`. -/
def case3ABCIExtension (G : Type*) [Group G] (a : G) (T : Set (Equiv.Perm G)) :
    Set (Equiv.Perm (ZMod 2 × G)) :=
  {1} ∪ {σ | ∃ t ∈ T, σ = haarLiftPerm t * (haarRightUpper a)⁻¹}

/-- Definitional unfolding of `case3ABCIExtension`. -/
lemma case3ABCIExtension_def (G : Type*) [Group G] (a : G) (T : Set (Equiv.Perm G)) :
    case3ABCIExtension G a T =
      {1} ∪ {σ | ∃ t ∈ T, σ = haarLiftPerm t * (haarRightUpper a)⁻¹} := rfl

/-- Membership characterization for `case3ABCIExtension`. -/
@[simp, grind =]
theorem mem_case3ABCIExtension_iff {G : Type*} [Group G] {a : G} {T : Set (Equiv.Perm G)}
    {σ : Equiv.Perm (ZMod 2 × G)} :
    σ ∈ case3ABCIExtension G a T ↔
      σ = 1 ∨ ∃ t ∈ T, σ = haarLiftPerm t * (haarRightUpper a)⁻¹ := Iff.rfl

/-- Every permutation in `case3ABCIExtension G a T` fixes `(0, 1)` whenever every `t ∈ T` fixes
`1 : G`. -/
theorem case3ABCIExtension_apply_zero_one {G : Type*} [Group G] (a : G) {T : Set (Equiv.Perm G)}
    (hTfix : ∀ t ∈ T, t 1 = 1) {σ : Equiv.Perm (ZMod 2 × G)}
    (hσ : σ ∈ case3ABCIExtension G a T) : σ (0, 1) = (0, 1) := by
  rcases hσ with rfl | ⟨t, ht, rfl⟩
  · rfl
  · change haarLiftPerm t ((haarRightUpper a)⁻¹ (0, 1)) = (0, 1)
    rw [haarRightUpper_inv, haarRightUpper_apply_zero, haarLiftPerm_apply, hTfix t ht]

/-- Under `IsCayleySemidirectAut G T₀`, if `G` is nontrivial then `haarGraph G T₀` is connected. -/
theorem case3_connected_of_isCayleySemidirectAut {G : Type*} [Group G] [Nontrivial G]
    {T₀ : Set G} (hsemi : IsCayleySemidirectAut G T₀) :
    (haarGraph G T₀).Connected := by
  classical
  obtain ⟨hbip, _⟩ := hsemi.bipartition_and_stab
  rcases hsemi with ⟨κ, hκ_aut, hκ_sq, hκ_img, _, _⟩
  by_contra hdisc
  by_cases hT₀ : T₀ = ∅
  · subst hT₀; obtain ⟨g, hg1⟩ := exists_ne (1 : G)
    let θ : Equiv.Perm (ZMod 2 × G) := Equiv.swap (0, (1 : G)) (1, 1)
    have hθ_aut : θ ∈ graphAutPermSubgroup (haarGraph G (∅ : Set G)) := by
      rw [mem_graphAutPermSubgroup_iff_permMapGraph, haarGraph_empty]; ext u v; simp
    rcases (mem_haarBipartition_iff).mp (hbip θ hθ_aut) with h0 | h1
    · have hmem : (1, (1 : G)) ∈ (θ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 :=
        ⟨(0, 1), rfl, Equiv.swap_apply_left _ _⟩
      rw [h0] at hmem; exact one_ne_zero hmem
    · have hmem : (0, g) ∈ (θ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 :=
        ⟨(0, g), rfl, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hg1 (congrArg Prod.snd h))
          (fun h ↦ zero_ne_one (congrArg Prod.fst h))⟩
      rw [h1] at hmem; exact zero_ne_one hmem
  · obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hT₀
    let Γ := haarGraph G T₀; let C₁ : Set (ZMod 2 × G) := {p | Γ.Reachable (0, 1) p}
    have h1s : Γ.Reachable (0, 1) (1, s₀) :=
      SimpleGraph.Adj.reachable (by rw [haarGraph_adj_zero_one]; simpa)
    have hnot_all : ∃ p : ZMod 2 × G, p ∉ C₁ := by
      by_contra hall; push Not at hall; exact hdisc ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩
    obtain ⟨⟨i₀, x₀⟩, hp₀⟩ := hnot_all
    have hex_zero : ∃ g : G, (0, g) ∉ C₁ := by
      rcases zmodTwo_cases i₀ with rfl | rfl
      · exact ⟨x₀, hp₀⟩
      · have hadj : Γ.Adj (0, x₀ * s₀⁻¹) (1, x₀) := by
          rw [haarGraph_adj_zero_one]; simpa [mul_assoc] using hs₀
        exact ⟨x₀ * s₀⁻¹, fun hreach ↦ hp₀ (hreach.trans hadj.reachable)⟩
    obtain ⟨g₀, hg₀⟩ := hex_zero
    let y : G := (κ (0, 1)).2
    have hκ01_fst : (κ (0, 1)).1 = 1 := (hκ_img ▸ ⟨(0, 1), rfl, rfl⟩ : κ (0, 1) ∈ haarPart G 1)
    have hκ01 : κ (0, 1) = (1, y) := Prod.ext hκ01_fst rfl
    let μ : Equiv.Perm (ZMod 2 × G) := (haarLeftTrans (y * s₀⁻¹))⁻¹ * κ
    have hμ_aut : μ ∈ graphAutPermSubgroup Γ :=
      mul_mem (inv_mem ⟨haarLeftTransAut G T₀ (y * s₀⁻¹), rfl⟩) hκ_aut
    obtain ⟨eμ, heμ⟩ := (mem_graphAutPermSubgroup_iff).mp hμ_aut
    have hμ_reach (u v : ZMod 2 × G) : Γ.Reachable (μ u) (μ v) ↔ Γ.Reachable u v := by
      rw [← heμ]
      exact ⟨fun ⟨w⟩ ↦ ⟨by simpa using w.map eμ.symm.toHom⟩, fun ⟨w⟩ ↦ ⟨w.map eμ.toHom⟩⟩
    have hμ01 : μ (0, 1) = (1, s₀) := by
      change (haarLeftTrans (y * s₀⁻¹))⁻¹ (κ (0, 1)) = (1, s₀)
      rw [hκ01, haarLeftTrans_inv_apply]; simp [mul_assoc]
    have hμ_C₁ (p : ZMod 2 × G) : μ p ∈ C₁ ↔ p ∈ C₁ := by
      change Γ.Reachable (0, 1) (μ p) ↔ Γ.Reachable (0, 1) p
      rw [← hμ_reach (0, 1) p, hμ01]
      exact ⟨fun h ↦ h1s.symm.trans h, fun h ↦ h1s.trans h⟩
    have hμ_inv_C₁ (p : ZMod 2 × G) : μ.symm p ∈ C₁ ↔ p ∈ C₁ := by
      have h := hμ_C₁ (μ.symm p); rw [μ.apply_symm_apply] at h; exact h.symm
    let θ : Equiv.Perm (ZMod 2 × G) :=
      { toFun := fun p ↦ if p ∈ C₁ then μ p else p
        invFun := fun p ↦ if p ∈ C₁ then μ.symm p else p
        left_inv := fun p ↦ by
          by_cases hp : p ∈ C₁
          · simp [hp, (hμ_C₁ p).mpr hp]
          · simp [hp]
        right_inv := fun p ↦ by
          by_cases hp : p ∈ C₁
          · simp [hp, (hμ_inv_C₁ p).mpr hp]
          · simp [hp] }
    have hθ_aut : θ ∈ graphAutPermSubgroup Γ := by
      rw [mem_graphAutPermSubgroup_iff]; refine ⟨⟨θ, ?_⟩, rfl⟩; intro u v
      change Γ.Adj (if u ∈ C₁ then μ u else u) (if v ∈ C₁ then μ v else v) ↔ Γ.Adj u v
      by_cases hu : u ∈ C₁ <;> by_cases hv : v ∈ C₁ <;> simp only [hu, hv, ite_true, ite_false]
      · rw [← heμ]; exact eμ.map_rel_iff
      · exact ⟨fun hadj ↦ False.elim (hv (((hμ_C₁ u).mpr hu).trans hadj.reachable)),
          fun hadj ↦ False.elim (hv (hu.trans hadj.reachable))⟩
      · exact ⟨fun hadj ↦ False.elim (hu (((hμ_C₁ v).mpr hv).trans hadj.symm.reachable)),
          fun hadj ↦ False.elim (hu (hv.trans hadj.symm.reachable))⟩
    rcases (mem_haarBipartition_iff).mp (hbip θ hθ_aut) with h0 | h1
    · have h01C₁ : (0, (1 : G)) ∈ C₁ := SimpleGraph.Reachable.refl _
      have hmem : (1, s₀) ∈ (θ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 :=
        ⟨(0, 1), rfl, by
          change (if (0, 1) ∈ C₁ then μ (0, 1) else (0, 1)) = (1, s₀); simp [h01C₁, hμ01]⟩
      rw [h0] at hmem; exact one_ne_zero hmem
    · have hmem : (0, g₀) ∈ (θ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 :=
        ⟨(0, g₀), rfl, by
          change (if (0, g₀) ∈ C₁ then μ (0, g₀) else (0, g₀)) = (0, g₀); simp [hg₀]⟩
      rw [h1] at hmem; exact zero_ne_one hmem

private lemma permMapGraph_haarLiftPerm_eq_haarGraph_iff {G : Type*} [Group G]
    (δ : Equiv.Perm G) (S₁ S₂ : Set G) :
    permMapGraph (haarLiftPerm δ) (haarGraph G S₁) = haarGraph G S₂ ↔
      permMapDigraph δ (Digraph.cayley G S₁) = Digraph.cayley G S₂ := by
  have hinv : (haarLiftPerm δ)⁻¹ = haarLiftPerm δ⁻¹ := (map_inv (haarLiftPermHom G) δ).symm
  constructor
  · intro h; ext x y
    have hxy := congrFun (congrFun (SimpleGraph.ext_iff.mp h) (0, x)) (1, y)
    rwa [eq_iff_iff, permMapGraph_adj, hinv, haarLiftPerm_apply, haarLiftPerm_apply,
      haarGraph_adj_zero_one, haarGraph_adj_zero_one] at hxy
  · intro h; ext ⟨i, x⟩ ⟨j, y⟩
    rw [permMapGraph_adj, hinv, haarLiftPerm_apply, haarLiftPerm_apply]
    rcases zmodTwo_cases i with rfl | rfl <;> rcases zmodTwo_cases j with rfl | rfl
    · simp
    · rw [haarGraph_adj_zero_one, haarGraph_adj_zero_one]
      have hxy := congrFun (congrFun (Digraph.ext_iff.mp h) x) y; rwa [eq_iff_iff] at hxy
    · rw [haarGraph_adj_one_zero, haarGraph_adj_one_zero]
      have hyx := congrFun (congrFun (Digraph.ext_iff.mp h) y) x; rwa [eq_iff_iff] at hyx
    · simp

private lemma haarRightUpper_mul_haarLiftAut {G : Type*} [Group G] (α : MulAut G) (c : G) :
    haarRightUpper c * haarLiftAutHom G α = haarLiftAutHom G α * haarRightUpper (α⁻¹ c) := by
  have h := haarLiftAut_mul_haarRightUpper α (α⁻¹ c); rw [MulAut.apply_inv_self] at h; exact h.symm

private lemma isCayleySemidirectAut_of_abelian_conj {A : Type*} [CommGroup A] (S : Set A) (a : A)
    (hAut : graphAutPermSubgroup (haarGraph A S) =
      (haarCayleySemidirectSubgroup A (S * {a})).map (MulAut.conj (haarRightUpper a)).toMonoidHom) :
    IsCayleySemidirectAut A (S * {a}) := by
  rw [isCayleySemidirectAut_iff_eq_haarCayleySemidirectSubgroup]
  have hmap : haarGraph A (S * {a}) = permMapGraph (haarRightUpper a)⁻¹ (haarGraph A S) :=
    (permMapGraph_haarRightUpper_inv a S).symm
  rw [hmap, graphAutPermSubgroup_permMapGraph, hAut, Subgroup.map_map]
  ext φ; simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply, MulAut.conj_apply]
  refine ⟨by rintro ⟨ψ, hψ, rfl⟩; exact (by group :
    (haarRightUpper a)⁻¹ * (haarRightUpper a * ψ * (haarRightUpper a)⁻¹) *
      ((haarRightUpper a)⁻¹)⁻¹ = ψ).symm ▸ hψ,
    fun hφ ↦ ⟨φ, hφ, by group⟩⟩

/-- **Solving-Set Reduction for Semidirect Haar Automorphism Groups**:
if `IsCayleySemidirectAut G (S * {a})` and `T` is a `CI`-extension of `Digraph.cayley G (S * {a})`
in `cayleyDigraphClass G`, then for every `S' : Set G` with `Nonempty (haarGraph G S ≃g
haarGraph G S')`, there exist `α : MulAut G`, `c : G`, and `t ∈ T` such that
`haarLiftAutHom G α * haarRightUpper c * haarLiftPerm t` maps `haarGraph G (S * {a})` to
`haarGraph G S'` and its right composition with `(haarRightUpper a)⁻¹` maps `haarGraph G S` to
`haarGraph G S'`. -/
theorem case3_figure1_solving_map {G : Type*} [Group G] (S : Set G) (a : G)
    (hsemi : IsCayleySemidirectAut G (S * {a})) {T : Set (Equiv.Perm G)}
    (hT : IsCIExtensionObj G (cayleyDigraphClass G) (Digraph.cayley G (S * {a})) T)
    (S' : Set G) (hiso : Nonempty (haarGraph G S ≃g haarGraph G S')) :
    ∃ (α : MulAut G) (c : G) (t : Equiv.Perm G),
      t ∈ T ∧
        permMapGraph (haarLiftAutHom G α * haarRightUpper c * haarLiftPerm t)
          (haarGraph G (S * {a})) = haarGraph G S' ∧
        permMapGraph ((haarLiftAutHom G α * haarRightUpper c) *
            (haarLiftPerm t * (haarRightUpper a)⁻¹))
          (haarGraph G S) = haarGraph G S' := by
  have hSolCay : IsCayleySolvingSetObj G (cayleyDigraphClass G) (Digraph.cayley G (S * {a}))
      {s | ∃ (α : MulAut G) (t : Equiv.Perm G), t ∈ T ∧ s = MulAut.toPerm G α * t} :=
    (isCayleySolvingSetObj_mulAut_mul_iff_isCIExtensionObj (cayleyDigraphClass G)
      (Digraph.cayley G (S * {a})) hT.1 hT.2.1).mpr hT
  obtain ⟨φ, hφ⟩ := (arePermIso_simpleGraph_iff (haarGraph G S) (haarGraph G S')).mpr hiso
  change permMapGraph φ (haarGraph G S) = haarGraph G S' at hφ
  let ψ : Equiv.Perm (ZMod 2 × G) := (haarRightUpper a)⁻¹; let Γa := haarGraph G (S * {a})
  have hψS : permMapGraph ψ (haarGraph G S) = Γa := permMapGraph_haarRightUpper_inv a S
  let φ₁ : Equiv.Perm (ZMod 2 × G) := φ * ψ⁻¹
  have hφ₁ : permMapGraph φ₁ Γa = haarGraph G S' := by
    rw [← hψS, ← permMapGraph_mul]; dsimp [φ₁]; rw [mul_assoc, inv_mul_cancel, mul_one]; exact hφ
  have hφ₁_sub : (haarLeftRegSubgroup G).map (MulAut.conj φ₁⁻¹).toMonoidHom ≤
      objAutSubgroup Γa := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [mem_objAutSubgroup_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    have hσ' : σ • haarGraph G S' = haarGraph G S' := isHaarObject_haarGraph G S' hσ
    have hφ₁' : φ₁ • Γa = haarGraph G S' := hφ₁
    rw [mul_smul, mul_smul, hφ₁', hσ', ← hφ₁', inv_smul_smul]
  have hbip_φ₁ : ((φ₁⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 ∈
      haarBipartition G := by
    rcases subsingleton_or_nontrivial G with hsub | hnontriv
    · have hpart_eq (i : ZMod 2) : haarPart G i = {(i, (1 : G))} := by
        ext ⟨j, x⟩; simp only [mem_haarPart_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨fun h ↦ ⟨h, Subsingleton.elim _ _⟩, fun h ↦ h.1⟩
      rw [hpart_eq 0, Set.image_singleton, mem_haarBipartition_iff, hpart_eq 0, hpart_eq 1]
      rcases zmodTwo_cases (φ₁⁻¹ (0, 1)).1 with h0 | h1
      · left; exact congrArg singleton (Prod.ext h0 (Subsingleton.elim _ _))
      · right; exact congrArg singleton (Prod.ext h1 (Subsingleton.elim _ _))
    · by_contra hnot
      exact not_connected_of_not_preserve_haarBipartition (S * {a}) φ₁ hφ₁_sub
        ⟨S', hφ₁.symm⟩ hnot (case3_connected_of_isCayleySemidirectAut hsemi)
  obtain ⟨_, hstab_aut⟩ := hsemi.bipartition_and_stab
  rcases hsemi with ⟨κ, hκ_aut, hκ_sq, hκ_img, _, _⟩
  have hκ_map : permMapGraph κ Γa = Γa := (mem_graphAutPermSubgroup_iff_permMapGraph Γa κ).mp hκ_aut
  have hex_ω : ∃ ω : Equiv.Perm (ZMod 2 × G),
      permMapGraph ω Γa = haarGraph G S' ∧
        ((ω : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 0) ∧
        ((ω : ZMod 2 × G → ZMod 2 × G) '' haarPart G 1 = haarPart G 1) := by
    have himage_inv (τ : Equiv.Perm (ZMod 2 × G)) (i j : ZMod 2) :
        ((τ⁻¹ : Equiv.Perm (ZMod 2 × G)) : ZMod 2 × G → ZMod 2 × G) '' haarPart G i =
          haarPart G j ↔ (τ : ZMod 2 × G → ZMod 2 × G) '' haarPart G j = haarPart G i := by
      constructor <;> intro h <;> ext p
      · constructor
        · rintro ⟨q, hq, rfl⟩
          rcases (h.symm ▸ hq : q ∈ ((τ⁻¹ : Equiv.Perm (ZMod 2 × G)) : _ → _) '' haarPart G i)
            with ⟨r, hr, rfl⟩
          simpa using hr
        · intro hp; exact ⟨τ⁻¹ p, h ▸ ⟨p, hp, rfl⟩, τ.apply_symm_apply p⟩
      · constructor
        · rintro ⟨q, hq, rfl⟩
          rcases (h.symm ▸ hq : q ∈ (τ : _ → _) '' haarPart G j) with ⟨r, hr, rfl⟩; simpa using hr
        · intro hp; exact ⟨τ p, h ▸ ⟨p, hp, rfl⟩, τ.symm_apply_apply p⟩
    have hpart1 (τ : Equiv.Perm (ZMod 2 × G))
        (h0 : (τ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 0) :
        (τ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 1 = haarPart G 1 := by
      ext ⟨j, y⟩; constructor
      · rintro ⟨⟨i, x⟩, hi, hxy⟩; change i = 1 at hi; subst hi
        rcases zmodTwo_cases j with rfl | rfl
        · exfalso; rcases (h0.symm ▸ rfl : (0, y) ∈ (τ : _ → _) '' haarPart G 0) with
            ⟨⟨i', x'⟩, hi', hxy'⟩
          change i' = 0 at hi'; subst hi'
          exact one_ne_zero (congrArg Prod.fst (τ.injective (hxy.trans hxy'.symm)))
        · rfl
      · intro hj; change j = 1 at hj; subst hj
        refine ⟨τ.symm (1, y), ?_, τ.apply_symm_apply (1, y)⟩
        rcases hq : τ.symm (1, y) with ⟨i, x⟩
        rcases zmodTwo_cases i with rfl | rfl
        · exfalso
          have hmem : (1, y) ∈ (τ : _ → _) '' haarPart G 0 :=
            ⟨(0, x), rfl, by rw [← hq, τ.apply_symm_apply]⟩
          rw [h0] at hmem; exact one_ne_zero hmem
        · rfl
    rcases (mem_haarBipartition_iff).mp hbip_φ₁ with h0 | h1
    · have hφ₁_0 := (himage_inv φ₁ 0 0).mp h0; exact ⟨φ₁, hφ₁, hφ₁_0, hpart1 φ₁ hφ₁_0⟩
    · have hφ₁_1 := (himage_inv φ₁ 0 1).mp h1
      have h0' : ((φ₁ * κ : Equiv.Perm (ZMod 2 × G)) : _ → _) '' haarPart G 0 = haarPart G 0 := by
        rw [Equiv.Perm.coe_mul, Set.image_comp, hκ_img, hφ₁_1]
      exact ⟨φ₁ * κ, by rw [permMapGraph_mul, hκ_map, hφ₁], h0', hpart1 (φ₁ * κ) h0'⟩
  obtain ⟨ω, hω_map, hω_0, hω_1⟩ := hex_ω
  have hω_fst : ∀ p : ZMod 2 × G, (ω p).1 = p.1 := by
    rintro ⟨i, x⟩
    rcases zmodTwo_cases i with rfl | rfl
    · have hmem : ω (0, x) ∈ haarPart G 0 := hω_0 ▸ ⟨(0, x), rfl, rfl⟩; exact hmem
    · have hmem : ω (1, x) ∈ haarPart G 1 := hω_1 ▸ ⟨(1, x), rfl, rfl⟩; exact hmem
  have hω_inv_fst (p : ZMod 2 × G) : (ω.symm p).1 = p.1 := by
    have h := hω_fst (ω.symm p); rw [ω.apply_symm_apply] at h; exact h.symm
  let δ₀ : Equiv.Perm G :=
    { toFun := fun x ↦ (ω (0, x)).2, invFun := fun y ↦ (ω.symm (0, y)).2
      left_inv := fun x ↦ by
        have h : (0, (ω (0, x)).2) = ω (0, x) := Prod.ext (hω_fst (0, x)).symm rfl
        change (ω.symm (0, (ω (0, x)).2)).2 = x; rw [h, ω.symm_apply_apply]
      right_inv := fun y ↦ by
        have h : (0, (ω.symm (0, y)).2) = ω.symm (0, y) := Prod.ext (hω_inv_fst (0, y)).symm rfl
        change (ω (0, (ω.symm (0, y)).2)).2 = y; rw [h, ω.apply_symm_apply] }
  let δ₁ : Equiv.Perm G :=
    { toFun := fun x ↦ (ω (1, x)).2, invFun := fun y ↦ (ω.symm (1, y)).2
      left_inv := fun x ↦ by
        have h : (1, (ω (1, x)).2) = ω (1, x) := Prod.ext (hω_fst (1, x)).symm rfl
        change (ω.symm (1, (ω (1, x)).2)).2 = x; rw [h, ω.symm_apply_apply]
      right_inv := fun y ↦ by
        have h : (1, (ω.symm (1, y)).2) = ω.symm (1, y) := Prod.ext (hω_inv_fst (1, y)).symm rfl
        change (ω (1, (ω.symm (1, y)).2)).2 = y; rw [h, ω.apply_symm_apply] }
  have hω_zero (x : G) : ω (0, x) = (0, δ₀ x) := Prod.ext (hω_fst (0, x)) rfl
  have hω_one (x : G) : ω (1, x) = (1, δ₁ x) := Prod.ext (hω_fst (1, x)) rfl
  have hω_inv_zero (x : G) : ω.symm (0, x) = (0, δ₀.symm x) := Prod.ext (hω_inv_fst (0, x)) rfl
  have hω_inv_one (x : G) : ω.symm (1, x) = (1, δ₁.symm x) := Prod.ext (hω_inv_fst (1, x)) rfl
  have hcent : δ₁ * δ₀⁻¹ ∈ Subgroup.centralizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
    rw [Subgroup.mem_centralizer_iff]; rintro _ ⟨g, rfl⟩
    let τ : Equiv.Perm (ZMod 2 × G) := ω⁻¹ * haarLeftTrans g * ω
    have hτ_aut : τ ∈ graphAutPermSubgroup Γa := by
      rw [mem_graphAutPermSubgroup_iff_permMapGraph]
      have hlt : permMapGraph (haarLeftTrans g) (haarGraph G S') = haarGraph G S' :=
        isHaarObject_haarGraph G S' ⟨g, rfl⟩
      dsimp [τ]; rw [permMapGraph_mul, permMapGraph_mul, hω_map, hlt, ← hω_map,
        ← permMapGraph_mul, inv_mul_cancel, permMapGraph_one]
    have hτ_fix : (τ : ZMod 2 × G → ZMod 2 × G) '' haarPart G 0 = haarPart G 0 := by
      ext p; constructor
      · rintro ⟨⟨i, x⟩, hi, rfl⟩; change i = 0 at hi; subst hi
        change (ω.symm (haarLeftTrans g (ω (0, x)))).1 = 0
        rw [hω_zero, haarLeftTrans_apply, hω_inv_zero]
      · intro hp; rcases p with ⟨j, y⟩; change j = 0 at hp; subst hp
        refine ⟨τ.symm (0, y), ?_, τ.apply_symm_apply (0, y)⟩
        have hτinv : τ.symm = ω⁻¹ * (haarLeftTrans g)⁻¹ * ω := by change τ⁻¹ = _; dsimp [τ]; group
        change (τ.symm (0, y)).1 = 0; rw [hτinv]
        change (ω.symm ((haarLeftTrans g)⁻¹ (ω (0, y)))).1 = 0
        rw [hω_zero, haarLeftTrans_inv_apply, hω_inv_zero]
    obtain ⟨σg, _, hσg⟩ := hstab_aut τ hτ_aut hτ_fix
    have hconj0 (x : G) : δ₀.symm (g * δ₀ x) = σg x := by
      have hx := congrArg Prod.snd (Equiv.congr_fun hσg (0, x))
      change (ω.symm (haarLeftTrans g (ω (0, x)))).2 = σg x at hx
      rwa [hω_zero, haarLeftTrans_apply, hω_inv_zero] at hx
    have hconj1 (x : G) : δ₁.symm (g * δ₁ x) = σg x := by
      have hx := congrArg Prod.snd (Equiv.congr_fun hσg (1, x))
      change (ω.symm (haarLeftTrans g (ω (1, x)))).2 = σg x at hx
      rwa [hω_one, haarLeftTrans_apply, hω_inv_one] at hx
    ext x; change g * δ₁ (δ₀.symm x) = δ₁ (δ₀.symm (g * x))
    have h0 := hconj0 (δ₀.symm x); have h1 := hconj1 (δ₀.symm x)
    rw [δ₀.apply_symm_apply] at h0
    have hfinal := congrArg δ₁ (h1.trans h0.symm); rwa [δ₁.apply_symm_apply] at hfinal
  obtain ⟨c₀, hc₀⟩ := (mem_centralizer_leftRegSubgroup_iff (δ₁ * δ₀⁻¹)).mp hcent
  have hω_decomp : ω = haarRightUpper c₀ * haarLiftPerm δ₀ := by
    ext ⟨i, x⟩
    · rcases zmodTwo_cases i with rfl | rfl <;> [rw [hω_zero]; rw [hω_one]] <;> simp
    · rcases zmodTwo_cases i with rfl | rfl
      · rw [hω_zero]; simp
      · rw [hω_one]; change δ₁ x = (haarRightUpper c₀ (1, δ₀ x)).2
        rw [haarRightUpper_apply_one]
        have hx := Equiv.congr_fun hc₀ (δ₀ x); change δ₁ (δ₀.symm (δ₀ x)) = δ₀ x * c₀⁻¹ at hx
        rwa [δ₀.symm_apply_apply] at hx
  have hδ₀_map : permMapGraph (haarLiftPerm δ₀) Γa = haarGraph G (S' * {c₀}) := by
    have h1 := congrArg (permMapGraph (haarRightUpper c₀)⁻¹) hω_map
    rw [hω_decomp, ← permMapGraph_mul, ← mul_assoc, inv_mul_cancel, one_mul,
      permMapGraph_haarRightUpper_inv] at h1
    exact h1
  have hδ₀_cay : permMapDigraph δ₀ (Digraph.cayley G (S * {a})) = Digraph.cayley G (S' * {c₀}) :=
    (permMapGraph_haarLiftPerm_eq_haarGraph_iff δ₀ (S * {a}) (S' * {c₀})).mp hδ₀_map
  obtain ⟨_, ⟨α, t, ht, rfl⟩, hαt_cay⟩ := hSolCay.1 (Digraph.cayley G (S' * {c₀}))
    ⟨S' * {c₀}, rfl⟩ (isCayleyObject_cayleyDigraph G (S' * {c₀})) ⟨δ₀, hδ₀_cay⟩
  have hαt_haar : permMapGraph (haarLiftPerm (MulAut.toPerm G α * t)) Γa =
      haarGraph G (S' * {c₀}) :=
    (permMapGraph_haarLiftPerm_eq_haarGraph_iff _ (S * {a}) (S' * {c₀})).mpr hαt_cay
  have hlift_mul : haarLiftPerm (MulAut.toPerm G α * t) =
      haarLiftAutHom G α * haarLiftPerm t := map_mul (haarLiftPermHom G) _ _
  have hfinal_Γa : permMapGraph (haarLiftAutHom G α * haarRightUpper (α⁻¹ c₀) * haarLiftPerm t)
      Γa = haarGraph G S' := by
    rw [← haarRightUpper_mul_haarLiftAut α c₀, mul_assoc, permMapGraph_mul, ← hlift_mul,
      hαt_haar, permMapGraph_haarRightUpper]
    congr 1; ext x; simp only [Set.mem_mul, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, ⟨s, hs, _, rfl, rfl⟩, _, rfl, rfl⟩; simpa [mul_assoc] using hs,
      fun hx ↦ ⟨x * c₀, ⟨x, hx, c₀, rfl, rfl⟩, c₀⁻¹, rfl, by simp [mul_assoc]⟩⟩
  exact ⟨α, α⁻¹ c₀, t, ht, hfinal_Γa, by rw [← mul_assoc, permMapGraph_mul, hψS, hfinal_Γa]⟩

/-- If `IsCayleySemidirectAut G (S * {a})` and `T` is a `CI`-extension of
`Digraph.cayley G (S * {a})` in `cayleyDigraphClass G`, then `case3ABCIExtension G a T` is an
`ABCI`-extension of `haarGraph G S`, every element of `case3ABCIExtension G a T` fixes `(0, 1)`,
and `haarIsoSet G * case3ABCIExtension G a T` is a solving set for `haarGraph G S`. -/
theorem case3_isABCIExtensionHaarGraph {G : Type*} [Group G] (S : Set G) (a : G)
    (hsemi : IsCayleySemidirectAut G (S * {a})) {T : Set (Equiv.Perm G)}
    (hT : IsCIExtensionObj G (cayleyDigraphClass G) (Digraph.cayley G (S * {a})) T) :
    IsABCIExtensionHaarGraph G S (case3ABCIExtension G a T) ∧
      (∀ σ ∈ case3ABCIExtension G a T, σ (0, 1) = (0, 1)) ∧
      IsHaarGraphSolvingSet G S (haarIsoSet G * case3ABCIExtension G a T) := by
  have h1 : (1 : Equiv.Perm (ZMod 2 × G)) ∈ case3ABCIExtension G a T := Or.inl rfl
  have hfix : ∀ σ ∈ case3ABCIExtension G a T, σ (0, 1) = (0, 1) :=
    fun σ hσ ↦ case3ABCIExtension_apply_zero_one a hT.2.1 hσ
  have hSol : IsHaarGraphSolvingSet G S (haarIsoSet G * case3ABCIExtension G a T) := by
    rw [isHaarGraphSolvingSet_iff]
    refine ⟨fun S' hiso ↦ ?_, ?_, fun ψ hψ ↦ ⟨ψ, hψ, 1, h1, mul_one ψ⟩⟩
    · obtain ⟨α, c, t, ht, _, hmap⟩ := case3_figure1_solving_map S a hsemi hT S' hiso
      exact ⟨(haarLiftAutHom G α * haarRightUpper c) * (haarLiftPerm t * (haarRightUpper a)⁻¹),
        ⟨haarLiftAutHom G α * haarRightUpper c, ⟨0, α, c, by simp⟩,
          haarLiftPerm t * (haarRightUpper a)⁻¹, Or.inr ⟨t, ht, rfl⟩, rfl⟩, hmap⟩
    · rintro _ ⟨ψ, hψ, σ, hσ, rfl⟩ h0
      have hψσ : (ψ * σ) (0, 1) = ψ (0, 1) := by
        change ψ (σ (0, 1)) = ψ (0, 1); rw [hfix σ hσ]
      rw [hψσ] at h0 ⊢; exact haarIsoSet_apply_zero_one_mem_haarPart_zero hψ h0
  exact ⟨(isHaarGraphSolvingSet_iso_mul_iff_isABCIExtensionHaarGraph G S h1 hfix).mp hSol,
    hfix, hSol⟩

/-- Abelian specialization of semidirect ABCI-extension reduction using the conjugated automorphism
subgroup equation. -/
theorem case3_abelian_isABCIExtensionHaarGraph {A : Type*} [CommGroup A] (S : Set A) (a : A)
    (hAut : graphAutPermSubgroup (haarGraph A S) =
      (haarCayleySemidirectSubgroup A (S * {a})).map (MulAut.conj (haarRightUpper a)).toMonoidHom)
    {T : Set (Equiv.Perm A)}
    (hT : IsCIExtensionObj A (cayleyDigraphClass A) (Digraph.cayley A (S * {a})) T) :
    IsABCIExtensionHaarGraph A S (case3ABCIExtension A a T) ∧
      (∀ σ ∈ case3ABCIExtension A a T, σ (0, 1) = (0, 1)) ∧
      IsHaarGraphSolvingSet A S (haarIsoSet A * case3ABCIExtension A a T) :=
  case3_isABCIExtensionHaarGraph S a (isCayleySemidirectAut_of_abelian_conj S a hAut) hT

/-- If `IsCayleySemidirectAut G (S * {a})` and `Digraph.cayley G (S * {a})` is a CI-digraph of
`G`, then `haarGraph G S` is an ABCI-graph of `G`. -/
theorem case3_isABCIGraph_of_isCIDigraph {G : Type*} [Group G] (S : Set G) (a : G)
    (hsemi : IsCayleySemidirectAut G (S * {a})) (hCI : IsCIDigraph G (S * {a})) :
    IsABCIGraph G S := by
  have hT1 : IsCIExtensionObj G (cayleyDigraphClass G) (Digraph.cayley G (S * {a})) {1} := by
    rw [← isCayleySolvingSetObj_mulAut_mul_iff_isCIExtensionObj _ _ (Set.mem_singleton 1)
      (by rintro _ rfl; rfl)]
    refine ⟨?_, ?_, fun α ↦ ⟨α, 1, Set.mem_singleton 1, (mul_one _).symm⟩⟩
    · intro D hDK _ hiso; obtain ⟨U, rfl⟩ := hDK
      obtain ⟨α, hα⟩ := (hCI U).mp ((arePermIso_digraph_iff _ _).mp hiso)
      refine ⟨MulAut.toPerm G α, ⟨α, 1, Set.mem_singleton 1, (mul_one _).symm⟩, ?_⟩
      rw [perm_smul_digraph, permMapDigraph_mulAut_cayley, hα]
    · rintro _ ⟨α, t, ht, rfl⟩
      rw [Set.mem_singleton_iff] at ht; subst ht; rw [mul_one]; exact map_one α
  intro S'; refine ⟨fun hiso ↦ ?_, fun ⟨ψ, _, hmap⟩ ↦ hmap ▸ ⟨isoPermMapGraph ψ _⟩⟩
  obtain ⟨α, c, t, ht, _, hmap⟩ := case3_figure1_solving_map S a hsemi hT1 S' hiso
  rw [Set.mem_singleton_iff] at ht; subst ht
  refine ⟨haarLiftAutHom G α * haarRightUpper (c * a⁻¹), ⟨0, α, c * a⁻¹, by simp⟩, ?_⟩
  have heq : (haarLiftAutHom G α * haarRightUpper c) * (haarLiftPerm (1 : Equiv.Perm G) *
      (haarRightUpper a)⁻¹) = haarLiftAutHom G α * haarRightUpper (c * a⁻¹) := by
    have h1 : haarLiftPerm (1 : Equiv.Perm G) = 1 := map_one (haarLiftPermHom G)
    rw [h1, one_mul, haarRightUpper_inv, mul_assoc, ← haarRightUpper_mul]
  rwa [heq] at hmap

/-- Abelian specialization of semidirect Cayley-to-Haar ABCI inheritance. -/
theorem case3_abelian_isABCIGraph_of_isCIDigraph {A : Type*} [CommGroup A] (S : Set A) (a : A)
    (hAut : graphAutPermSubgroup (haarGraph A S) =
      (haarCayleySemidirectSubgroup A (S * {a})).map (MulAut.conj (haarRightUpper a)).toMonoidHom)
    (hCI : IsCIDigraph A (S * {a})) :
    IsABCIGraph A S :=
  case3_isABCIGraph_of_isCIDigraph S a (isCayleySemidirectAut_of_abelian_conj S a hAut) hCI

/-! #### Finite Counterexample for Lemma 4.10 Sign & `{1}` Inclusion -/

private abbrev GZ5 := Multiplicative (ZMod 5)

private lemma zmod5_check_034 :
    ∀ a1 a2 a3 a4 : ZMod 5,
      a1 ≠ 0 → a2 ≠ 0 → a3 ≠ 0 → a4 ≠ 0 →
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      a3 ∈ ({0, 3, 4} : Finset (ZMod 5)) →
      a4 ∈ ({0, 3, 4} : Finset (ZMod 5)) →
      a3 - a4 ∈ ({0, 3, 4} : Finset (ZMod 5)) →
      a4 - a1 ∈ ({0, 3, 4} : Finset (ZMod 5)) →
      a1 = 1 ∧ a2 = 2 ∧ a3 = 3 ∧ a4 = 4 := by decide

private lemma zmod5_check_014_a1 :
    ∀ a1 : ZMod 5, a1 ≠ 0 → a1 ∈ ({0, 1, 4} : Finset (ZMod 5)) → a1 = 1 ∨ a1 = 4 := by decide

private lemma zmod5_check_014_id :
    ∀ a2 a3 a4 : ZMod 5,
      a2 ≠ 0 → a3 ≠ 0 → a4 ≠ 0 → a2 ≠ 1 → a3 ≠ 1 → a4 ≠ 1 →
      a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      a4 ∈ ({0, 1, 4} : Finset (ZMod 5)) →
      a2 - 1 ∈ ({0, 1, 4} : Finset (ZMod 5)) →
      a2 = 2 ∧ a3 = 3 ∧ a4 = 4 := by decide

private lemma zmod5_check_014_neg :
    ∀ a2 a3 a4 : ZMod 5,
      a2 ≠ 0 → a3 ≠ 0 → a4 ≠ 0 → a2 ≠ 4 → a3 ≠ 4 → a4 ≠ 4 →
      a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      a4 ∈ ({0, 1, 4} : Finset (ZMod 5)) →
      a2 - 4 ∈ ({0, 1, 4} : Finset (ZMod 5)) →
      a2 = 3 ∧ a3 = 2 ∧ a4 = 1 := by decide

private lemma zmod5_aut_of_fix0_034 (g : Equiv.Perm (ZMod 5)) (hg0 : g 0 = 0)
    (hadj : ∀ x y : ZMod 5, g y - g x ∈ ({0, 3, 4} : Finset (ZMod 5)) ↔
      y - x ∈ ({0, 3, 4} : Finset (ZMod 5))) :
    ∀ x : ZMod 5, g x = x := by
  have hne0 (x : ZMod 5) (hx : x ≠ 0) : g x ≠ 0 := fun h ↦ hx (g.injective (h.trans hg0.symm))
  have hne (x y : ZMod 5) (hxy : x ≠ y) : g x ≠ g y := fun h ↦ hxy (g.injective h)
  have h03 : g 3 ∈ ({0, 3, 4} : Finset (ZMod 5)) := by
    have h := (hadj 0 3).mpr (by decide); rwa [hg0, sub_zero] at h
  have h04 : g 4 ∈ ({0, 3, 4} : Finset (ZMod 5)) := by
    have h := (hadj 0 4).mpr (by decide); rwa [hg0, sub_zero] at h
  have h43 : g 3 - g 4 ∈ ({0, 3, 4} : Finset (ZMod 5)) := (hadj 4 3).mpr (by decide)
  have h14 : g 4 - g 1 ∈ ({0, 3, 4} : Finset (ZMod 5)) := (hadj 1 4).mpr (by decide)
  obtain ⟨ha1, ha2, ha3, ha4⟩ := zmod5_check_034 (g 1) (g 2) (g 3) (g 4)
    (hne0 1 (by decide)) (hne0 2 (by decide)) (hne0 3 (by decide)) (hne0 4 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 1 4 (by decide))
    (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide)) h03 h04 h43 h14
  intro x; fin_cases x <;> assumption

private lemma zmod5_aut_of_fix0_014 (g : Equiv.Perm (ZMod 5)) (hg0 : g 0 = 0)
    (hadj : ∀ x y : ZMod 5, g y - g x ∈ ({0, 1, 4} : Finset (ZMod 5)) ↔
      y - x ∈ ({0, 1, 4} : Finset (ZMod 5))) :
    (∀ x : ZMod 5, g x = x) ∨ (∀ x : ZMod 5, g x = -x) := by
  have hne0 (x : ZMod 5) (hx : x ≠ 0) : g x ≠ 0 := fun h ↦ hx (g.injective (h.trans hg0.symm))
  have hne (x y : ZMod 5) (hxy : x ≠ y) : g x ≠ g y := fun h ↦ hxy (g.injective h)
  have h01 : g 1 ∈ ({0, 1, 4} : Finset (ZMod 5)) := by
    have h := (hadj 0 1).mpr (by decide); rwa [hg0, sub_zero] at h
  have h04 : g 4 ∈ ({0, 1, 4} : Finset (ZMod 5)) := by
    have h := (hadj 0 4).mpr (by decide); rwa [hg0, sub_zero] at h
  have h12 : g 2 - g 1 ∈ ({0, 1, 4} : Finset (ZMod 5)) := (hadj 1 2).mpr (by decide)
  rcases zmod5_check_014_a1 (g 1) (hne0 1 (by decide)) h01 with ha1 | ha1
  · rw [ha1] at h12
    obtain ⟨ha2, ha3, ha4⟩ := zmod5_check_014_id (g 2) (g 3) (g 4)
      (hne0 2 (by decide)) (hne0 3 (by decide)) (hne0 4 (by decide))
      (ha1 ▸ hne 2 1 (by decide)) (ha1 ▸ hne 3 1 (by decide)) (ha1 ▸ hne 4 1 (by decide))
      (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide)) h04 h12
    left; intro x; fin_cases x <;> assumption
  · rw [ha1] at h12
    obtain ⟨ha2, ha3, ha4⟩ := zmod5_check_014_neg (g 2) (g 3) (g 4)
      (hne0 2 (by decide)) (hne0 3 (by decide)) (hne0 4 (by decide))
      (ha1 ▸ hne 2 1 (by decide)) (ha1 ▸ hne 3 1 (by decide)) (ha1 ▸ hne 4 1 (by decide))
      (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide)) h04 h12
    right; intro x; fin_cases x
    · exact hg0.trans (by decide : (0 : ZMod 5) = -0)
    · exact ha1.trans (by decide : (4 : ZMod 5) = -1)
    · exact ha2.trans (by decide : (3 : ZMod 5) = -2)
    · exact ha3.trans (by decide : (2 : ZMod 5) = -3)
    · exact ha4.trans (by decide : (1 : ZMod 5) = -4)

private lemma zmod5_aut_card_034 :
    let S : Set GZ5 := Multiplicative.ofAdd '' (({0, 3, 4} : Finset (ZMod 5)) : Set (ZMod 5))
    Nat.card (digraphAutPermSubgroup (Digraph.cayley GZ5 S)) = 5 := by
  intro S
  have hmemS (z : GZ5) : z ∈ S ↔ z.toAdd ∈ ({0, 3, 4} : Finset (ZMod 5)) :=
    ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hx ↦ ⟨z.toAdd, hx, rfl⟩⟩
  have hsub : digraphAutPermSubgroup (Digraph.cayley GZ5 S) = leftRegSubgroup GZ5 := by
    apply le_antisymm _ (fun σ hσ ↦ (mem_digraphAutPermSubgroup_iff_iso _ _).mpr
      (leftRegSubgroup_le_cayley_aut GZ5 S hσ))
    intro σ hσ; rw [mem_digraphAutPermSubgroup_iff] at hσ
    let τ : Equiv.Perm GZ5 := (leftTrans (σ 1))⁻¹ * σ
    have hτ_aut : permMapDigraph τ (Digraph.cayley GZ5 S) = Digraph.cayley GZ5 S := by
      dsimp [τ]; rw [permMapDigraph_mul, hσ]
      exact (mem_digraphAutPermSubgroup_iff_iso _ _).mpr
        (leftRegSubgroup_le_cayley_aut GZ5 S ⟨(σ 1)⁻¹, by ext x; rfl⟩)
    have hτ_adj (x y : GZ5) : (τ x)⁻¹ * τ y ∈ S ↔ x⁻¹ * y ∈ S := by
      have h := congrFun (congrFun (Digraph.ext_iff.mp hτ_aut) (τ x)) (τ y)
      rw [eq_iff_iff, permMapDigraph_adj_apply, Digraph.cayley_adj, Digraph.cayley_adj] at h
      exact h.symm
    let g : Equiv.Perm (ZMod 5) :=
      (Multiplicative.ofAdd.trans τ).trans Multiplicative.toAdd
    have hg0 : g 0 = 0 := by
      have hτ1_val : τ 1 = 1 := by
        change (σ 1)⁻¹ * σ 1 = 1; exact inv_mul_cancel _
      exact congrArg Multiplicative.toAdd hτ1_val
    have hg_id : ∀ x : ZMod 5, g x = x := zmod5_aut_of_fix0_034 g hg0 (fun x y ↦ by
      have h := hτ_adj (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      rw [hmemS, hmemS] at h
      change (-(g x) + g y) ∈ ({0, 3, 4} : Finset (ZMod 5)) ↔
        (-x + y) ∈ ({0, 3, 4} : Finset (ZMod 5)) at h
      rwa [add_comm (-g x), ← sub_eq_add_neg, add_comm (-x), ← sub_eq_add_neg] at h)
    have hτ1 : τ = 1 := by ext x; apply Multiplicative.toAdd.injective; exact hg_id x.toAdd
    refine ⟨σ 1, ?_⟩
    have hmul : leftTrans (σ 1) * τ = σ := by dsimp [τ]; group
    rw [hτ1, mul_one] at hmul; exact hmul
  rw [hsub, Nat.card_congr (mulEquivLeftRegSubgroup GZ5).symm.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma zmod5_aut_card_014 :
    let S' : Set GZ5 := Multiplicative.ofAdd '' (({0, 1, 4} : Finset (ZMod 5)) : Set (ZMod 5))
    Nat.card (digraphAutPermSubgroup (Digraph.cayley GZ5 S')) = 10 := by
  intro S'
  have hmemS' (z : GZ5) : z ∈ S' ↔ z.toAdd ∈ ({0, 1, 4} : Finset (ZMod 5)) :=
    ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hx ↦ ⟨z.toAdd, hx, rfl⟩⟩
  let invPerm : Equiv.Perm GZ5 := MulAut.toPerm GZ5 (commInvMulAut GZ5)
  have hinv_apply (x : GZ5) : invPerm x = x⁻¹ := rfl
  have hinv_mem : invPerm ∈ digraphAutPermSubgroup (Digraph.cayley GZ5 S') := by
    rw [mem_digraphAutPermSubgroup_iff, permMapDigraph_mulAut_cayley, cayley_eq_cayley_iff]
    ext z; rw [hmemS']
    have hneg : ∀ x : ZMod 5, -x ∈ ({0, 1, 4} : Finset (ZMod 5)) ↔
        x ∈ ({0, 1, 4} : Finset (ZMod 5)) := by decide
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact (hneg y.toAdd).mpr ((hmemS' y).mp hy),
      fun hz ↦ ⟨z⁻¹, (hmemS' z⁻¹).mpr ((hneg z.toAdd).mpr hz), inv_inv z⟩⟩
  let efun : ZMod 2 × GZ5 → Equiv.Perm GZ5 := fun p ↦
    leftTrans p.2 * (if p.1 = 0 then 1 else invPerm)
  have hefun_mem (p : ZMod 2 × GZ5) :
      efun p ∈ digraphAutPermSubgroup (Digraph.cayley GZ5 S') := by
    refine mul_mem ((mem_digraphAutPermSubgroup_iff_iso _ _).mpr
      (leftRegSubgroup_le_cayley_aut GZ5 S' ⟨p.2, rfl⟩)) ?_
    split_ifs
    · exact one_mem _
    · exact hinv_mem
  let toAut : ZMod 2 × GZ5 → digraphAutPermSubgroup (Digraph.cayley GZ5 S') :=
    fun p ↦ ⟨efun p, hefun_mem p⟩
  have hbij : Function.Bijective toAut := by
    constructor
    · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
      have hperm := congrArg Subtype.val heq
      have h1 := Equiv.congr_fun hperm 1
      have hx : x₁ = x₂ := by
        rcases zmodTwo_cases i₁ with rfl | rfl <;> rcases zmodTwo_cases i₂ with rfl | rfl <;>
          simpa [toAut, efun, hinv_apply, one_ne_zero] using h1
      subst hx
      have hg := Equiv.congr_fun hperm (Multiplicative.ofAdd (1 : ZMod 5))
      rcases zmodTwo_cases i₁ with rfl | rfl <;> rcases zmodTwo_cases i₂ with rfl | rfl
      · rfl
      · exfalso
        have hg' : x₁ * Multiplicative.ofAdd (1 : ZMod 5) =
            x₁ * (Multiplicative.ofAdd (1 : ZMod 5))⁻¹ := by
          simpa [toAut, efun, hinv_apply, one_ne_zero] using hg
        exact absurd (congrArg Multiplicative.toAdd (mul_left_cancel hg')) (by decide)
      · exfalso
        have hg' : x₁ * (Multiplicative.ofAdd (1 : ZMod 5))⁻¹ =
            x₁ * Multiplicative.ofAdd (1 : ZMod 5) := by
          simpa [toAut, efun, hinv_apply, one_ne_zero] using hg
        exact absurd (congrArg Multiplicative.toAdd (mul_left_cancel hg')) (by decide)
      · rfl
    · rintro ⟨σ, hσ⟩; rw [mem_digraphAutPermSubgroup_iff] at hσ
      let τ : Equiv.Perm GZ5 := (leftTrans (σ 1))⁻¹ * σ
      have hτ_aut : permMapDigraph τ (Digraph.cayley GZ5 S') = Digraph.cayley GZ5 S' := by
        dsimp [τ]; rw [permMapDigraph_mul, hσ]
        exact (mem_digraphAutPermSubgroup_iff_iso _ _).mpr
          (leftRegSubgroup_le_cayley_aut GZ5 S' ⟨(σ 1)⁻¹, by ext x; rfl⟩)
      have hτ_adj (x y : GZ5) : (τ x)⁻¹ * τ y ∈ S' ↔ x⁻¹ * y ∈ S' := by
        have h := congrFun (congrFun (Digraph.ext_iff.mp hτ_aut) (τ x)) (τ y)
        rw [eq_iff_iff, permMapDigraph_adj_apply, Digraph.cayley_adj, Digraph.cayley_adj] at h
        exact h.symm
      let g : Equiv.Perm (ZMod 5) :=
        (Multiplicative.ofAdd.trans τ).trans Multiplicative.toAdd
      have hg0 : g 0 = 0 := by
        have hτ1_val : τ 1 = 1 := by
          change (σ 1)⁻¹ * σ 1 = 1; exact inv_mul_cancel _
        exact congrArg Multiplicative.toAdd hτ1_val
      have hσ_eq : σ = leftTrans (σ 1) * τ := by dsimp [τ]; group
      rcases zmod5_aut_of_fix0_014 g hg0 (fun x y ↦ by
        have h := hτ_adj (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
        rw [hmemS', hmemS'] at h
        change (-(g x) + g y) ∈ ({0, 1, 4} : Finset (ZMod 5)) ↔
          (-x + y) ∈ ({0, 1, 4} : Finset (ZMod 5)) at h
        rwa [add_comm (-g x), ← sub_eq_add_neg, add_comm (-x), ← sub_eq_add_neg] at h) with
        hid | hneg
      · refine ⟨(0, σ 1), Subtype.ext ?_⟩
        have hτ1 : τ = 1 := by ext x; apply Multiplicative.toAdd.injective; exact hid x.toAdd
        dsimp only [toAut, efun]
        simp only [ite_true]
        rw [hτ1] at hσ_eq
        exact hσ_eq.symm
      · refine ⟨(1, σ 1), Subtype.ext ?_⟩
        have hτinv : τ = invPerm := by
          ext x; apply Multiplicative.toAdd.injective; exact hneg x.toAdd
        dsimp only [toAut, efun]
        simp only [one_ne_zero, ite_false]
        rw [hτinv] at hσ_eq
        exact hσ_eq.symm
  rw [Nat.card_congr (Equiv.ofBijective toAut hbij).symm, Nat.card_prod, Nat.card_zmod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- **Counterexample to Unshifted Semidirect ABCI Reduction and Missing `{1}`**: on
`A = Multiplicative (ZMod 5)` with `S = {0, 3, 4}` and `a = 1` (so `S * {a} = {0, 1, 4}`):
1. `1 ∉ {σ | ∃ t ∈ ({1} : Set (Equiv.Perm A)), σ = haarLiftPerm t * (haarRightUpper a)⁻¹}`,
   showing that adjoining `{1}` is needed for basepoint normalization when `a ≠ 1`;
2. `|Aut(Cay(A, S))| = 5 ≠ 10 = |Aut(Cay(A, S * {a}))|`, so
   `(haarCayleySemidirectSubgroup A S).map (MulAut.conj (haarRightUpper a)).toMonoidHom ≠
   haarCayleySemidirectSubgroup A (S * {a})`. -/
theorem lemma_4_10_sign_and_one_counterexample :
    let A := Multiplicative (ZMod 5)
    let S : Set A := Multiplicative.ofAdd '' (({0, 3, 4} : Finset (ZMod 5)) : Set (ZMod 5))
    let a : A := Multiplicative.ofAdd 1
    (1 : Equiv.Perm (ZMod 2 × A)) ∉
        {σ : Equiv.Perm (ZMod 2 × A) |
          ∃ t ∈ ({1} : Set (Equiv.Perm A)), σ = haarLiftPerm t * (haarRightUpper a)⁻¹} ∧
      Nat.card (digraphAutPermSubgroup (Digraph.cayley A S)) = 5 ∧
      Nat.card (digraphAutPermSubgroup (Digraph.cayley A (S * {a}))) = 10 ∧
      (haarCayleySemidirectSubgroup A S).map (MulAut.conj (haarRightUpper a)).toMonoidHom ≠
        haarCayleySemidirectSubgroup A (S * {a}) := by
  intro A S a
  have hSa : S * {a} = Multiplicative.ofAdd '' (({0, 1, 4} : Finset (ZMod 5)) : Set (ZMod 5)) := by
    ext z; simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, rfl, rfl⟩
      refine ⟨x + 1, ?_, by rw [ofAdd_add]⟩; revert x hx; decide
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Multiplicative.ofAdd (y - 1), ⟨y - 1, ?_, rfl⟩, a, rfl, ?_⟩
      · revert y hy; decide
      · rw [← ofAdd_add, sub_add_cancel]
  have hnot1 : (1 : Equiv.Perm (ZMod 2 × A)) ∉
      {σ : Equiv.Perm (ZMod 2 × A) |
        ∃ t ∈ ({1} : Set (Equiv.Perm A)), σ = haarLiftPerm t * (haarRightUpper a)⁻¹} := by
    rintro ⟨t, ht, heq⟩; rw [Set.mem_singleton_iff] at ht; subst ht
    have h1 : haarLiftPerm (1 : Equiv.Perm A) = 1 := map_one (haarLiftPermHom A)
    rw [h1, one_mul] at heq
    have hval := congrArg (fun p : ZMod 2 × A ↦ p.2.toAdd) (Equiv.congr_fun heq (1, 1))
    simp only [Equiv.Perm.one_apply, haarRightUpper_inv, haarRightUpper_apply_one, inv_inv,
      one_mul] at hval
    exact absurd hval (by decide)
  have hc1 : Nat.card (digraphAutPermSubgroup (Digraph.cayley A S)) = 5 := zmod5_aut_card_034
  have hc2 : Nat.card (digraphAutPermSubgroup (Digraph.cayley A (S * {a}))) = 10 := by
    rw [hSa]; exact zmod5_aut_card_014
  have hne : (haarCayleySemidirectSubgroup A S).map (MulAut.conj (haarRightUpper a)).toMonoidHom ≠
      haarCayleySemidirectSubgroup A (S * {a}) := by
    intro heq
    have hcard_eq : Nat.card ↥((haarCayleySemidirectSubgroup A S).map
        (MulAut.conj (haarRightUpper a)).toMonoidHom) =
        Nat.card ↥(haarCayleySemidirectSubgroup A (S * {a})) := by rw [heq]
    have hconj_card : Nat.card ↥((haarCayleySemidirectSubgroup A S).map
        (MulAut.conj (haarRightUpper a)).toMonoidHom) =
        Nat.card ↥(haarCayleySemidirectSubgroup A S) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj _).injective).symm.toEquiv
    rw [hconj_card, natCard_haarCayleySemidirectSubgroup, natCard_haarCayleySemidirectSubgroup,
      hc1, hc2] at hcard_eq
    omega
  exact ⟨hnot1, hc1, hc2, hne⟩

end Case3SemidirectReduction

end Papers.arxiv_2411_07652
