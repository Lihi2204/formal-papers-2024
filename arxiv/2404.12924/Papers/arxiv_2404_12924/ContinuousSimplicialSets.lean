module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Tataru, "Partial orders are the free
   conservative cocompletion of total orders", arXiv:2404.12924,
   https://arxiv.org/abs/2404.12924, DOI: https://doi.org/10.70930/tac/10wg15rg. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import Papers.arxiv_2404_12924.CocontinuityAndDensity
public import Papers.arxiv_2404_12924.SimplexColimitDiagrams

/-!
# Continuous Simplicial Sets and Equivalence with Posets

Formalizes the reconstruction and equivalence portion of the second half of Section 3 of Calin
Tataru's paper *"Partial orders are the free conservative cocompletion of total orders"*
(`arXiv:2404.12924`, `Posets.tex` lines 382–625), inside `namespace Papers.arxiv_2404_12924`:

1. **Reconstruction of the poset from a continuous simplicial set**: for any `X : SSet.{w}`
   preserving the generating colimit cocones of `SimplexColimitDiagrams` (in particular, any `X`
   satisfying `Presheaf.IsContinuousOfSize.{0, 0, w} SimplexCategory X`):
   - `sset_edgeEndpoints_injective_of_isLimitRel`: `⟨d₁, d₀⟩ : X₁ → X₀ × X₀` is injective
     (`lma:relation`), inducing the edge relation `ssetEdgeRel X x y`.
   - `sset_isStrictSegal_of_isLimitSpine` and `ssetSimplexEquivChain`: `Xₙ` is canonically
     equivalent to length-`n` chains `(x₀, ..., xₙ) ∈ X₀^{n+1}` with `xᵢ ≤_X xᵢ₊₁`
     (`lma:chains`), and faces/degeneracies act by dropping/duplicating vertices
     (`lma:transitivity`, `lma:reflexivity`).
   - `posetOfContinuous`: `(X₀, ≤_X)` is a partial order (`PartOrd.{w}`) satisfying reflexivity
     (`lma:reflexivity`), transitivity (`lma:transitivity`), and antisymmetry (`lma:antisymmetry`).
2. **Nerve equivalence and Kelly generation**: constructs the natural isomorphism
   `nervePosetIsoOfIsContinuous` (`PartOrd.nerveFunctor.obj (posetOfContinuous X hX) ≅ X`),
   proves `simplexColimitCoconeFamily_isContinuous_eq` (the countable family generates all
   `Presheaf.IsContinuous SimplexCategory`), and exhibits the equivalence
   `equivalenceContinuousPresheaf`.

## Main declarations

- `Papers.arxiv_2404_12924.ssetEdgeRel`,
  `Papers.arxiv_2404_12924.sset_edgeEndpoints_injective_of_isLimitRel`,
  `Papers.arxiv_2404_12924.sset_isStrictSegal_of_isLimitSpine`,
  `Papers.arxiv_2404_12924.ssetSimplexEquivChain`,
  `Papers.arxiv_2404_12924.posetOfContinuous`,
  `Papers.arxiv_2404_12924.nervePosetIsoOfIsContinuous`: poset reconstruction and essential
  surjectivity of the nerve onto continuous simplicial sets.
- `Papers.arxiv_2404_12924.simplexColimitCoconeFamily_isContinuous_eq`,
  `Papers.arxiv_2404_12924.continuousNerveFunctor`,
  `Papers.arxiv_2404_12924.equivalenceContinuousPresheaf`,
  `Papers.arxiv_2404_12924.toPartOrdCompEquivalenceIso`: Kelly generation and the equivalence
  `Pos ≃ [Δᵒᵖ, Set]_cts`.

## Source correspondence

Corresponds to `Posets.tex` (`arXiv:2404.12924`, lines 382–625):
- `\label{lma:relation}`: `sset_edgeEndpoints_injective_of_isLimitRel`.
- `\label{lma:chains}`: `spineCocone`,
  `sset_isStrictSegal_of_isLimitSpine`, `ssetSimplexEquivChain`.
- `\label{lma:transitivity}`: `transCocone`, `ssetEdgeRel_trans`, `δ_ssetSimplexEquivChain`.
- `\label{lma:reflexivity}`: `ssetEdgeRel_refl`, `σ_ssetSimplexEquivChain`.
- `\label{lma:antisymmetry}`: `antiCocone`, `ssetEdgeRel_antisymm`.
- Proposition (`≤_X` is a partial order): `posetOfContinuous`.
- Theorem (`N : Pos → [Δᵒᵖ, Set]_cts` is an equivalence): `nervePosetIsoOfIsContinuous`,
  `equivalenceContinuousPresheaf`.

## Formalization Notes

See `SimplexColimitDiagrams.lean`, `MainTheorem.lean`, and `README.md#formalization-notes` for the
`X_0^n` exponent
(`Posets.tex` line 432), `\delta_1` vs `\delta_0` leg (lines 474 and 481), and degeneracy tuple
indexing (line 579).
-/

public section

namespace Papers.arxiv_2404_12924

open CategoryTheory CategoryTheory.Limits Opposite

open scoped Simplicial Papers.arxiv_2404_12924

universe w u

section ContinuousSSetReconstruction

/-- Binary edge relation on vertices `X _⦋0⦌` of a simplicial set `X`: `x ≤_X y` iff there
exists a `1`-simplex `e : X _⦋1⦌` with source `d₁ e = x` and target `d₀ e = y`. -/
def ssetEdgeRel (X : SSet.{w}) (x y : X _⦋0⦌) : Prop :=
  ∃ e : X _⦋1⦌, X.δ (1 : Fin 2) e = x ∧ X.δ (0 : Fin 2) e = y

/-- Definitional unfolding of `ssetEdgeRel`. -/
theorem ssetEdgeRel_def (X : SSet.{w}) (x y : X _⦋0⦌) :
    ssetEdgeRel X x y = ∃ e : X _⦋1⦌, X.δ (1 : Fin 2) e = x ∧ X.δ (0 : Fin 2) e = y :=
  (rfl)

/-- Characterization of `ssetEdgeRel`. -/
@[simp, grind =]
theorem ssetEdgeRel_iff (X : SSet.{w}) (x y : X _⦋0⦌) :
    ssetEdgeRel X x y ↔ ∃ e : X _⦋1⦌, X.δ (1 : Fin 2) e = x ∧ X.δ (0 : Fin 2) e = y :=
  Iff.rfl

private def relSectionVal (X : SSet.{w}) (v0 v1 : X _⦋0⦌) (eL eR : X _⦋1⦌) :
    (u : RelShapeᵒᵖ) → (relDiagram.op ⋙ X).obj u
  | ⟨.v0⟩ => v0
  | ⟨.v1⟩ => v1
  | ⟨.eL⟩ => eL
  | ⟨.eR⟩ => eR

/-- **Lemma (`lma:relation`)**: whenever `X : SSet.{w}` maps `relCocone` to a limit cone in
`Type w`, the endpoint map `⟨d₁, d₀⟩ : X₁ → X₀ × X₀` is injective. -/
theorem sset_edgeEndpoints_injective_of_isLimitRel (X : SSet.{w})
    (hRel : Nonempty (IsLimit (X.mapCone relCocone.op))) :
    Function.Injective (fun e : X _⦋1⦌ ↦ (X.δ (1 : Fin 2) e, X.δ (0 : Fin 2) e)) := by
  intro e₁ e₂ he
  obtain ⟨h₁, h₀⟩ := Prod.ext_iff.mp he
  obtain ⟨hl⟩ := hRel
  have hbij := (Types.isLimit_iff_bijective_sectionOfCone
    (X.mapCone relCocone.op)).mp ⟨hl⟩
  let s : (relDiagram.op ⋙ X).sections :=
    { val := relSectionVal X (X.δ (1 : Fin 2) e₁) (X.δ (0 : Fin 2) e₁) e₁ e₂
      property := fun {a b} f ↦ by
        rcases a with ⟨a⟩
        rcases b with ⟨b⟩
        have hf := leOfHom f.unop
        rcases hf with rfl | ⟨hb, ha⟩
        · have heq : f = 𝟙 _ := Subsingleton.elim _ _
          rw [heq]
          simp
        · rcases hb with rfl | rfl <;> rcases ha with rfl | rfl
          · change X.δ (1 : Fin 2) e₁ = X.δ (1 : Fin 2) e₁
            rfl
          · change X.δ (1 : Fin 2) e₂ = X.δ (1 : Fin 2) e₁
            exact h₁.symm
          · change X.δ (0 : Fin 2) e₁ = X.δ (0 : Fin 2) e₁
            rfl
          · change X.δ (0 : Fin 2) e₂ = X.δ (0 : Fin 2) e₁
            exact h₀.symm }
  obtain ⟨e, hesec⟩ := hbij.2 s
  have heL : e = e₁ := by
    have hL := congrFun (congrArg Subtype.val hesec) (op .eL)
    change X.map (𝟙 ⦋1⦌).op e = e₁ at hL
    rw [op_id, CategoryTheory.Functor.map_id] at hL
    exact hL
  have heR : e = e₂ := by
    have hR := congrFun (congrArg Subtype.val hesec) (op .eR)
    change X.map (𝟙 ⦋1⦌).op e = e₂ at hR
    rw [op_id, CategoryTheory.Functor.map_id] at hR
    exact hR
  exact heL.symm.trans heR

private def spineSectionVal (X : SSet.{w}) {n : ℕ} (p : X.Path (n + 2)) :
    (u : (SpineShape n)ᵒᵖ) → ((spineDiagram n).op ⋙ X).obj u
  | ⟨.edge i⟩ => p.arrow i
  | ⟨.vert j⟩ => p.vertex j.castSucc.succ

/-- Every `X : SSet.{w}` sending `spineCocone n` (`∀ n : ℕ`) to limit cones in `Type w`
satisfies the strict Segal condition `X.IsStrictSegal`. -/
theorem sset_isStrictSegal_of_isLimitSpine (X : SSet.{w})
    (hSpine : ∀ n : ℕ, Nonempty (IsLimit (X.mapCone (spineCocone n).op))) :
    X.IsStrictSegal := by
  refine ⟨fun n ↦ ?_⟩
  rcases n with _ | _ | n
  · refine ⟨fun x y h ↦ ?_, fun p ↦ ⟨p.vertex 0, ?_⟩⟩
    · have hv := SSet.Path.congr_vertex h 0
      simpa [SSet.spine_vertex] using hv
    · refine SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.elim0 i)
      fin_cases i
      simp [SSet.spine_vertex]
  · refine ⟨fun x y h ↦ ?_, fun p ↦ ⟨p.arrow 0, ?_⟩⟩
    · have ha := SSet.Path.congr_arrow h 0
      simpa [SSet.spine_arrow] using ha
    · refine SSet.Path.ext' fun i ↦ ?_
      fin_cases i
      simp [SSet.spine_arrow]
  · obtain ⟨hl⟩ := hSpine n
    have hbij := (Types.isLimit_iff_bijective_sectionOfCone
      (X.mapCone (spineCocone n).op)).mp ⟨hl⟩
    refine ⟨fun x y h ↦ hbij.1 (Subtype.ext (funext fun ⟨k⟩ ↦ ?_)), fun p ↦ ?_⟩
    · cases k with
      | edge i =>
        have ha := SSet.Path.congr_arrow h i
        change X.map (SimplexCategory.mkOfSucc i).op x =
          X.map (SimplexCategory.mkOfSucc i).op y
        exact ha
      | vert j =>
        have hv := SSet.Path.congr_vertex h j.castSucc.succ
        change X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j.castSucc.succ).op x =
          X.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j.castSucc.succ).op y
        exact hv
    · let s : ((spineDiagram n).op ⋙ X).sections :=
        { val := spineSectionVal X p
          property := fun {a b} f ↦ by
            rcases a with ⟨a⟩
            rcases b with ⟨b⟩
            have hf := leOfHom f.unop
            rcases hf with rfl | ⟨j, rfl, ha⟩
            · have heq : f = 𝟙 _ := Subsingleton.elim _ _
              rw [heq]
              simp
            · rcases ha with rfl | rfl
              · have hmap : (spineDiagram n).map f.unop = SimplexCategory.δ (0 : Fin 2) :=
                  ite_eq_left_of_eq_true _ _ (eq_true rfl)
                change X.map ((spineDiagram n).map f.unop).op (p.arrow j.castSucc) =
                  p.vertex j.castSucc.succ
                rw [hmap]
                exact p.arrow_tgt j.castSucc
              · have hne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
                have hmap : (spineDiagram n).map f.unop = SimplexCategory.δ (1 : Fin 2) :=
                  ite_eq_right_of_eq_false _ _ (eq_false hne)
                change X.map ((spineDiagram n).map f.unop).op (p.arrow j.succ) =
                  p.vertex j.castSucc.succ
                rw [hmap]
                exact (p.arrow_src j.succ).trans (congrArg p.vertex (Fin.castSucc_succ j)) }
      obtain ⟨x, hx⟩ := hbij.2 s
      refine ⟨x, ?_⟩
      refine SSet.Path.ext' fun i ↦ ?_
      have hi := congrFun (congrArg Subtype.val hx) (op (.edge i))
      change X.map (SimplexCategory.mkOfSucc i).op x = p.arrow i at hi
      change X.map (SimplexCategory.mkOfSucc i).op x = p.arrow i
      exact hi

/-- Canonical length-`n` edge-chain type `{ x : Fin (n + 1) → X _⦋0⦌ // ∀ i : Fin n,
ssetEdgeRel X (x i.castSucc) (x i.succ) }` (`lma:chains`). -/
abbrev SSetChain (X : SSet.{w}) (n : ℕ) : Type w :=
  { x : Fin (n + 1) → X _⦋0⦌ // ∀ i : Fin n, ssetEdgeRel X (x i.castSucc) (x i.succ) }

/-- **Lemma (`lma:chains`)**: whenever `X` preserves `relCocone` and `spineCocone`, `X _⦋n⦌`
is canonically equivalent to `SSetChain X n` via vertex evaluation. -/
noncomputable def ssetSimplexEquivChain (X : SSet.{w})
    (hRel : Nonempty (IsLimit (X.mapCone relCocone.op)))
    (hSpine : ∀ n : ℕ, Nonempty (IsLimit (X.mapCone (spineCocone n).op)))
    (n : ℕ) :
    X _⦋n⦌ ≃ SSetChain X n :=
  have _ : X.IsStrictSegal := sset_isStrictSegal_of_isLimitSpine X hSpine
  let sx := SSet.StrictSegal.ofIsStrictSegal X
  let toPath (c : SSetChain X n) : X.Path n :=
    { vertex := c.1
      arrow := fun i ↦ (c.2 i).choose
      arrow_src := fun i ↦ (c.2 i).choose_spec.1
      arrow_tgt := fun i ↦ (c.2 i).choose_spec.2 }
  { toFun := fun s ↦
      ⟨fun i ↦ X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op s, fun i ↦
        ⟨X.map (SimplexCategory.mkOfSucc i).op s,
          by
            rw [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp,
              SimplexCategory.δ_one_mkOfSucc],
          by
            rw [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp,
              SimplexCategory.δ_zero_mkOfSucc]⟩⟩
    invFun := fun c ↦ sx.spineToSimplex (toPath c)
    left_inv := fun s ↦ by
      apply sx.spineInjective
      refine SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · change (X.spine n (sx.spineToSimplex (toPath _))).vertex i = (X.spine n s).vertex i
        rw [sx.spine_spineToSimplex_apply]
        rfl
      · apply sset_edgeEndpoints_injective_of_isLimitRel X hRel
        refine Prod.ext ?_ ?_
        · change X.δ (1 : Fin 2) ((X.spine n (sx.spineToSimplex (toPath _))).arrow i) =
            X.δ (1 : Fin 2) ((X.spine n s).arrow i)
          rw [SSet.Path.arrow_src, SSet.Path.arrow_src, sx.spine_spineToSimplex_apply]
          rfl
        · change X.δ (0 : Fin 2) ((X.spine n (sx.spineToSimplex (toPath _))).arrow i) =
            X.δ (0 : Fin 2) ((X.spine n s).arrow i)
          rw [SSet.Path.arrow_tgt, SSet.Path.arrow_tgt, sx.spine_spineToSimplex_apply]
          rfl
    right_inv := fun c ↦ by
      ext i
      exact sx.spineToSimplex_vertex i (toPath c) }

/-- Explicit vertex action of `X.δ i` under `ssetSimplexEquivChain` (`lma:transitivity`). -/
theorem δ_ssetSimplexEquivChain (X : SSet.{w})
    (hRel : Nonempty (IsLimit (X.mapCone relCocone.op)))
    (hSpine : ∀ m : ℕ, Nonempty (IsLimit (X.mapCone (spineCocone m).op)))
    {n : ℕ} (i : Fin (n + 2)) (s : X _⦋n + 1⦌) (k : Fin (n + 1)) :
    (ssetSimplexEquivChain X hRel hSpine n (X.δ i s)).1 k =
      (ssetSimplexEquivChain X hRel hSpine (n + 1) s).1 (i.succAbove k) := by
  dsimp [ssetSimplexEquivChain]
  rw [SimplicialObject.δ_def, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  rfl

/-- Explicit vertex action of `X.σ i` under `ssetSimplexEquivChain` (`lma:reflexivity`). -/
theorem σ_ssetSimplexEquivChain (X : SSet.{w})
    (hRel : Nonempty (IsLimit (X.mapCone relCocone.op)))
    (hSpine : ∀ m : ℕ, Nonempty (IsLimit (X.mapCone (spineCocone m).op)))
    {n : ℕ} (i : Fin (n + 1)) (s : X _⦋n⦌) (k : Fin (n + 2)) :
    (ssetSimplexEquivChain X hRel hSpine (n + 1) (X.σ i s)).1 k =
      (ssetSimplexEquivChain X hRel hSpine n s).1 (i.predAbove k) := by
  dsimp [ssetSimplexEquivChain]
  rw [SimplicialObject.σ_def, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
  rfl

/-- **Lemma (`lma:reflexivity`)**: for every simplicial set `X`, `ssetEdgeRel X` is reflexive,
witnessed by `X.σ 0`. -/
theorem ssetEdgeRel_refl (X : SSet.{w}) (x : X _⦋0⦌) : ssetEdgeRel X x x :=
  ⟨X.σ (0 : Fin 1) x, SSet.δ_comp_σ_succ_apply 0 x, SSet.δ_comp_σ_self_apply 0 x⟩

/-- **Lemma (`lma:transitivity`)**: whenever `X` preserves `relCocone` and `spineCocone`,
`ssetEdgeRel X` is transitive, witnessed by `X.δ 1` on `X _⦋2⦌`. -/
theorem ssetEdgeRel_trans (X : SSet.{w})
    (hRel : Nonempty (IsLimit (X.mapCone relCocone.op)))
    (hSpine : ∀ n : ℕ, Nonempty (IsLimit (X.mapCone (spineCocone n).op)))
    {x y z : X _⦋0⦌} (hxy : ssetEdgeRel X x y) (hyz : ssetEdgeRel X y z) :
    ssetEdgeRel X x z := by
  let c : SSetChain X 2 :=
    ⟨![x, y, z], fun i ↦ by
      fin_cases i
      · exact hxy
      · exact hyz⟩
  let τ : X _⦋2⦌ := (ssetSimplexEquivChain X hRel hSpine 2).symm c
  refine ⟨X.δ (1 : Fin 3) τ, ?_, ?_⟩
  · have h1 := δ_ssetSimplexEquivChain X hRel hSpine (1 : Fin 3) τ (0 : Fin 2)
    have hc : (ssetSimplexEquivChain X hRel hSpine 2 τ).1 0 = x :=
      congrFun (congrArg Subtype.val
        ((ssetSimplexEquivChain X hRel hSpine 2).apply_symm_apply c)) 0
    have hd1 : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (X.δ (1 : Fin 3) τ) =
        X.δ (1 : Fin 2) (X.δ (1 : Fin 3) τ) := by
      change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (X.δ (1 : Fin 3) τ) =
        X.map (SimplexCategory.δ (1 : Fin 2)).op (X.δ (1 : Fin 3) τ)
      rw [SimplexCategory.δ_one_eq_const]
    simpa [ssetSimplexEquivChain, ← hd1] using h1.trans hc
  · have h0 := δ_ssetSimplexEquivChain X hRel hSpine (1 : Fin 3) τ (1 : Fin 2)
    have hc : (ssetSimplexEquivChain X hRel hSpine 2 τ).1 2 = z :=
      congrFun (congrArg Subtype.val
        ((ssetSimplexEquivChain X hRel hSpine 2).apply_symm_apply c)) 2
    have hd0 : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (X.δ (1 : Fin 3) τ) =
        X.δ (0 : Fin 2) (X.δ (1 : Fin 3) τ) := by
      change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (X.δ (1 : Fin 3) τ) =
        X.map (SimplexCategory.δ (0 : Fin 2)).op (X.δ (1 : Fin 3) τ)
      rw [SimplexCategory.δ_zero_eq_const]
    simpa [ssetSimplexEquivChain, ← hd0] using h0.trans hc

private def antiSectionVal (X : SSet.{w}) (x y : X _⦋0⦌) (e₁ e₂ : X _⦋1⦌) :
    (u : RelShapeᵒᵖ) → (antiDiagram.op ⋙ X).obj u
  | ⟨.v0⟩ => x
  | ⟨.v1⟩ => y
  | ⟨.eL⟩ => e₁
  | ⟨.eR⟩ => e₂

/-- **Lemma (`lma:antisymmetry`)**: whenever `X : SSet.{w}` maps `antiCocone` to a limit cone in
`Type w`, `ssetEdgeRel X` is antisymmetric. -/
theorem ssetEdgeRel_antisymm (X : SSet.{w})
    (hAnti : Nonempty (IsLimit (X.mapCone antiCocone.op)))
    {x y : X _⦋0⦌} (hxy : ssetEdgeRel X x y) (hyx : ssetEdgeRel X y x) :
    x = y := by
  obtain ⟨e₁, h1x, h1y⟩ := hxy
  obtain ⟨e₂, h2y, h2x⟩ := hyx
  obtain ⟨hl⟩ := hAnti
  have hbij := (Types.isLimit_iff_bijective_sectionOfCone
    (X.mapCone antiCocone.op)).mp ⟨hl⟩
  let s : (antiDiagram.op ⋙ X).sections :=
    { val := antiSectionVal X x y e₁ e₂
      property := fun {a b} f ↦ by
        rcases a with ⟨a⟩
        rcases b with ⟨b⟩
        have hf := leOfHom f.unop
        rcases hf with rfl | ⟨hb, ha⟩
        · have heq : f = 𝟙 _ := Subsingleton.elim _ _
          rw [heq]
          simp
        · rcases hb with rfl | rfl <;> rcases ha with rfl | rfl
          · exact h1x
          · exact h2x
          · exact h1y
          · exact h2y }
  obtain ⟨z, hz⟩ := hbij.2 s
  have hzx : z = x := by
    have h0 := congrFun (congrArg Subtype.val hz) (op .v0)
    change X.map (𝟙 ⦋0⦌).op z = x at h0
    rw [op_id, CategoryTheory.Functor.map_id] at h0
    exact h0
  have hzy : z = y := by
    have h1 := congrFun (congrArg Subtype.val hz) (op .v1)
    change X.map (𝟙 ⦋0⦌).op z = y at h1
    rw [op_id, CategoryTheory.Functor.map_id] at h1
    exact h1
  exact hzx.symm.trans hzy

/-- Partial order structure on `X _⦋0⦌` induced from continuous simplicial cones. -/
@[expose, instance_reducible]
def partialOrderOfContinuousCones (X : SSet.{w})
    (hRel : Nonempty (IsLimit (X.mapCone relCocone.op)))
    (hSpine : ∀ n : ℕ, Nonempty (IsLimit (X.mapCone (spineCocone n).op)))
    (hAnti : Nonempty (IsLimit (X.mapCone antiCocone.op))) :
    PartialOrder (X _⦋0⦌) where
  le := ssetEdgeRel X
  le_refl := ssetEdgeRel_refl X
  le_trans _ _ _ := ssetEdgeRel_trans X hRel hSpine
  le_antisymm _ _ := ssetEdgeRel_antisymm X hAnti

/-- Canonical isomorphism `PartOrd.nerveFunctor.obj (X₀, ≤_X) ≅ X` from preservation of the
generating colimit cones. -/
noncomputable def nervePosetIsoOfContinuousCones (X : SSet.{w})
    (hRel : Nonempty (IsLimit (X.mapCone relCocone.op)))
    (hSpine : ∀ n : ℕ, Nonempty (IsLimit (X.mapCone (spineCocone n).op)))
    (hAnti : Nonempty (IsLimit (X.mapCone antiCocone.op))) :
    PartOrd.nerveFunctor.{w}.obj
        (@PartOrd.of (X _⦋0⦌) (partialOrderOfContinuousCones X hRel hSpine hAnti)) ≅ X := by
  let instPO : PartialOrder (X _⦋0⦌) := partialOrderOfContinuousCones X hRel hSpine hAnti
  let P : PartOrd.{w} := @PartOrd.of (X _⦋0⦌) instPO
  let _ : X.IsStrictSegal := sset_isStrictSegal_of_isLimitSpine X hSpine
  let toNerve (n : SimplexCategory) (s : X.obj (op n)) : ComposableArrows P n.len :=
    @Monotone.functor (Fin (n.len + 1)) P _ instPO.toPreorder
      (fun i ↦ X.map (SimplexCategory.const ⦋0⦌ n i).op s)
      (fun i j hij ↦
        ⟨X.map (SimplexCategory.mkOfLe i j hij).op s,
          by
            change X.map (SimplexCategory.δ (1 : Fin 2)).op
              (X.map (SimplexCategory.mkOfLe i j hij).op s) = _
            rw [← Functor.map_comp_apply, ← op_comp]
            have hhom : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe i j hij =
                SimplexCategory.const ⦋0⦌ n i := by
              apply SimplexCategory.Hom.ext_zero_left
              rfl
            rw [hhom],
          by
            change X.map (SimplexCategory.δ (0 : Fin 2)).op
              (X.map (SimplexCategory.mkOfLe i j hij).op s) = _
            rw [← Functor.map_comp_apply, ← op_comp]
            have hhom : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.mkOfLe i j hij =
                SimplexCategory.const ⦋0⦌ n j := by
              apply SimplexCategory.Hom.ext_zero_left
              rfl
            rw [hhom]⟩)
  let eqv (n : SimplexCategory) : (PartOrd.nerveFunctor.{w}.obj P).obj (op n) ≃ X.obj (op n) :=
    Equiv.symm
      { toFun := toNerve n
        invFun := fun c ↦ (ssetSimplexEquivChain X hRel hSpine n.len).symm
          ⟨fun i ↦ c.obj i, fun i ↦ @leOfHom P instPO.toPreorder _ _
            (c.map (homOfLE (Fin.castSucc_le_succ i)))⟩
        left_inv := fun s ↦ by
          apply (ssetSimplexEquivChain X hRel hSpine n.len).injective
          ext i
          exact congrFun (congrArg Subtype.val
            ((ssetSimplexEquivChain X hRel hSpine n.len).apply_symm_apply _)) i
        right_inv := fun c ↦ by
          apply @CategoryTheory.nerve.ext_of_isThin P (Preorder.smallCategory P) _
          ext i
          exact congrFun (congrArg Subtype.val
            ((ssetSimplexEquivChain X hRel hSpine n.len).apply_symm_apply _)) i }
  refine NatIso.ofComponents (fun n ↦ Equiv.toIso (eqv n.unop)) fun {n m} f ↦ ?_
  rcases n with ⟨n⟩
  rcases m with ⟨m⟩
  rcases f with ⟨f⟩
  ext c
  change eqv m (((PartOrd.nerveFunctor.{w}.obj P).map f.op) c) = X.map f.op (eqv n c)
  apply (eqv m).symm.injective
  rw [Equiv.symm_apply_apply]
  apply @CategoryTheory.nerve.ext_of_isThin P (Preorder.smallCategory P) _
  ext i
  change c.obj (f.toOrderHom i) =
    X.map (SimplexCategory.const ⦋0⦌ m i).op (X.map f.op (eqv n c))
  have hc : (eqv n).symm (eqv n c) = c := Equiv.symm_apply_apply _ c
  have hobj : X.map (SimplexCategory.const ⦋0⦌ n (f.toOrderHom i)).op (eqv n c) =
      c.obj (f.toOrderHom i) :=
    congrArg (fun d : ComposableArrows P n.len ↦ d.obj (f.toOrderHom i)) hc
  rw [← hobj, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

/-- The partially ordered set `(X₀, ≤_X)` reconstructed from a continuous simplicial set
`X : SSet.{w}` (`Presheaf.IsContinuousOfSize.{0, 0, w} SimplexCategory X`). -/
def posetOfContinuous (X : SSet.{w})
    (hX : Presheaf.IsContinuousOfSize.{0, 0, w} SimplexCategory X) : PartOrd.{w} :=
  @PartOrd.of (X _⦋0⦌) (partialOrderOfContinuousCones X
    ((Presheaf.isContinuousOfSize_iff _).mp hX _ _ relCocone isColimitRelCocone)
    (fun n ↦ (Presheaf.isContinuousOfSize_iff _).mp hX _ _ (spineCocone n)
      (isColimitSpineCocone n))
    ((Presheaf.isContinuousOfSize_iff _).mp hX _ _ antiCocone isColimitAntiCocone))

/-- Every continuous simplicial set `X : SSet.{w}` is canonically isomorphic to the nerve of
`posetOfContinuous X hX`. -/
noncomputable def nervePosetIsoOfIsContinuous (X : SSet.{w})
    (hX : Presheaf.IsContinuousOfSize.{0, 0, w} SimplexCategory X) :
    PartOrd.nerveFunctor.{w}.obj (posetOfContinuous X hX) ≅ X :=
  nervePosetIsoOfContinuousCones X
    ((Presheaf.isContinuousOfSize_iff _).mp hX _ _ relCocone isColimitRelCocone)
    (fun n ↦ (Presheaf.isContinuousOfSize_iff _).mp hX _ _ (spineCocone n)
      (isColimitSpineCocone n))
    ((Presheaf.isContinuousOfSize_iff _).mp hX _ _ antiCocone isColimitAntiCocone)

end ContinuousSSetReconstruction

section KellyGenerationAndEquivalence

/-- **Kelly Generation for `Δ`**: a simplicial set `X : SSet.{0}` preserves all small colimit
cocones in `SimplexCategory` if and only if it preserves the countable family
`simplexColimitCoconeFamily`. -/
theorem simplexColimitCoconeFamily_isContinuous_eq :
    simplexColimitCoconeFamily.IsContinuous = Presheaf.IsContinuous SimplexCategory := by
  ext X
  rw [simplexColimitCoconeFamily_isContinuous_iff]
  refine ⟨fun ⟨hRel, hAnti, hSpine⟩ ↦ ?_, fun hX ↦ ?_⟩
  · have hiso : PartOrd.nerveFunctor.{0}.obj (@PartOrd.of (X _⦋0⦌)
        (partialOrderOfContinuousCones X hRel hSpine hAnti)) ≅ X :=
      nervePosetIsoOfContinuousCones X hRel hSpine hAnti
    exact (Presheaf.IsContinuous SimplexCategory).prop_of_iso hiso
      (isContinuousOfSize_partOrdNerveFunctor_obj _)
  · exact ⟨(Presheaf.isContinuousOfSize_iff _).mp hX _ _ relCocone isColimitRelCocone,
      (Presheaf.isContinuousOfSize_iff _).mp hX _ _ antiCocone isColimitAntiCocone,
      fun n ↦ (Presheaf.isContinuousOfSize_iff _).mp hX _ _ (spineCocone n)
        (isColimitSpineCocone n)⟩

/-- The continuous nerve functor `PartOrd.{0} ⥤ Presheaf.ContinuousPresheaf SimplexCategory`. -/
def continuousNerveFunctor : PartOrd.{0} ⥤ Presheaf.ContinuousPresheaf SimplexCategory :=
  (Presheaf.IsContinuous SimplexCategory).lift PartOrd.nerveFunctor.{0}
    fun P ↦ isContinuousOfSize_partOrdNerveFunctor_obj P

/-- Composing `continuousNerveFunctor` with the inclusion into `SSet.{0}` equals
`PartOrd.nerveFunctor.{0}`. -/
@[simp]
theorem continuousNerveFunctor_comp_inclusion :
    continuousNerveFunctor ⋙ (Presheaf.IsContinuous SimplexCategory).ι =
      PartOrd.nerveFunctor.{0} :=
  (rfl)

/-- `continuousNerveFunctor` is full. -/
scoped instance instFullContinuousNerveFunctor : continuousNerveFunctor.Full :=
  Functor.Full.of_comp_faithful_iso
    ((Presheaf.IsContinuous SimplexCategory).liftCompιIso PartOrd.nerveFunctor.{0} _)

/-- `continuousNerveFunctor` is faithful. -/
scoped instance instFaithfulContinuousNerveFunctor : continuousNerveFunctor.Faithful :=
  Functor.Faithful.of_comp_iso
    ((Presheaf.IsContinuous SimplexCategory).liftCompιIso PartOrd.nerveFunctor.{0} _)

/-- `continuousNerveFunctor` is essentially surjective onto continuous simplicial sets. -/
scoped instance instEssSurjContinuousNerveFunctor : continuousNerveFunctor.EssSurj where
  mem_essImage X :=
    ⟨posetOfContinuous X.obj X.2,
      ⟨(Presheaf.IsContinuous SimplexCategory).isoMk
        (nervePosetIsoOfIsContinuous X.obj X.2)⟩⟩

/-- `continuousNerveFunctor` is an equivalence of categories. -/
noncomputable scoped instance instIsEquivalenceContinuousNerveFunctor :
    continuousNerveFunctor.IsEquivalence :=
  {}

/-- **Main Equivalence (`Pos ≃ [Δᵒᵖ, Set]_cts`)**: `continuousNerveFunctor` is an equivalence
between `PartOrd.{0}` and `Presheaf.ContinuousPresheaf SimplexCategory`. -/
noncomputable def equivalenceContinuousPresheaf :
    PartOrd.{0} ≌ Presheaf.ContinuousPresheaf SimplexCategory :=
  continuousNerveFunctor.asEquivalence

private noncomputable def toPartOrdCompRestrictedYonedaIso :
    SimplexCategory.toPartOrd.{0} ⋙ Presheaf.restrictedYoneda SimplexCategory.toPartOrd.{0} ≅
      yoneda := by
  let ff := Functor.FullyFaithful.ofFullyFaithful SimplexCategory.toPartOrd.{0}
  refine NatIso.ofComponents
    (fun n ↦ NatIso.ofComponents (fun m ↦ Equiv.toIso ff.homEquiv.symm) fun {m₁ m₂} g ↦ ?_)
    fun f ↦ ?_
  · ext h
    apply ff.map_injective
    change SimplexCategory.toPartOrd.{0}.map
        (ff.homEquiv.symm (SimplexCategory.toPartOrd.{0}.map g.unop ≫ h)) =
      SimplexCategory.toPartOrd.{0}.map (g.unop ≫ ff.homEquiv.symm h)
    rw [Functor.map_comp]
    exact (ff.map_preimage _).trans (congrArg (fun k ↦ _ ≫ k) (ff.map_preimage h).symm)
  · ext m h
    apply ff.map_injective
    change SimplexCategory.toPartOrd.{0}.map
        (ff.homEquiv.symm (h ≫ SimplexCategory.toPartOrd.{0}.map f)) =
      SimplexCategory.toPartOrd.{0}.map (ff.homEquiv.symm h ≫ f)
    rw [Functor.map_comp]
    exact (ff.map_preimage _).trans (congrArg (fun k ↦ k ≫ _) (ff.map_preimage h).symm)

/-- Compatibility of `equivalenceContinuousPresheaf` with `SimplexCategory.toPartOrd.{0}` and
`Presheaf.continuousYoneda SimplexCategory`. -/
noncomputable def toPartOrdCompEquivalenceIso :
    SimplexCategory.toPartOrd.{0} ⋙ equivalenceContinuousPresheaf.functor ≅
      Presheaf.continuousYoneda SimplexCategory := by
  let baseIso : (SimplexCategory.toPartOrd.{0} ⋙ PartOrd.nerveFunctor.{0}) ≅ yoneda :=
    Functor.isoWhiskerLeft SimplexCategory.toPartOrd.{0} partOrdNerveIsoRestrictedYoneda.{0} ≪≫
      toPartOrdCompRestrictedYonedaIso
  let lhsIso :
      (SimplexCategory.toPartOrd.{0} ⋙ equivalenceContinuousPresheaf.functor) ⋙
          (Presheaf.IsContinuous SimplexCategory).ι ≅
        SimplexCategory.toPartOrd.{0} ⋙ PartOrd.nerveFunctor.{0} :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (eqToIso continuousNerveFunctor_comp_inclusion)
  let rhsIso :
      Presheaf.continuousYoneda SimplexCategory ⋙ (Presheaf.IsContinuous SimplexCategory).ι ≅
        yoneda :=
    eqToIso (Presheaf.continuousYoneda_comp_inclusion SimplexCategory)
  let totalIso := lhsIso ≪≫ baseIso ≪≫ rhsIso.symm
  let ffι := (Presheaf.IsContinuous SimplexCategory).fullyFaithfulι
  refine NatIso.ofComponents (fun n ↦ ffι.preimageIso (totalIso.app n)) fun {n m} f ↦ ?_
  apply ffι.map_injective
  simp only [Functor.map_comp, Functor.comp_map, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage]
  exact totalIso.hom.naturality f

end KellyGenerationAndEquivalence

end Papers.arxiv_2404_12924
