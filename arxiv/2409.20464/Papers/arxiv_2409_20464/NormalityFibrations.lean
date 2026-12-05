module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Gavrilovich, "Finite combinatorics
   implicit in the basic definitions of topology", arXiv:2409.20464,
   https://arxiv.org/abs/2409.20464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20464.Defs
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.Regular
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
import Mathlib.Topology.UniformSpace.Separation

/-!
# Normality, Closed Embeddings, and Trivial Serre Fibrations

This module formalizes Sections 3.1–3.2.3 of arXiv:2409.20464:

* Theorem `thmOne` and the Urysohn closure-refinement equivalence (`T4Odv` ↔ `T4Oddv`): a space `X`
  is normal iff `(∅ → X) ⋧ (M → Λ)`.
* Lemma `lem:rttMtoL` / `lem:rttMtoLLtoO`: for `T₁` spaces `A, X` with `X` completely normal (in
  particular, metrizable), a continuous map `f : A ⟶ X` is a closed embedding iff `f ⋧ (M → Λ)`.
  Every closed embedding also satisfies `f ⋧ (Λ → •)`.
* A finite-codomain clopen pullback lemma: if `X` is finite and `f : A ⟶ X` satisfies
  `f ⋧ (M → Λ)`, then every clopen subset of `A` is the preimage of a clopen subset of `X`.
* Corollary (Section 3.2.3): `M → Λ`, `Λ → •`, and every morphism in `{M → Λ, Λ → •}^{lr}` are
  trivial Serre fibrations (and in particular Serre fibrations).
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory MonoidalCategory Topology TopologicalSpace Set

universe u

/-! ### Helper constructors for maps into `Lambda3` and `M5` -/

/-- Characteristic continuous map `X → Λ` associated to two disjoint closed subsets `A, B ⊆ X`. -/
private noncomputable def mkLambda3Map {X : Type u} [TopologicalSpace X] (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    TopCat.of X ⟶ lambda3Top.{u} :=
  let _ := Classical.propDecidable
  TopCat.ofHom ⟨fun x ↦ ULift.up (if x ∈ A then Lambda3.a
    else if x ∈ B then Lambda3.b else Lambda3.u), by
    refine continuous_uliftUp.comp ?_
    rw [continuous_to_lambda3_iff]
    constructor
    · have hpre : (fun x : X ↦ if x ∈ A then Lambda3.a
          else if x ∈ B then Lambda3.b else Lambda3.u) ⁻¹' {Lambda3.a} = A := by
        ext x
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
      rw [hpre]
      exact hA
    · have hpre : (fun x : X ↦ if x ∈ A then Lambda3.a
          else if x ∈ B then Lambda3.b else Lambda3.u) ⁻¹' {Lambda3.b} = B := by
        ext x
        by_cases hxA : x ∈ A
        · have hxB : x ∉ B := disjoint_left.mp hAB hxA
          simp [hxA, hxB]
        · by_cases hxB : x ∈ B <;> simp [hxA, hxB]
      rw [hpre]
      exact hB⟩

private lemma mkLambda3Map_apply_mem_left {X : Type u} [TopologicalSpace X] {A B : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hAB : Disjoint A B} {x : X} (hx : x ∈ A) :
    mkLambda3Map A B hA hB hAB x = ULift.up Lambda3.a := by
  classical
  change ULift.up (if x ∈ A then Lambda3.a else if x ∈ B then Lambda3.b else Lambda3.u) = _
  simp [hx]

private lemma mkLambda3Map_apply_mem_right {X : Type u} [TopologicalSpace X] {A B : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hAB : Disjoint A B} {x : X} (hx : x ∈ B) :
    mkLambda3Map A B hA hB hAB x = ULift.up Lambda3.b := by
  classical
  have hxA : x ∉ A := disjoint_right.mp hAB hx
  change ULift.up (if x ∈ A then Lambda3.a else if x ∈ B then Lambda3.b else Lambda3.u) = _
  simp [hxA, hx]

private lemma mkLambda3Map_apply_not_mem {X : Type u} [TopologicalSpace X] {A B : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hAB : Disjoint A B} {x : X}
    (hxA : x ∉ A) (hxB : x ∉ B) :
    mkLambda3Map A B hA hB hAB x = ULift.up Lambda3.u := by
  classical
  change ULift.up (if x ∈ A then Lambda3.a else if x ∈ B then Lambda3.b else Lambda3.u) = _
  simp [hxA, hxB]

/-- Characteristic continuous map `X → M` associated to closed sets `A, B` with disjoint open
neighborhoods `U ⊇ A`, `V ⊇ B`. -/
private noncomputable def mkM5Map {X : Type u} [TopologicalSpace X] (A B U V : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (hU : IsOpen U) (hV : IsOpen V)
    (hAU : A ⊆ U) (hBV : B ⊆ V) (hUV : Disjoint U V) :
    TopCat.of X ⟶ m5Top.{u} :=
  let _ := Classical.propDecidable
  TopCat.ofHom ⟨fun x ↦ ULift.up (if x ∈ A then M5.a
    else if x ∈ B then M5.b
    else if x ∈ U then M5.u
    else if x ∈ V then M5.v
    else M5.x), by
    refine continuous_uliftUp.comp ?_
    rw [continuous_to_m5_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hpre : (fun x : X ↦ if x ∈ A then M5.a else if x ∈ B then M5.b
          else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) ⁻¹' {M5.a} = A := by
        ext x
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
          by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;> simp [hxA, hxB, hxU, hxV]
      rw [hpre]
      exact hA
    · have hpre : (fun x : X ↦ if x ∈ A then M5.a else if x ∈ B then M5.b
          else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) ⁻¹' {M5.b} = B := by
        ext x
        by_cases hxA : x ∈ A
        · have hxB : x ∉ B := fun hB' ↦ disjoint_left.mp hUV (hAU hxA) (hBV hB')
          simp [hxA, hxB]
        · by_cases hxB : x ∈ B <;> by_cases hxU : x ∈ U <;>
            by_cases hxV : x ∈ V <;> simp [hxA, hxB, hxU, hxV]
      rw [hpre]
      exact hB
    · have hpre : (fun x : X ↦ if x ∈ A then M5.a else if x ∈ B then M5.b
          else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) ⁻¹' {M5.a, M5.u} = U := by
        ext x
        by_cases hxU : x ∈ U
        · have hxB : x ∉ B := fun hB' ↦ disjoint_left.mp hUV hxU (hBV hB')
          by_cases hxA : x ∈ A <;> simp [hxU, hxA, hxB]
        · have hxA : x ∉ A := fun hA' ↦ hxU (hAU hA')
          by_cases hxB : x ∈ B <;> by_cases hxV : x ∈ V <;> simp [hxU, hxA, hxB, hxV]
      rw [hpre]
      exact hU
    · have hpre : (fun x : X ↦ if x ∈ A then M5.a else if x ∈ B then M5.b
          else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) ⁻¹' {M5.b, M5.v} = V := by
        ext x
        by_cases hxV : x ∈ V
        · have hxU : x ∉ U := disjoint_right.mp hUV hxV
          have hxA : x ∉ A := fun hA' ↦ hxU (hAU hA')
          by_cases hxB : x ∈ B <;> simp [hxV, hxU, hxA, hxB]
        · have hxB : x ∉ B := fun hB' ↦ hxV (hBV hB')
          by_cases hxA : x ∈ A <;> by_cases hxU : x ∈ U <;> simp [hxV, hxB, hxA, hxU]
      rw [hpre]
      exact hV⟩

private lemma mkM5Map_apply_a {X : Type u} [TopologicalSpace X] {A B U V : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hU : IsOpen U} {hV : IsOpen V}
    {hAU : A ⊆ U} {hBV : B ⊆ V} {hUV : Disjoint U V} {x : X} (hx : x ∈ A) :
    mkM5Map A B U V hA hB hU hV hAU hBV hUV x = ULift.up M5.a := by
  classical
  change ULift.up (if x ∈ A then M5.a else if x ∈ B then M5.b
    else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) = _
  simp [hx]

private lemma mkM5Map_apply_b {X : Type u} [TopologicalSpace X] {A B U V : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hU : IsOpen U} {hV : IsOpen V}
    {hAU : A ⊆ U} {hBV : B ⊆ V} {hUV : Disjoint U V} {x : X} (hx : x ∈ B) :
    mkM5Map A B U V hA hB hU hV hAU hBV hUV x = ULift.up M5.b := by
  classical
  have hxA : x ∉ A := fun h ↦ disjoint_left.mp hUV (hAU h) (hBV hx)
  change ULift.up (if x ∈ A then M5.a else if x ∈ B then M5.b
    else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) = _
  simp [hxA, hx]

private lemma mkM5Map_apply_u {X : Type u} [TopologicalSpace X] {A B U V : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hU : IsOpen U} {hV : IsOpen V}
    {hAU : A ⊆ U} {hBV : B ⊆ V} {hUV : Disjoint U V} {x : X} (hxA : x ∉ A) (hxU : x ∈ U) :
    mkM5Map A B U V hA hB hU hV hAU hBV hUV x = ULift.up M5.u := by
  classical
  have hxB : x ∉ B := fun h ↦ disjoint_left.mp hUV hxU (hBV h)
  change ULift.up (if x ∈ A then M5.a else if x ∈ B then M5.b
    else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) = _
  simp [hxA, hxB, hxU]

private lemma mkM5Map_apply_v {X : Type u} [TopologicalSpace X] {A B U V : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hU : IsOpen U} {hV : IsOpen V}
    {hAU : A ⊆ U} {hBV : B ⊆ V} {hUV : Disjoint U V} {x : X} (hxB : x ∉ B) (hxV : x ∈ V) :
    mkM5Map A B U V hA hB hU hV hAU hBV hUV x = ULift.up M5.v := by
  classical
  have hxU : x ∉ U := disjoint_right.mp hUV hxV
  have hxA : x ∉ A := fun h ↦ hxU (hAU h)
  change ULift.up (if x ∈ A then M5.a else if x ∈ B then M5.b
    else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) = _
  simp [hxA, hxB, hxU, hxV]

private lemma mkM5Map_apply_x {X : Type u} [TopologicalSpace X] {A B U V : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hU : IsOpen U} {hV : IsOpen V}
    {hAU : A ⊆ U} {hBV : B ⊆ V} {hUV : Disjoint U V} {x : X} (hxU : x ∉ U) (hxV : x ∉ V) :
    mkM5Map A B U V hA hB hU hV hAU hBV hUV x = ULift.up M5.x := by
  classical
  have hxA : x ∉ A := fun h ↦ hxU (hAU h)
  have hxB : x ∉ B := fun h ↦ hxV (hBV h)
  change ULift.up (if x ∈ A then M5.a else if x ∈ B then M5.b
    else if x ∈ U then M5.u else if x ∈ V then M5.v else M5.x) = _
  simp [hxA, hxB, hxU, hxV]

private lemma m5ToLambda3_mkM5Map_eq {X : Type u} [TopologicalSpace X] {A B U V : Set X}
    {hA : IsClosed A} {hB : IsClosed B} {hU : IsOpen U} {hV : IsOpen V}
    {hAU : A ⊆ U} {hBV : B ⊆ V} {hUV : Disjoint U V} (x : X) :
    m5ToLambda3 (mkM5Map A B U V hA hB hU hV hAU hBV hUV x) =
      let _ := Classical.propDecidable
      ULift.up (if x ∈ A then Lambda3.a else if x ∈ B then Lambda3.b else Lambda3.u) := by
  classical
  by_cases hxA : x ∈ A
  · rw [mkM5Map_apply_a hxA, m5ToLambda3_apply]
    simp [hxA]
  · by_cases hxB : x ∈ B
    · rw [mkM5Map_apply_b hxB, m5ToLambda3_apply]
      simp [hxA, hxB]
    · by_cases hxU : x ∈ U
      · rw [mkM5Map_apply_u hxA hxU, m5ToLambda3_apply]
        simp [hxA, hxB]
      · by_cases hxV : x ∈ V
        · rw [mkM5Map_apply_v hxB hxV, m5ToLambda3_apply]
          simp [hxA, hxB]
        · rw [mkM5Map_apply_x hxU hxV, m5ToLambda3_apply]
          simp [hxA, hxB]

private lemma isClosed_singleton_m5_x : IsClosed ({ULift.up.{u} M5.x} : Set (ULift.{u} M5)) := by
  have hcl : IsClosed ({M5.x} : Set M5) := by
    rw [← isOpen_compl_iff, isOpen_m5_iff]
    simp
  have hpre : ({ULift.up.{u} M5.x} : Set (ULift.{u} M5)) = ULift.down ⁻¹' {M5.x} := by
    ext ⟨z⟩
    simp
  rw [hpre]
  exact hcl.preimage continuous_uliftDown

private lemma isClosed_preimage_lambda3_a {X : Type u} [TopologicalSpace X]
    (b : TopCat.of X ⟶ lambda3Top.{u}) :
    IsClosed (b ⁻¹' {ULift.up.{u} Lambda3.a}) := by
  have hc : Continuous (fun x : X ↦ (b x).down) := continuous_uliftDown.comp b.hom.continuous
  have hcl := ((continuous_to_lambda3_iff _).mp hc).1
  have hpre : b ⁻¹' {ULift.up.{u} Lambda3.a} = (fun x : X ↦ (b x).down) ⁻¹' {Lambda3.a} := by
    ext x
    simp [ULift.ext_iff]
  rw [hpre]
  exact hcl

private lemma isClosed_preimage_lambda3_b {X : Type u} [TopologicalSpace X]
    (b : TopCat.of X ⟶ lambda3Top.{u}) :
    IsClosed (b ⁻¹' {ULift.up.{u} Lambda3.b}) := by
  have hc : Continuous (fun x : X ↦ (b x).down) := continuous_uliftDown.comp b.hom.continuous
  have hcl := ((continuous_to_lambda3_iff _).mp hc).2
  have hpre : b ⁻¹' {ULift.up.{u} Lambda3.b} = (fun x : X ↦ (b x).down) ⁻¹' {Lambda3.b} := by
    ext x
    simp [ULift.ext_iff]
  rw [hpre]
  exact hcl

private lemma isOpen_preimage_m5_au {X : Type u} [TopologicalSpace X]
    (t : TopCat.of X ⟶ m5Top.{u}) :
    IsOpen (t ⁻¹' {ULift.up.{u} M5.a, ULift.up.{u} M5.u}) := by
  have hc : Continuous (fun x : X ↦ (t x).down) := continuous_uliftDown.comp t.hom.continuous
  have ho := ((continuous_to_m5_iff _).mp hc).2.2.1
  have hpre : t ⁻¹' {ULift.up.{u} M5.a, ULift.up.{u} M5.u} =
      (fun x : X ↦ (t x).down) ⁻¹' {M5.a, M5.u} := by
    ext x
    simp [ULift.ext_iff]
  rw [hpre]
  exact ho

private lemma isOpen_preimage_m5_bv {X : Type u} [TopologicalSpace X]
    (t : TopCat.of X ⟶ m5Top.{u}) :
    IsOpen (t ⁻¹' {ULift.up.{u} M5.b, ULift.up.{u} M5.v}) := by
  have hc : Continuous (fun x : X ↦ (t x).down) := continuous_uliftDown.comp t.hom.continuous
  have ho := ((continuous_to_m5_iff _).mp hc).2.2.2
  have hpre : t ⁻¹' {ULift.up.{u} M5.b, ULift.up.{u} M5.v} =
      (fun x : X ↦ (t x).down) ⁻¹' {M5.b, M5.v} := by
    ext x
    simp [ULift.ext_iff]
  rw [hpre]
  exact ho

private lemma m5ToLambda3_eq_a_iff (z : m5Top.{u}) :
    m5ToLambda3 z = ULift.up Lambda3.a ↔ z = ULift.up M5.a := by
  rcases z with ⟨z⟩
  rw [m5ToLambda3_apply]
  cases z <;> simp

private lemma m5ToLambda3_eq_b_iff (z : m5Top.{u}) :
    m5ToLambda3 z = ULift.up Lambda3.b ↔ z = ULift.up M5.b := by
  rcases z with ⟨z⟩
  rw [m5ToLambda3_apply]
  cases z <;> simp

private lemma completelyNormalSpace_of_pseudoMetricSpace (X : Type u) [PseudoMetricSpace X] :
    CompletelyNormalSpace X := by
  refine UniformSpace.completelyNormalSpace_of_hasAntitoneBasis
    ⟨Metric.uniformity_basis_dist_inv_nat_succ (α := X), fun i j hij p hp ↦ ?_⟩
  have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
    gcongr
  exact lt_of_lt_of_le hp hle

/-! ### Normality as a lifting property (Section 3.1, Theorem `thmOne` and Urysohn) -/

/-- A topological space `X` is normal iff `(∅ → X) ⋧ (M → Λ)`. -/
theorem normalSpace_iff_hasLiftingProperty_m5ToLambda3 (X : Type u) [TopologicalSpace X] :
    NormalSpace X ↔ HasLiftingProperty (fromEmpty (TopCat.of X)) m5ToLambda3.{u} := by
  rw [hasLiftingProperty_fromEmpty_iff]
  constructor
  · intro _ b
    let A := b ⁻¹' {ULift.up.{u} Lambda3.a}
    let B := b ⁻¹' {ULift.up.{u} Lambda3.b}
    have hA : IsClosed A := isClosed_preimage_lambda3_a b
    have hB : IsClosed B := isClosed_preimage_lambda3_b b
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      intro x hxA hxB
      have ha : b x = ULift.up Lambda3.a := hxA
      have hb : b x = ULift.up Lambda3.b := hxB
      exact nomatch ha.symm.trans hb
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hAB
    refine ⟨mkM5Map A B U V hA hB hU hV hAU hBV hUV, fun x ↦ ?_⟩
    rw [m5ToLambda3_mkM5Map_eq]
    cases hbx : (b x).down
    · have hxA : x ∈ A := ULift.ext hbx
      simp [hxA, ULift.ext_iff, hbx]
    · have hxA : x ∉ A := fun h ↦ nomatch (congrArg ULift.down h).symm.trans hbx
      have hxB : x ∉ B := fun h ↦ nomatch (congrArg ULift.down h).symm.trans hbx
      simp [hxA, hxB, ULift.ext_iff, hbx]
    · have hxB : x ∈ B := ULift.ext hbx
      have hxA : x ∉ A := disjoint_right.mp hAB hxB
      simp [hxA, hxB, ULift.ext_iff, hbx]
  · intro h
    refine ⟨fun A B hA hB hAB ↦ ?_⟩
    obtain ⟨l, hl⟩ := h (mkLambda3Map A B hA hB hAB)
    refine ⟨l ⁻¹' {ULift.up M5.a, ULift.up M5.u}, l ⁻¹' {ULift.up M5.b, ULift.up M5.v},
      isOpen_preimage_m5_au l, isOpen_preimage_m5_bv l, ?_, ?_, ?_⟩
    · intro x hxA
      have hmx : m5ToLambda3 (l x) = ULift.up Lambda3.a :=
        (hl x).trans (mkLambda3Map_apply_mem_left hxA)
      exact Or.inl ((m5ToLambda3_eq_a_iff (l x)).mp hmx)
    · intro x hxB
      have hmx : m5ToLambda3 (l x) = ULift.up Lambda3.b :=
        (hl x).trans (mkLambda3Map_apply_mem_right hxB)
      exact Or.inl ((m5ToLambda3_eq_b_iff (l x)).mp hmx)
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;>
        exact nomatch h1.symm.trans h2

/-- Urysohn's closure-refinement characterization of normality. -/
theorem normalSpace_iff_closure_refinement (X : Type u) [TopologicalSpace X] :
    NormalSpace X ↔
      ∀ (A V : Set X), IsClosed A → IsOpen V → A ⊆ V →
        ∃ W : Set X, IsOpen W ∧ A ⊆ W ∧ closure W ⊆ V := by
  constructor
  · intro _ A V hA hV hAV
    obtain ⟨W, U, hW, hU, hAW, hVcU, hWU⟩ :=
      normal_separation hA hV.isClosed_compl (disjoint_compl_right_iff_subset.mpr hAV)
    refine ⟨W, hW, hAW, ?_⟩
    have hWsub : W ⊆ Uᶜ := hWU.subset_compl_right
    exact (closure_minimal hWsub hU.isClosed_compl).trans (compl_subset_comm.mp hVcU)
  · intro h
    refine ⟨fun A B hA hB hAB ↦ ?_⟩
    obtain ⟨W, hW, hAW, hclW⟩ := h A Bᶜ hA hB.isOpen_compl hAB.subset_compl_right
    refine ⟨W, (closure W)ᶜ, hW, isClosed_closure.isOpen_compl, hAW, ?_, ?_⟩
    · exact subset_compl_comm.mp hclW
    · exact disjoint_compl_right_iff_subset.mpr subset_closure

/-- Equivalence between the lifting property `(∅ → X) ⋧ (M → Λ)` and Urysohn's closure-refinement
property. -/
theorem hasLiftingProperty_m5ToLambda3_iff_closure_refinement (X : Type u) [TopologicalSpace X] :
    HasLiftingProperty (fromEmpty (TopCat.of X)) m5ToLambda3.{u} ↔
      ∀ (A V : Set X), IsClosed A → IsOpen V → A ⊆ V →
        ∃ W : Set X, IsOpen W ∧ A ⊆ W ∧ closure W ⊆ V :=
  (normalSpace_iff_hasLiftingProperty_m5ToLambda3 X).symm.trans
    (normalSpace_iff_closure_refinement X)

/-! ### Closed embeddings and lifting against `M → Λ` and `Λ → •` (Section 3.2.2) -/

/-- Every closed embedding into a completely normal space has the left lifting property with
respect to `M → Λ`. -/
theorem hasLiftingProperty_m5ToLambda3_of_isClosedEmbedding
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [CompletelyNormalSpace X]
    {f : TopCat.of A ⟶ TopCat.of X} (hf : Topology.IsClosedEmbedding f) :
    HasLiftingProperty f m5ToLambda3.{u} := by
  rw [hasLiftingProperty_topCat_iff]
  intro t b hsq
  let B : Set X := b ⁻¹' {ULift.up.{u} Lambda3.a}
  let C : Set X := b ⁻¹' {ULift.up.{u} Lambda3.b}
  let U : Set A := t ⁻¹' {ULift.up.{u} M5.a, ULift.up.{u} M5.u}
  let V : Set A := t ⁻¹' {ULift.up.{u} M5.b, ULift.up.{u} M5.v}
  let Wx : Set X := f '' (U ∪ V)ᶜ
  have hB : IsClosed B := isClosed_preimage_lambda3_a b
  have hC : IsClosed C := isClosed_preimage_lambda3_b b
  have hU : IsOpen U := isOpen_preimage_m5_au t
  have hV : IsOpen V := isOpen_preimage_m5_bv t
  have hWx : IsClosed Wx := hf.isClosedMap _ (hU.union hV).isClosed_compl
  have hBC : Disjoint B C := by
    rw [Set.disjoint_left]
    intro z hzB hzC
    have ha : b z = ULift.up Lambda3.a := hzB
    have hb : b z = ULift.up Lambda3.b := hzC
    exact nomatch ha.symm.trans hb
  have hUV : Disjoint U V := by
    rw [Set.disjoint_left]
    intro y hyU hyV
    rcases hyU with h1 | h1 <;> rcases hyV with h2 | h2 <;> exact nomatch h1.symm.trans h2
  have hfa : ∀ y : A, f y ∈ B ↔ t y = ULift.up M5.a := fun y ↦ by
    change b (f y) = ULift.up Lambda3.a ↔ _
    rw [← hsq y, m5ToLambda3_eq_a_iff]
  have hfb : ∀ y : A, f y ∈ C ↔ t y = ULift.up M5.b := fun y ↦ by
    change b (f y) = ULift.up Lambda3.b ↔ _
    rw [← hsq y, m5ToLambda3_eq_b_iff]
  obtain ⟨U'', hU''_open, hU''_eq⟩ := hf.isInducing.isOpen_iff.mp hU
  obtain ⟨V'', hV''_open, hV''_eq⟩ := hf.isInducing.isOpen_iff.mp hV
  let S₁ : Set X := f '' U ∪ B
  let S₂ : Set X := f '' V ∪ C
  let O₁ : Set X := (U'' ∪ (Set.range f)ᶜ) ∩ Cᶜ
  let O₂ : Set X := (V'' ∪ (Set.range f)ᶜ) ∩ Bᶜ
  have hO₁_open : IsOpen O₁ :=
    (hU''_open.union hf.isClosed_range.isOpen_compl).inter hC.isOpen_compl
  have hO₂_open : IsOpen O₂ :=
    (hV''_open.union hf.isClosed_range.isOpen_compl).inter hB.isOpen_compl
  have hS₁O₁ : S₁ ⊆ O₁ := by
    rintro z (⟨y, hyU, rfl⟩ | hzB)
    · refine ⟨Or.inl ?_, fun hzC ↦ ?_⟩
      · rwa [← hU''_eq] at hyU
      · have htb : t y = ULift.up M5.b := (hfb y).mp hzC
        exact disjoint_left.mp hUV hyU (Or.inl htb)
    · refine ⟨?_, disjoint_left.mp hBC hzB⟩
      by_cases hmem : z ∈ Set.range f
      · rcases hmem with ⟨y, rfl⟩
        have hta : t y = ULift.up M5.a := (hfa y).mp hzB
        have hyU : y ∈ U := Or.inl hta
        exact Or.inl (by rwa [← hU''_eq] at hyU)
      · exact Or.inr hmem
  have hS₂O₂ : S₂ ⊆ O₂ := by
    rintro z (⟨y, hyV, rfl⟩ | hzC)
    · refine ⟨Or.inl ?_, fun hzB ↦ ?_⟩
      · rwa [← hV''_eq] at hyV
      · have hta : t y = ULift.up M5.a := (hfa y).mp hzB
        exact disjoint_right.mp hUV hyV (Or.inl hta)
    · refine ⟨?_, disjoint_right.mp hBC hzC⟩
      by_cases hmem : z ∈ Set.range f
      · rcases hmem with ⟨y, rfl⟩
        have htb : t y = ULift.up M5.b := (hfb y).mp hzC
        have hyV : y ∈ V := Or.inl htb
        exact Or.inl (by rwa [← hV''_eq] at hyV)
      · exact Or.inr hmem
  have hO₁S₂ : Disjoint O₁ S₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨hz1, hzC⟩ (⟨y, hyV, rfl⟩ | hzC')
    · rcases hz1 with hzU'' | hznot
      · have hyU : y ∈ U := by rwa [← hU''_eq]
        exact disjoint_left.mp hUV hyU hyV
      · exact hznot ⟨y, rfl⟩
    · exact hzC hzC'
  have hO₂S₁ : Disjoint O₂ S₁ := by
    rw [Set.disjoint_left]
    rintro z ⟨hz2, hzB⟩ (⟨y, hyU, rfl⟩ | hzB')
    · rcases hz2 with hzV'' | hznot
      · have hyV : y ∈ V := by rwa [← hV''_eq]
        exact disjoint_left.mp hUV hyU hyV
      · exact hznot ⟨y, rfl⟩
    · exact hzB hzB'
  have hcl₁ : Disjoint (closure S₁) S₂ := by
    have hsub : closure S₁ ⊆ O₂ᶜ :=
      closure_minimal hO₂S₁.subset_compl_left hO₂_open.isClosed_compl
    exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ hsub hz1 (hS₂O₂ hz2)
  have hcl₂ : Disjoint S₁ (closure S₂) := by
    have hsub : closure S₂ ⊆ O₁ᶜ :=
      closure_minimal hO₁S₂.subset_compl_left hO₁_open.isClosed_compl
    exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ hsub hz2 (hS₁O₁ hz1)
  obtain ⟨U₀, V₀, hU₀, hV₀, hS₁U₀, hS₂V₀, hU₀V₀⟩ :=
    separatedNhds_iff_disjoint.mpr (CompletelyNormalSpace.completely_normal hcl₁ hcl₂)
  let U' : Set X := U₀ \ Wx
  let V' : Set X := V₀ \ Wx
  have hU' : IsOpen U' := hU₀.sdiff hWx
  have hV' : IsOpen V' := hV₀.sdiff hWx
  have hU'V' : Disjoint U' V' := hU₀V₀.mono sdiff_subset sdiff_subset
  have hBU' : B ⊆ U' := by
    intro z hzB
    refine ⟨hS₁U₀ (Or.inr hzB), ?_⟩
    rintro ⟨y, hy, rfl⟩
    have hta : t y = ULift.up M5.a := (hfa y).mp hzB
    exact hy (Or.inl (Or.inl hta))
  have hCV' : C ⊆ V' := by
    intro z hzC
    refine ⟨hS₂V₀ (Or.inr hzC), ?_⟩
    rintro ⟨y, hy, rfl⟩
    have htb : t y = ULift.up M5.b := (hfb y).mp hzC
    exact hy (Or.inr (Or.inl htb))
  refine ⟨mkM5Map B C U' V' hB hC hU' hV' hBU' hCV' hU'V', fun y ↦ ?_, fun z ↦ ?_⟩
  · cases hty : (t y).down
    · have hty' : t y = ULift.up M5.a := ULift.ext hty
      rw [mkM5Map_apply_a ((hfa y).mpr hty'), hty']
    · have hty' : t y = ULift.up M5.u := ULift.ext hty
      have hfyB : f y ∉ B := by rw [hfa, hty']; simp
      have hfyU' : f y ∈ U' := by
        refine ⟨hS₁U₀ (Or.inl ⟨y, Or.inr hty', rfl⟩), ?_⟩
        rintro ⟨y', hy', hEq⟩
        obtain rfl := hf.injective hEq
        exact hy' (Or.inl (Or.inr hty'))
      rw [mkM5Map_apply_u hfyB hfyU', hty']
    · have hty' : t y = ULift.up M5.x := ULift.ext hty
      have hfyW : f y ∈ Wx := ⟨y, (fun hy ↦ by
        rcases hy with (h | h) | (h | h) <;> exact nomatch hty'.symm.trans h), rfl⟩
      have hfyU' : f y ∉ U' := fun h ↦ h.2 hfyW
      have hfyV' : f y ∉ V' := fun h ↦ h.2 hfyW
      rw [mkM5Map_apply_x hfyU' hfyV', hty']
    · have hty' : t y = ULift.up M5.v := ULift.ext hty
      have hfyC : f y ∉ C := by rw [hfb, hty']; simp
      have hfyV' : f y ∈ V' := by
        refine ⟨hS₂V₀ (Or.inl ⟨y, Or.inr hty', rfl⟩), ?_⟩
        rintro ⟨y', hy', hEq⟩
        obtain rfl := hf.injective hEq
        exact hy' (Or.inr (Or.inr hty'))
      rw [mkM5Map_apply_v hfyC hfyV', hty']
    · have hty' : t y = ULift.up M5.b := ULift.ext hty
      rw [mkM5Map_apply_b ((hfb y).mpr hty'), hty']
  · rw [m5ToLambda3_mkM5Map_eq]
    cases hbz : (b z).down
    · have hzB : z ∈ B := ULift.ext hbz
      simp [hzB, ULift.ext_iff, hbz]
    · have hzB : z ∉ B := fun h ↦ nomatch (congrArg ULift.down h).symm.trans hbz
      have hzC : z ∉ C := fun h ↦ nomatch (congrArg ULift.down h).symm.trans hbz
      simp [hzB, hzC, ULift.ext_iff, hbz]
    · have hzC : z ∈ C := ULift.ext hbz
      have hzB : z ∉ B := disjoint_right.mp hBC hzC
      simp [hzB, hzC, ULift.ext_iff, hbz]

/-- If `A` and `X` are `T₁` spaces and `f : A ⟶ X` has the left lifting property with respect to
`M → Λ`, then `f` is a closed embedding. -/
theorem isClosedEmbedding_of_hasLiftingProperty_m5ToLambda3
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] [T1Space A] [T1Space X]
    {f : TopCat.of A ⟶ TopCat.of X} (hf : HasLiftingProperty f m5ToLambda3.{u}) :
    Topology.IsClosedEmbedding f := by
  rw [hasLiftingProperty_topCat_iff] at hf
  have hclosed_pre : ∀ Z : Set A, IsClosed Z → ∃ Z' : Set X, IsClosed Z' ∧ f ⁻¹' Z' = Z := by
    intro Z hZ
    let t : TopCat.of A ⟶ m5Top.{u} :=
      mkM5Map ∅ ∅ Zᶜ ∅ isClosed_empty isClosed_empty hZ.isOpen_compl isOpen_empty
        (empty_subset _) (empty_subset _) (disjoint_empty _)
    let b : TopCat.of X ⟶ lambda3Top.{u} :=
      TopCat.ofHom ⟨fun _ ↦ ULift.up Lambda3.u, continuous_const⟩
    obtain ⟨l, hl1, -⟩ := hf t b fun y ↦ by
      rw [m5ToLambda3_mkM5Map_eq]
      simp [b]
    refine ⟨l ⁻¹' {ULift.up.{u} M5.x}, isClosed_singleton_m5_x.preimage l.hom.continuous, ?_⟩
    ext y
    change l (f y) = ULift.up M5.x ↔ y ∈ Z
    rw [hl1 y]
    by_cases hy : y ∈ Z
    · have hyUc : y ∉ Zᶜ := fun h ↦ h hy
      have hty : t y = ULift.up M5.x := mkM5Map_apply_x hyUc (Set.notMem_empty y)
      simp [hty, hy]
    · have hty : t y = ULift.up M5.u := mkM5Map_apply_u (Set.notMem_empty y) hy
      simp [hty, hy]
  have hind : Topology.IsInducing f := by
    refine ⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      obtain ⟨Z', hZ', hEq⟩ := hclosed_pre Uᶜ hU.isClosed_compl
      refine ⟨Z'ᶜ, hZ'.isOpen_compl, ?_⟩
      rw [preimage_compl, hEq, compl_compl]
    · rintro ⟨V, hV, rfl⟩
      exact hV.preimage f.hom.continuous
  have hinj : Function.Injective f := by
    intro a₁ a₂ hEq
    obtain ⟨Z', -, hpre⟩ := hclosed_pre {a₁} isClosed_singleton
    have h1 : f a₁ ∈ Z' := by
      have : a₁ ∈ f ⁻¹' Z' := by rw [hpre]; exact rfl
      exact this
    have h2 : a₂ ∈ f ⁻¹' Z' := by
      change f a₂ ∈ Z'
      rwa [← hEq]
    rw [hpre] at h2
    exact h2.symm
  have hcl_range : IsClosed (Set.range f) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    by_contra hnot
    let t : TopCat.of A ⟶ m5Top.{u} :=
      TopCat.ofHom ⟨fun _ ↦ ULift.up M5.x, continuous_const⟩
    let b : TopCat.of X ⟶ lambda3Top.{u} :=
      mkLambda3Map {z} ∅ isClosed_singleton isClosed_empty (disjoint_empty _)
    obtain ⟨l, hl1, hl2⟩ := hf t b fun y ↦ by
      have hne : f y ∉ ({z} : Set X) := fun h ↦ hnot ⟨y, h⟩
      rw [mkLambda3Map_apply_not_mem hne (Set.notMem_empty _)]
      change m5ToLambda3 (ULift.up M5.x) = ULift.up Lambda3.u
      rw [m5ToLambda3_apply]
    let K : Set X := l ⁻¹' {ULift.up.{u} M5.x}
    have hK : IsClosed K := isClosed_singleton_m5_x.preimage l.hom.continuous
    have hsub : Set.range f ⊆ K := by
      rintro _ ⟨y, rfl⟩
      exact hl1 y
    have hzK : z ∈ K := closure_minimal hsub hK hz
    have hbz : m5ToLambda3 (l z) = ULift.up Lambda3.a :=
      (hl2 z).trans (mkLambda3Map_apply_mem_left rfl)
    have hlz : l z = ULift.up M5.x := hzK
    rw [hlz, m5ToLambda3_apply] at hbz
    simp at hbz
  exact Topology.IsClosedEmbedding.mk ⟨hind, hinj⟩ hcl_range

/-- For `T₁` spaces `A, X` with `X` completely normal, a continuous map `f : A ⟶ X` is a closed
embedding iff `f ⋧ (M → Λ)`. -/
theorem hasLiftingProperty_m5ToLambda3_iff_isClosedEmbedding
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [T1Space A] [T1Space X] [CompletelyNormalSpace X]
    (f : TopCat.of A ⟶ TopCat.of X) :
    Topology.IsClosedEmbedding f ↔ HasLiftingProperty f m5ToLambda3.{u} :=
  ⟨hasLiftingProperty_m5ToLambda3_of_isClosedEmbedding,
    isClosedEmbedding_of_hasLiftingProperty_m5ToLambda3⟩

/-- Every closed embedding `f : A ⟶ X` (between arbitrary topological spaces) has the left lifting
property with respect to `Λ → •`. -/
theorem hasLiftingProperty_lambda3ToPt_of_isClosedEmbedding
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    {f : TopCat.of A ⟶ TopCat.of X} (hf : Topology.IsClosedEmbedding f) :
    HasLiftingProperty f lambda3ToPt.{u} := by
  rw [toPt_eq lambda3ToPt.{u}, hasLiftingProperty_toPt_iff]
  intro t
  let Ka : Set A := t ⁻¹' {ULift.up.{u} Lambda3.a}
  let Kb : Set A := t ⁻¹' {ULift.up.{u} Lambda3.b}
  have hKa : IsClosed Ka := isClosed_preimage_lambda3_a t
  have hKb : IsClosed Kb := isClosed_preimage_lambda3_b t
  have hfKa : IsClosed (f '' Ka) := hf.isClosedMap Ka hKa
  have hfKb : IsClosed (f '' Kb) := hf.isClosedMap Kb hKb
  have hdisj : Disjoint (f '' Ka) (f '' Kb) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    obtain rfl := (hf.injective hEq).symm
    have ha : t y₁ = ULift.up Lambda3.a := hy₁
    have hb : t y₁ = ULift.up Lambda3.b := hy₂
    exact nomatch ha.symm.trans hb
  refine ⟨mkLambda3Map (f '' Ka) (f '' Kb) hfKa hfKb hdisj, fun y ↦ ?_⟩
  cases hty : (t y).down
  · have hty' : t y = ULift.up Lambda3.a := ULift.ext hty
    have hmem : f y ∈ f '' Ka := ⟨y, hty', rfl⟩
    rw [mkLambda3Map_apply_mem_left hmem, hty']
  · have hty' : t y = ULift.up Lambda3.u := ULift.ext hty
    have hna : f y ∉ f '' Ka := by
      rintro ⟨y', hy', hEq⟩
      obtain rfl := (hf.injective hEq).symm
      have ha : t y = ULift.up Lambda3.a := hy'
      exact nomatch hty'.symm.trans ha
    have hnb : f y ∉ f '' Kb := by
      rintro ⟨y', hy', hEq⟩
      obtain rfl := (hf.injective hEq).symm
      have hb : t y = ULift.up Lambda3.b := hy'
      exact nomatch hty'.symm.trans hb
    rw [mkLambda3Map_apply_not_mem hna hnb, hty']
  · have hty' : t y = ULift.up Lambda3.b := ULift.ext hty
    have hmem : f y ∈ f '' Kb := ⟨y, hty', rfl⟩
    rw [mkLambda3Map_apply_mem_right hmem, hty']

/-- For metrizable spaces `A, X`, a continuous map `f : A ⟶ X` is a closed embedding iff
`f ⋧ (M → Λ)`. -/
theorem hasLiftingProperty_m5ToLambda3_iff_isClosedEmbedding_of_metrizable
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [MetrizableSpace A] [MetrizableSpace X]
    (f : TopCat.of A ⟶ TopCat.of X) :
    Topology.IsClosedEmbedding f ↔ HasLiftingProperty f m5ToLambda3.{u} := by
  let _ : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have _ : CompletelyNormalSpace X := completelyNormalSpace_of_pseudoMetricSpace X
  exact hasLiftingProperty_m5ToLambda3_iff_isClosedEmbedding f

/-! ### Finite-codomain clopen pullback lemma -/

/-- If `X` is a finite topological space and `f : A ⟶ X` satisfies `f ⋧ (M → Λ)`, then every
clopen subset of `A` is the preimage of a clopen subset of `X`. -/
theorem clopen_pullback_of_hasLiftingProperty_m5ToLambda3_of_finite
    {A X : TopCat.{u}} [Finite X] {f : A ⟶ X}
    (hf : HasLiftingProperty f m5ToLambda3.{u})
    {U : Set A} (hU : IsClopen U) :
    ∃ V : Set X, IsClopen V ∧ f ⁻¹' V = U := by
  rw [hasLiftingProperty_topCat_iff] at hf
  let K₁ : Set X := closure (f '' U)
  -- Step 1: `K₁` is disjoint from `f '' Uᶜ`.
  have hK₁_disj : Disjoint K₁ (f '' Uᶜ) := by
    let t₁ : A ⟶ m5Top.{u} :=
      mkM5Map (X := A) ∅ ∅ Uᶜ ∅ isClosed_empty isClosed_empty hU.isClosed.isOpen_compl
        isOpen_empty (empty_subset _) (empty_subset _) (disjoint_empty _)
    let b₁ : X ⟶ lambda3Top.{u} :=
      TopCat.ofHom ⟨fun _ ↦ ULift.up Lambda3.u, continuous_const⟩
    obtain ⟨h₁, hh₁, -⟩ := hf t₁ b₁ fun y ↦ by
      rw [m5ToLambda3_mkM5Map_eq]
      simp [b₁]
    let Z₁ : Set X := h₁ ⁻¹' {ULift.up.{u} M5.x}
    have hZ₁ : IsClosed Z₁ := isClosed_singleton_m5_x.preimage h₁.hom.continuous
    have hsub : f '' U ⊆ Z₁ := by
      rintro _ ⟨y, hyU, rfl⟩
      change h₁ (f y) = ULift.up M5.x
      rw [hh₁ y]
      exact mkM5Map_apply_x (fun h ↦ h hyU) (Set.notMem_empty y)
    have hK₁Z₁ : K₁ ⊆ Z₁ := closure_minimal hsub hZ₁
    rw [Set.disjoint_left]
    rintro z hzK₁ ⟨y, hyUc, rfl⟩
    have hx : h₁ (f y) = ULift.up M5.x := hK₁Z₁ hzK₁
    rw [hh₁ y] at hx
    have hty : t₁ y = ULift.up M5.u := mkM5Map_apply_u (Set.notMem_empty y) hyUc
    rw [hty] at hx
    simp at hx
  -- Step 2: minimal open set `U₀` of finite `X` containing `K₁`.
  let 𝒪 : Set (Set X) := {O : Set X | IsOpen O ∧ K₁ ⊆ O}
  let U₀ : Set X := ⋂₀ 𝒪
  have hU₀_open : IsOpen U₀ :=
    (Set.toFinite 𝒪).isOpen_sInter fun _ hO ↦ hO.1
  have hK₁U₀ : K₁ ⊆ U₀ := subset_sInter fun _ hO ↦ hO.2
  have hU₀_min : ∀ W : Set X, IsOpen W → K₁ ⊆ W → U₀ ⊆ W := fun W hW hKW ↦
    sInter_subset_of_mem ⟨hW, hKW⟩
  -- Step 3: construct an open `W ⊇ K₁` disjoint from `f '' Uᶜ`, so `U₀` is disjoint from `f '' Uᶜ`.
  have hU₀_disj : Disjoint U₀ (f '' Uᶜ) := by
    let b₂ : X ⟶ lambda3Top.{u} :=
      mkLambda3Map (X := X) K₁ ∅ isClosed_closure isClosed_empty (disjoint_empty _)
    let t₂ : A ⟶ m5Top.{u} :=
      mkM5Map (X := A) U ∅ U Uᶜ hU.isClosed isClosed_empty hU.isOpen hU.isClosed.isOpen_compl
        subset_rfl (empty_subset _) disjoint_compl_right
    obtain ⟨h₂, hh₂1, hh₂2⟩ := hf t₂ b₂ fun y ↦ by
      rw [m5ToLambda3_mkM5Map_eq]
      by_cases hy : y ∈ U
      · have hfy : f y ∈ K₁ := subset_closure ⟨y, hy, rfl⟩
        rw [mkLambda3Map_apply_mem_left hfy]
        simp [hy]
      · have hfy : f y ∉ K₁ := disjoint_right.mp hK₁_disj ⟨y, hy, rfl⟩
        rw [mkLambda3Map_apply_not_mem hfy (Set.notMem_empty _)]
        simp [hy]
    let W : Set X := h₂ ⁻¹' {ULift.up.{u} M5.a, ULift.up.{u} M5.u}
    have hW_open : IsOpen W := isOpen_preimage_m5_au (X := X) h₂
    have hK₁W : K₁ ⊆ W := by
      intro z hzK₁
      have hmz : m5ToLambda3 (h₂ z) = ULift.up Lambda3.a :=
        (hh₂2 z).trans (mkLambda3Map_apply_mem_left hzK₁)
      exact Or.inl ((m5ToLambda3_eq_a_iff (h₂ z)).mp hmz)
    have hW_disj : Disjoint W (f '' Uᶜ) := by
      rw [Set.disjoint_left]
      rintro _ hzW ⟨y, hyUc, rfl⟩
      have hEq : h₂ (f y) = ULift.up M5.v :=
        (hh₂1 y).trans (mkM5Map_apply_v (Set.notMem_empty y) hyUc)
      rcases hzW with h | h <;> exact nomatch hEq.symm.trans h
    exact hW_disj.mono_left (hU₀_min W hW_open hK₁W)
  -- Step 4: show `U₀ᶜ` is open, hence `U₀` is clopen.
  have hU₀_closed : IsClosed U₀ := by
    have hK₁U₀c : Disjoint K₁ U₀ᶜ := disjoint_compl_right_iff_subset.mpr hK₁U₀
    let b₃ : X ⟶ lambda3Top.{u} :=
      mkLambda3Map (X := X) K₁ U₀ᶜ isClosed_closure hU₀_open.isClosed_compl hK₁U₀c
    let t₃ : A ⟶ m5Top.{u} :=
      mkM5Map (X := A) U Uᶜ U Uᶜ hU.isClosed hU.isOpen.isClosed_compl hU.isOpen
        hU.isClosed.isOpen_compl subset_rfl subset_rfl disjoint_compl_right
    obtain ⟨h₃, -, hh₃2⟩ := hf t₃ b₃ fun y ↦ by
      rw [m5ToLambda3_mkM5Map_eq]
      by_cases hy : y ∈ U
      · have hfy : f y ∈ K₁ := subset_closure ⟨y, hy, rfl⟩
        rw [mkLambda3Map_apply_mem_left hfy]
        simp [hy]
      · have hfy2 : f y ∈ U₀ᶜ := disjoint_right.mp hU₀_disj ⟨y, hy, rfl⟩
        rw [mkLambda3Map_apply_mem_right hfy2]
        simp [hy]
    let U' : Set X := h₃ ⁻¹' {ULift.up.{u} M5.a, ULift.up.{u} M5.u}
    let V' : Set X := h₃ ⁻¹' {ULift.up.{u} M5.b, ULift.up.{u} M5.v}
    have hU'_open : IsOpen U' := isOpen_preimage_m5_au (X := X) h₃
    have hV'_open : IsOpen V' := isOpen_preimage_m5_bv (X := X) h₃
    have hU'V' : Disjoint U' V' := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> exact nomatch h1.symm.trans h2
    have hK₁U' : K₁ ⊆ U' := by
      intro z hzK₁
      have hmz : m5ToLambda3 (h₃ z) = ULift.up Lambda3.a :=
        (hh₃2 z).trans (mkLambda3Map_apply_mem_left hzK₁)
      exact Or.inl ((m5ToLambda3_eq_a_iff (h₃ z)).mp hmz)
    have hU₀cV' : U₀ᶜ ⊆ V' := by
      intro z hzU₀c
      have hmz : m5ToLambda3 (h₃ z) = ULift.up Lambda3.b :=
        (hh₃2 z).trans (mkLambda3Map_apply_mem_right hzU₀c)
      exact Or.inl ((m5ToLambda3_eq_b_iff (h₃ z)).mp hmz)
    have hV'U₀c : V' ⊆ U₀ᶜ :=
      (hU'V'.mono_left (hU₀_min U' hU'_open hK₁U')).subset_compl_left
    have hEq : U₀ᶜ = V' := Subset.antisymm hU₀cV' hV'U₀c
    rw [← isOpen_compl_iff, hEq]
    exact hV'_open
  refine ⟨U₀, ⟨hU₀_closed, hU₀_open⟩, ?_⟩
  ext y
  constructor
  · intro hy
    by_contra hyUc
    exact disjoint_left.mp hU₀_disj hy ⟨y, hyUc, rfl⟩
  · intro hy
    exact hK₁U₀ (subset_closure ⟨y, hy, rfl⟩)

/-- Equivalently, if `X` is finite and `f : A ⟶ X` satisfies `f ⋧ (M → Λ)`, then
`f ⋧ ({a, b} → {•})`. -/
theorem hasLiftingProperty_disc2ToPt_of_hasLiftingProperty_m5ToLambda3_of_finite
    {A X : TopCat.{u}} [Finite X] {f : A ⟶ X}
    (hf : HasLiftingProperty f m5ToLambda3.{u}) :
    HasLiftingProperty f disc2ToPt.{u} := by
  rw [toPt_eq disc2ToPt.{u}, hasLiftingProperty_toPt_iff]
  intro t
  let U : Set A := t ⁻¹' {ULift.up.{u} Disc2.a}
  have hU : IsClopen U :=
    (isClopen_discrete {ULift.up.{u} Disc2.a}).preimage t.hom.continuous
  obtain ⟨V, hV, hpre⟩ := clopen_pullback_of_hasLiftingProperty_m5ToLambda3_of_finite hf hU
  classical
  refine ⟨TopCat.ofHom ⟨fun x ↦ ULift.up (if x ∈ V then Disc2.a else Disc2.b), ?_⟩, fun y ↦ ?_⟩
  · refine continuous_uliftUp.comp ?_
    rw [continuous_discrete_rng]
    intro d
    cases d
    · have h1 : (fun x : X ↦ if x ∈ V then Disc2.a else Disc2.b) ⁻¹' {Disc2.a} = V := by
        ext x; by_cases hx : x ∈ V <;> simp [hx]
      rw [h1]
      exact hV.isOpen
    · have h2 : (fun x : X ↦ if x ∈ V then Disc2.a else Disc2.b) ⁻¹' {Disc2.b} = Vᶜ := by
        ext x; by_cases hx : x ∈ V <;> simp [hx]
      rw [h2]
      exact hV.isClosed.isOpen_compl
  · change ULift.up (if f y ∈ V then Disc2.a else Disc2.b) = t y
    have hiff : f y ∈ V ↔ t y = ULift.up Disc2.a := by
      change y ∈ f ⁻¹' V ↔ y ∈ U
      rw [hpre]
    rcases hy : t y with ⟨d⟩
    cases d
    · have hfy : f y ∈ V := hiff.mpr hy
      simp [hfy]
    · have hfy : f y ∉ V := fun h ↦ by
        have := hiff.mp h
        rw [hy] at this
        simp at this
      simp [hfy]

/-! ### Trivial Serre fibrations (Section 3.2.3 Corollary) -/

/-- A morphism `p : E ⟶ B` in `TopCat.{u}` is a trivial Serre fibration if it has the right
lifting property with respect to every disk-boundary inclusion `∂𝔻 n ⟶ 𝔻 n`. -/
def IsTrivialSerreFibration {E B : TopCat.{u}} (p : E ⟶ B) : Prop :=
  ∀ n : ℕ, HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} n) p

@[simp]
theorem isTrivialSerreFibration_iff {E B : TopCat.{u}} (p : E ⟶ B) :
    IsTrivialSerreFibration p ↔
      ∀ n : ℕ, HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} n) p :=
  Iff.rfl

/-- Every disk-boundary inclusion `∂𝔻 n ⟶ 𝔻 n` is a closed embedding. -/
theorem isClosedEmbedding_diskBoundaryInclusion (n : ℕ) :
    Topology.IsClosedEmbedding (TopCat.diskBoundaryInclusion.{u} n) := by
  have hcont : Continuous (TopCat.diskBoundaryInclusion.{u} n) :=
    (TopCat.diskBoundaryInclusion.{u} n).hom.continuous
  have hinj : Function.Injective (TopCat.diskBoundaryInclusion.{u} n) :=
    (TopCat.mono_iff_injective (TopCat.diskBoundaryInclusion.{u} n)).mp inferInstance
  have _ : T2Space (TopCat.disk.{u} n) := by
    change T2Space (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    exact IsEmbedding.uliftDown.t2Space
  exact hcont.isClosedEmbedding hinj

private lemma completelyNormalSpace_disk (n : ℕ) :
    CompletelyNormalSpace (TopCat.disk.{u} n) := by
  change CompletelyNormalSpace (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
  have _ : CompletelyNormalSpace (EuclideanSpace ℝ (Fin n)) :=
    completelyNormalSpace_of_pseudoMetricSpace (EuclideanSpace ℝ (Fin n))
  infer_instance

/-- The barycentric subdivision morphism `M → Λ` is a trivial Serre fibration. -/
theorem isTrivialSerreFibration_m5ToLambda3 :
    IsTrivialSerreFibration m5ToLambda3.{u} := by
  intro n
  have _ : CompletelyNormalSpace (TopCat.disk.{u} n) := completelyNormalSpace_disk n
  exact hasLiftingProperty_m5ToLambda3_of_isClosedEmbedding
    (isClosedEmbedding_diskBoundaryInclusion.{u} n)

/-- The terminal morphism `Λ → •` is a trivial Serre fibration. -/
theorem isTrivialSerreFibration_lambda3ToPt :
    IsTrivialSerreFibration lambda3ToPt.{u} := fun n ↦
  hasLiftingProperty_lambda3ToPt_of_isClosedEmbedding
    (isClosedEmbedding_diskBoundaryInclusion.{u} n)

/-- Every morphism in `{M → Λ, Λ → •}^{lr}` is a trivial Serre fibration. -/
theorem isTrivialSerreFibration_of_mem_rlp_llp_contractibleGenProp
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : contractibleGenProp.{u}.llp.rlp p) :
    IsTrivialSerreFibration p := by
  intro n
  have hmem : contractibleGenProp.{u}.llp (TopCat.diskBoundaryInclusion.{u} n) := by
    rw [llp_contractibleGenProp_iff]
    exact ⟨isTrivialSerreFibration_m5ToLambda3 n, isTrivialSerreFibration_lambda3ToPt n⟩
  exact hp _ hmem

/-- Every morphism in `{M → Λ}^{lr}` is a trivial Serre fibration. -/
theorem isTrivialSerreFibration_of_mem_rlp_llp_m5ToLambda3Prop
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : m5ToLambda3Prop.{u}.llp.rlp p) :
    IsTrivialSerreFibration p := by
  intro n
  have hmem : m5ToLambda3Prop.{u}.llp (TopCat.diskBoundaryInclusion.{u} n) := by
    rw [llp_m5ToLambda3Prop_iff]
    exact isTrivialSerreFibration_m5ToLambda3 n
  exact hp _ hmem

private lemma isClosedEmbedding_disk_ι₀ (n : ℕ) :
    Topology.IsClosedEmbedding
      (TopCat.ι₀ : TopCat.disk.{u} n ⟶ (TopCat.disk.{u} n ⊗ TopCat.I.{u} : TopCat.{u})) := by
  let ι : TopCat.disk.{u} n ⟶ (TopCat.disk.{u} n ⊗ TopCat.I.{u} : TopCat.{u}) := TopCat.ι₀
  have hcont : Continuous ι := ι.hom.continuous
  have hinj : Function.Injective ι := fun _ _ hxy ↦ congrArg Prod.fst hxy
  have _ : T2Space (TopCat.disk.{u} n) := by
    change T2Space (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    exact IsEmbedding.uliftDown.t2Space
  have _ : T2Space TopCat.I.{u} := TopCat.I.homeomorph.{u}.isEmbedding.t2Space
  have _ : T2Space ((TopCat.disk.{u} n ⊗ TopCat.I.{u} : TopCat.{u})) := by
    change T2Space (TopCat.disk.{u} n × TopCat.I.{u})
    infer_instance
  exact hcont.isClosedEmbedding hinj

private lemma completelyNormalSpace_disk_tensor_I (n : ℕ) :
    CompletelyNormalSpace ((TopCat.disk.{u} n ⊗ TopCat.I.{u} : TopCat.{u})) := by
  change CompletelyNormalSpace (TopCat.disk.{u} n × TopCat.I.{u})
  let e : (TopCat.disk.{u} n × TopCat.I.{u}) ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval) :=
    Homeomorph.prodCongr Homeomorph.ulift TopCat.I.homeomorph.{u}
  have _ : CompletelyNormalSpace
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval) :=
    completelyNormalSpace_of_pseudoMetricSpace _
  exact e.isInducing.completelyNormalSpace

/-- `M → Λ` is a Serre fibration in `TauCeti.TopCat.serreFibrations`. -/
theorem mem_serreFibrations_m5ToLambda3 :
    TauCeti.TopCat.serreFibrations m5ToLambda3.{u} := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_hasLiftingProperty]
  intro n
  exact @hasLiftingProperty_m5ToLambda3_of_isClosedEmbedding _ _ _ _
    (completelyNormalSpace_disk_tensor_I n) _ (isClosedEmbedding_disk_ι₀ n)

/-- `Λ → •` is a Serre fibration in `TauCeti.TopCat.serreFibrations`. -/
theorem mem_serreFibrations_lambda3ToPt :
    TauCeti.TopCat.serreFibrations lambda3ToPt.{u} := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_hasLiftingProperty]
  intro n
  exact hasLiftingProperty_lambda3ToPt_of_isClosedEmbedding (isClosedEmbedding_disk_ι₀ n)

/-- Every morphism in `{M → Λ, Λ → •}^{lr}` is a Serre fibration in
`TauCeti.TopCat.serreFibrations`. -/
theorem mem_serreFibrations_of_mem_rlp_llp_contractibleGenProp
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : contractibleGenProp.{u}.llp.rlp p) :
    TauCeti.TopCat.serreFibrations p := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_hasLiftingProperty]
  intro n
  have hmem : contractibleGenProp.{u}.llp
      (TopCat.ι₀ : TopCat.disk.{u} n ⟶ (TopCat.disk.{u} n ⊗ TopCat.I.{u} : TopCat.{u})) := by
    rw [llp_contractibleGenProp_iff]
    exact ⟨(TauCeti.TopCat.mem_serreFibrations_iff_hasLiftingProperty.mp
        mem_serreFibrations_m5ToLambda3) n,
      (TauCeti.TopCat.mem_serreFibrations_iff_hasLiftingProperty.mp
        mem_serreFibrations_lambda3ToPt) n⟩
  exact hp _ hmem

end Papers.arxiv_2409_20464
