module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "The Heawood approach to
   Tait colorings and defining vertex sets", arXiv:2411.15992, https://arxiv.org/abs/2411.15992v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15992.CircularLadder

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2411_15992.Zebra

/-!
# Rank of the Main SLE, Zebra Defining-Set Criteria, and Upper Bounds on Tait Colorings

This module establishes the main algebraic-geometric theorems of E. Yu. Lerner
(`arXiv:2411.15992v1`) under standard Lean axioms:

1. **Empty-zebra equivalence and exact rank dichotomy**: on a finite `2`-vertex-connected cubic
   planar map with `2n` vertices, `∅` is a zebra if and only if `G` is bipartite; the rank of the
   main SLE over `ZMod 3` equals `n + 1` when `G` is non-bipartite (with all `n + 1` internal-face
   equations linearly independent and kernel dimension `n - 1`) and `n` when `G` is bipartite.
2. **Zebra criterion for dependent variables and free/defining sets**: for non-bipartite `G`,
   variables indexed by `S ⊆ V` are linearly dependent in the main SLE if and only if `S` contains
   a zebra (in particular, every set of `n` vertices contains a zebra); indices of free variables
   in the main SLE exist, form defining vertex sets of cardinality `n - 1` from which all remaining
   spin values are uniquely calculated, and no set containing a zebra (hence no `n`-vertex set) is
   a minimal defining set.
3. **Tait coloring upper bounds**: every finite `2`-vertex-connected non-bipartite planar cubic
   simple graph `G` with `2n` vertices satisfies `χ'_3(G) ≤ 3 · 2^(n - 1)`, refined on any planar
   map `(G, R)` to `χ'_3(G) ≤ 3 · 2^(m(G))` where `m(G)` (`minDefiningSetCard R`) is the minimum
   cardinality of a minimal defining vertex set, with equality `χ'_3(CL_3) = 6 = 3 · 2^(3 - 1)` and
   `m(CL_3) = 1` on the triangular prism.

## Main declarations

- Empty-zebra converse and main-SLE rank:
  `Papers.arxiv_2411_15992.mainSLECombLinearMap`,
  `Papers.arxiv_2411_15992.isZebra_empty_iff_isBipartite`,
  `Papers.arxiv_2411_15992.linearIndependent_mainSLEEquations_of_not_isBipartite`,
  `Papers.arxiv_2411_15992.surjective_mainSLEMap_of_not_isBipartite`,
  `Papers.arxiv_2411_15992.finrank_range_mainSLEMap_of_not_isBipartite`,
  `Papers.arxiv_2411_15992.finrank_ker_mainSLEMap_of_not_isBipartite`,
  `Papers.arxiv_2411_15992.finrank_range_mainSLEMap_of_isBipartite`,
  `Papers.arxiv_2411_15992.finrank_range_mainSLEMap`.
- Dependent variables, free variable sets, and minimal defining sets:
  `Papers.arxiv_2411_15992.isMainSLEDependentVars_iff_exists_isZebra_subset`,
  `Papers.arxiv_2411_15992.isMainSLEDependentVars_of_ncard_eq`,
  `Papers.arxiv_2411_15992.exists_isZebra_subset_of_ncard_eq`,
  `Papers.arxiv_2411_15992.exists_isMainSLEFreeSet`,
  `Papers.arxiv_2411_15992.ncard_eq_of_isMainSLEFreeSet_of_not_isBipartite`,
  `Papers.arxiv_2411_15992.exists_isMainSLEFreeSet_of_not_isBipartite`,
  `Papers.arxiv_2411_15992.isMainSLEFreeSet_iff_ncard_and_no_zebra`,
  `Papers.arxiv_2411_15992.mainSLEExtend`,
  `Papers.arxiv_2411_15992.isHeawoodVector_mainSLEExtend_iff`,
  `Papers.arxiv_2411_15992.not_isMinimalDefiningSet_of_isZebra_subset`,
  `Papers.arxiv_2411_15992.not_isMinimalDefiningSet_of_ncard_eq`.
- Tait coloring bounds and minimal-defining-set invariant:
  `Papers.arxiv_2411_15992.taitColoringCount_le_three_mul_two_pow`,
  `Papers.arxiv_2411_15992.minDefiningSetCard`,
  `Papers.arxiv_2411_15992.taitColoringCount_le_three_mul_two_pow_minDefiningSetCard`,
  `Papers.arxiv_2411_15992.minDefiningSetCard_cl3Rot`,
  `Papers.arxiv_2411_15992.eq_of_isProperForFace_card_three`.

## Source correspondence

- Section 1 (`main.tex`, lines 90–115): `th:system`, bipartite
  rank `n` note (line 95), `th:defset`, and `concl` (`eq:chiGneq`).
- Section 2.3 (`main.tex`, lines 244–256): sufficiency of
  bipartiteness for the empty zebra (line 244) and proofs of `th:system`, `th:defset`, and `concl`.
- Section 3 (`main.tex`, lines 276–284): sharpness of `3 · 2^(n - 1)`
  at `CL_3`, strengthened bound `χ'_3(G) ≤ 3 · 2^(m(G))`, and equal-spin property of proper
  triangular faces.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15992

open Finset Function SimpleGraph

/-! ### 1. Transpose Linear Map, Empty-Zebra Equivalence, and Main-SLE Rank Dichotomy -/

section RankAndEmptyZebra
variable {V : Type*}

/-- Linear map sending an internal-face weight vector `c : InternalFace R f_out → ZMod 3` to the
vertex coefficient vector `mainSLEComb R f_out c` of the corresponding equation combination. -/
noncomputable def mainSLECombLinearMap {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) : (InternalFace R f_out → ZMod 3) →ₗ[ZMod 3] (V → ZMod 3) where
  toFun := mainSLEComb R f_out
  map_add' c₁ c₂ := funext (mainSLEComb_add R f_out c₁ c₂)
  map_smul' a c := funext (mainSLEComb_smul R f_out a c)

@[simp, grind =] theorem mainSLECombLinearMap_apply {G : SimpleGraph V} [Fintype V]
    (R : G.RotationScheme) (f_out : Face R) (c : InternalFace R f_out → ZMod 3) (v : V) :
    mainSLECombLinearMap R f_out c v = mainSLEComb R f_out c v := by
  unfold mainSLECombLinearMap; rfl

/-- Membership in `ker (mainSLECombLinearMap R f_out)` means empty equation-combination support. -/
theorem mem_ker_mainSLECombLinearMap_iff {G : SimpleGraph V} [Fintype V] (R : G.RotationScheme)
    (f_out : Face R) (c : InternalFace R f_out → ZMod 3) :
    c ∈ LinearMap.ker (mainSLECombLinearMap R f_out) ↔ mainSLECombSupport R f_out c = ∅ := by
  rw [LinearMap.mem_ker, funext_iff, Set.eq_empty_iff_forall_notMem]
  simp [mem_mainSLECombSupport_iff]

private noncomputable def piDualLinearEquiv (α : Type*) [Fintype α] :
    (α → ZMod 3) ≃ₗ[ZMod 3] Module.Dual (ZMod 3) (α → ZMod 3) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ : (α → ZMod 3) →ₗ[ZMod 3] Module.Dual (ZMod 3) (α → ZMod 3) :=
    { toFun := fun w ↦
        { toFun := fun σ ↦ ∑ a : α, w a * σ a
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r σ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let inv : Module.Dual (ZMod 3) (α → ZMod 3) → (α → ZMod 3) :=
    fun L a ↦ L (Pi.single a 1)
  have hleft : Function.LeftInverse inv φ := fun w ↦ funext fun a ↦ by
    dsimp only [inv, φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_single a (fun b _ hba ↦ by simp [Pi.single_eq_of_ne hba])
      (fun ha ↦ (ha (mem_univ a)).elim) |>.trans (by simp)
  have hright : Function.RightInverse inv φ := fun L ↦ LinearMap.ext fun σ ↦ by
    have hσ : σ = ∑ a : α, σ a • Pi.single a (1 : ZMod 3) := by
      ext b; rw [Finset.sum_apply, Finset.sum_eq_single b
        (fun a _ hab ↦ by simp [Pi.single_eq_of_ne (Ne.symm hab)])
        (fun hb ↦ (hb (mem_univ b)).elim)]; simp
    dsimp only [inv, φ, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [hσ]
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  exact LinearEquiv.ofLinearMap φ
    { toFun := inv
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (LinearMap.ext hright) (LinearMap.ext hleft)

private lemma piDualLinearEquiv_apply (α : Type*) [Fintype α] (w σ : α → ZMod 3) :
    piDualLinearEquiv α w σ = ∑ a : α, w a * σ a := by
  unfold piDualLinearEquiv; rfl

private lemma finrank_range_mainSLEMap_add_ker_comb [Fintype V] {G : SimpleGraph V}
    (R : G.RotationScheme) (f_out : Face R) :
    Module.finrank (ZMod 3) (LinearMap.range (mainSLEMap R f_out)) +
      Module.finrank (ZMod 3) (LinearMap.ker (mainSLECombLinearMap R f_out)) =
      Nat.card (InternalFace R f_out) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  let eF := piDualLinearEquiv (InternalFace R f_out)
  let eV := piDualLinearEquiv V
  have hcomm : (mainSLEMap R f_out).dualMap.comp eF.toLinearMap =
      eV.toLinearMap.comp (mainSLECombLinearMap R f_out) :=
    LinearMap.ext fun c ↦ LinearMap.ext fun σ ↦ by
      simp only [eF, eV, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply,
        piDualLinearEquiv_apply, mainSLECombLinearMap_apply]
      exact (sum_mainSLEComb_mul_eq_sum_mul_mainSLEMap R f_out c σ).symm
  have hker : Module.finrank (ZMod 3) (LinearMap.ker (mainSLECombLinearMap R f_out)) =
      Module.finrank (ZMod 3) (LinearMap.ker (mainSLEMap R f_out).dualMap) := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨eF x.1, by
          rw [LinearMap.mem_ker]
          have hx : (eV.toLinearMap.comp (mainSLECombLinearMap R f_out)) x.1 = 0 := by
            simp [LinearMap.mem_ker.mp x.2]
          rwa [← hcomm] at hx⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add eF _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eF _ _) }
      ⟨fun x y h ↦ Subtype.ext (eF.injective (congrArg Subtype.val h)), fun y ↦ by
        refine ⟨⟨eF.symm y.1, ?_⟩, Subtype.ext (eF.apply_symm_apply y.1)⟩
        rw [LinearMap.mem_ker]
        apply eV.injective
        change (eV.toLinearMap.comp (mainSLECombLinearMap R f_out)) (eF.symm y.1) = eV 0
        rw [← hcomm, map_zero]; simp [LinearMap.mem_ker.mp y.2]⟩)
  have hdual_card : Module.finrank (ZMod 3) (Module.Dual (ZMod 3) (InternalFace R f_out → ZMod 3)) =
      Nat.card (InternalFace R f_out) := by
    rw [← eF.finrank_eq, Module.finrank_pi (R := ZMod 3), Nat.card_eq_fintype_card]
  rw [hker, ← LinearMap.finrank_range_dualMap_eq_finrank_range (mainSLEMap R f_out),
    LinearMap.finrank_range_add_finrank_ker, hdual_card]

private lemma dart_const_of_fst_symm {G : SimpleGraph V} (hconn : G.Connected) {α : Type*}
    (f : G.Dart → α) (hfst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → f d₁ = f d₂)
    (hsymm : ∀ d : G.Dart, f d.symm = f d) (d₁ d₂ : G.Dart) : f d₁ = f d₂ := by
  have hwalk : ∀ {u w : V} (p : G.Walk u w) (e₁ e₂ : G.Dart),
      e₁.fst = u → e₂.fst = w → f e₁ = f e₂ := by
    intro u w p; induction p with
    | nil => intro e₁ e₂ h1 h2; exact hfst e₁ e₂ (h1.trans h2.symm)
    | @cons a b _ hab _ ih =>
      intro e₁ e₂ h1 h2; let e : G.Dart := ⟨(a, b), hab⟩
      exact (hfst e₁ e h1).trans ((hsymm e).symm.trans (ih e.symm e₂ rfl h2))
  obtain ⟨p⟩ := hconn.preconnected d₁.fst d₂.fst; exact hwalk p d₁ d₂ rfl rfl

private lemma finrank_ker_mainSLECombLinearMap_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) :
    Module.finrank (ZMod 3) (LinearMap.ker (mainSLECombLinearMap R f_out)) ≤ 1 := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  have hconn := connected_of_twoConnected h2
  obtain ⟨e₀, he₀⟩ := edgeSet_nonempty_of_twoConnected h2
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    let d₀ : G.Dart := ⟨(u₀, v₀), he₀⟩
    have hdiff_zero : ∀ x y z : ZMod 3, x + y + z = 0 → y - x = z - y ∧ z - y = x - z := by decide
    have hcFull_add : ∀ (c₁ c₂ : InternalFace R f_out → ZMod 3) (f : Face R),
        cFull f_out (c₁ + c₂) f = cFull f_out c₁ f + cFull f_out c₂ f := fun c₁ c₂ f ↦ by
      by_cases hf : f ≠ f_out
      · rw [cFull_coe _ _ ⟨f, hf⟩, cFull_coe _ _ ⟨f, hf⟩, cFull_coe _ _ ⟨f, hf⟩]; rfl
      · push Not at hf; subst f; simp
    have hcFull_smul : ∀ (a : ZMod 3) (c : InternalFace R f_out → ZMod 3) (f : Face R),
        cFull f_out (a • c) f = a * cFull f_out c f := fun a c f ↦ by
      by_cases hf : f ≠ f_out
      · rw [cFull_coe _ _ ⟨f, hf⟩, cFull_coe _ _ ⟨f, hf⟩]; rfl
      · push Not at hf; subst f; simp
    let L : LinearMap.ker (mainSLECombLinearMap R f_out) →ₗ[ZMod 3] ZMod 3 :=
      { toFun := fun c ↦ cFull f_out c.1 (faceOf R d₀.symm) - cFull f_out c.1 (faceOf R d₀)
        map_add' := fun c₁ c₂ ↦ by rw [Submodule.coe_add, hcFull_add, hcFull_add]; ring
        map_smul' := fun a c ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, SetLike.val_smul]
          rw [hcFull_smul, hcFull_smul]; ring }
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨c, hc⟩ hc0; apply Subtype.ext
      let spinDiff : G.Dart → ZMod 3 :=
        fun d ↦ cFull f_out c (faceOf R d.symm) - cFull f_out c (faceOf R d)
      have hsymm : ∀ d : G.Dart, spinDiff d.symm = -spinDiff d := fun d ↦ by simp [spinDiff]
      have hrot : ∀ d : G.Dart, spinDiff (R.rot d) = spinDiff d ∧
          spinDiff (R.rot (R.rot d)) = spinDiff d := fun d ↦ by
        have hsum := mainSLEComb_three_faces h2 hcub hR f_out c (d := d) rfl
        have hc_v : mainSLEComb R f_out c d.fst = 0 := congrFun (LinearMap.mem_ker.mp hc) d.fst
        rw [hc_v] at hsum
        obtain ⟨h1, h2'⟩ := hdiff_zero _ _ _ hsum.symm
        have hrot3 : R.rot (R.rot (R.rot d)) = d := by
          simpa [pow_succ', Equiv.Perm.mul_apply] using (outgoingDarts_cubic_orbit hcub R d).2.2.2.1
        have hs0 : spinDiff d = cFull f_out c (faceOf R (R.rot d)) - cFull f_out c (faceOf R d) :=
          by dsimp only [spinDiff]; rw [← faceOf_rot_eq_symm R d]
        have hs1 : spinDiff (R.rot d) =
            cFull f_out c (faceOf R (R.rot (R.rot d))) - cFull f_out c (faceOf R (R.rot d)) := by
          dsimp only [spinDiff]; rw [← faceOf_rot_eq_symm R (R.rot d)]
        have hs2 : spinDiff (R.rot (R.rot d)) =
            cFull f_out c (faceOf R d) - cFull f_out c (faceOf R (R.rot (R.rot d))) := by
          dsimp only [spinDiff]; rw [← faceOf_rot_eq_symm R (R.rot (R.rot d)), hrot3]
        exact ⟨hs1.trans (h1.symm.trans hs0.symm),
          hs2.trans (h2'.symm.trans (h1.symm.trans hs0.symm))⟩
      have hfst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → spinDiff d₁ = spinDiff d₂ := fun d₁ d₂ hf ↦ by
        have hd₂ : d₂ ∈ ({d₁, R.rot d₁, R.rot (R.rot d₁)} : Set G.Dart) := by
          rw [← outgoingDarts_eq_of_cubic hcub R (d := d₁) rfl]; exact hf.symm
        rcases hd₂ with rfl | rfl | rfl
        · rfl
        · exact (hrot d₁).1.symm
        · exact (hrot d₁).2.symm
      have hd₀_zero : spinDiff d₀ = 0 := LinearMap.mem_ker.mp hc0
      have hz := dart_const_of_fst_symm hconn (fun d ↦ spinDiff d == 0)
        (fun d₁ d₂ hf ↦ by simp [hfst d₁ d₂ hf]) (fun d ↦ by simp [hsymm d])
      have hall_zero : ∀ d : G.Dart, cFull f_out c (faceOf R d.symm) = cFull f_out c (faceOf R d) :=
        fun d ↦ sub_eq_zero.mp (beq_iff_eq.mp ((hz d d₀).trans (beq_iff_eq.mpr hd₀_zero)))
      have hface_fst : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst →
          cFull f_out c (faceOf R d₁) = cFull f_out c (faceOf R d₂) := fun d₁ d₂ hf ↦ by
        have hd₂ : d₂ ∈ ({d₁, R.rot d₁, R.rot (R.rot d₁)} : Set G.Dart) := by
          rw [← outgoingDarts_eq_of_cubic hcub R (d := d₁) rfl]; exact hf.symm
        rcases hd₂ with rfl | rfl | rfl
        · rfl
        · rw [faceOf_rot_eq_symm R d₁, hall_zero]
        · rw [faceOf_rot_eq_symm R (R.rot d₁), hall_zero, faceOf_rot_eq_symm R d₁, hall_zero]
      obtain ⟨d_out, hd_out⟩ := faceOf_surjective R f_out
      funext ⟨f, hf⟩; obtain ⟨df, hdf⟩ := faceOf_surjective R f
      have heq := dart_const_of_fst_symm hconn (fun d ↦ cFull f_out c (faceOf R d))
        hface_fst hall_zero df d_out
      rw [hdf, hd_out, cFull_fout, cFull_coe f_out c ⟨f, hf⟩] at heq; exact heq
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at hle

/-- On a finite `2`-vertex-connected bipartite cubic planar map `(G, R)`, there exists a nonzero
internal-face weight vector `c ≠ 0` whose equation combination has empty support. -/
theorem exists_combSupport_eq_empty_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hbip : G.IsBipartite) :
    ∃ c : InternalFace R f_out → ZMod 3, c ≠ 0 ∧ mainSLECombSupport R f_out c = ∅ := by
  classical
  obtain ⟨col⟩ := hbip
  obtain ⟨e₀, he₀⟩ := edgeSet_nonempty_of_twoConnected h2
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    let d₀ : G.Dart := ⟨(u₀, v₀), he₀⟩
    let σ₀ : HeawoodVector R := ⟨bipartiteSpin col, isHeawoodVector_bipartiteSpin h2 hR col⟩
    let t := heawoodToTait h2 hcub hR d₀ σ₀
    let ψ : G.Dart → ZMod 3 := fun d ↦ t.val ⟨d.edge, d.edge_mem⟩ + if col d.fst = 0 then 0 else 1
    have ht_rot : ∀ d : G.Dart, t.val ⟨(R.rot d).edge, (R.rot d).edge_mem⟩ =
        t.val ⟨d.edge, d.edge_mem⟩ + bipartiteSpin col d.fst := fun d ↦ by
      rw [heawoodToTait_dartColor h2 hcub hR d₀ σ₀ (R.rot d),
        heawoodToTait_dartColor h2 hcub hR d₀ σ₀ d]
      exact heawood_colDart_step h2 hcub hR d₀ σ₀ d
    have ht_symm : ∀ d : G.Dart, t.val ⟨d.symm.edge, d.symm.edge_mem⟩ =
        t.val ⟨d.edge, d.edge_mem⟩ := fun d ↦ congrArg t.val (Subtype.ext d.edge_symm)
    have hfin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hψ_facePerm : ∀ d : G.Dart, ψ (R.facePerm d) = ψ d := fun d ↦ by
      dsimp only [ψ]
      have hfp_edge : t.val ⟨(R.facePerm d).edge, (R.facePerm d).edge_mem⟩ =
          t.val ⟨d.edge, d.edge_mem⟩ + bipartiteSpin col d.snd := by
        change t.val ⟨(R.rot d.symm).edge, (R.rot d.symm).edge_mem⟩ = _
        rw [ht_rot d.symm, ht_symm d]; rfl
      rw [hfp_edge, R.fst_facePerm]
      have hne_col : col d.fst ≠ col d.snd := col.valid d.adj
      rcases hfin2_cases (col d.fst) with h1 | h1 <;>
        rcases hfin2_cases (col d.snd) with h2' | h2'
      · exact (hne_col (h1.trans h2'.symm)).elim
      · simp only [bipartiteSpin_apply, h1, h2', show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; ring
      · simp only [bipartiteSpin_apply, h1, h2', show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; ring
      · exact (hne_col (h1.trans h2'.symm)).elim
    have hψ_zpow : ∀ (z : ℤ) (d : G.Dart), ψ ((R.facePerm ^ z) d) = ψ d := fun z ↦
      Int.induction_on z (fun _ ↦ by simp)
        (fun _ ih d ↦ by rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hψ_facePerm, ih])
        (fun n ih d ↦ by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          have h := hψ_facePerm (R.facePerm⁻¹ ((R.facePerm ^ (-(n : ℤ))) d))
          rw [Equiv.Perm.inv_def, R.facePerm.apply_symm_apply] at h; exact h.symm.trans (ih d))
    let Φ : Face R → ZMod 3 := Quotient.lift ψ fun d₁ d₂ ⟨z, hz⟩ ↦ by rw [← hz, hψ_zpow]
    have hΦ_mk : ∀ d : G.Dart, Φ (faceOf R d) = ψ d := fun _ ↦ rfl
    have hΦ_step : ∀ d : G.Dart, Φ (faceOf R d.symm) - Φ (faceOf R d) = bipartiteSpin col d.fst :=
      fun d ↦ by
        have hsymm_fst : d.symm.fst = d.snd := rfl
        rw [hΦ_mk, hΦ_mk]; dsimp only [ψ]; rw [ht_symm d, hsymm_fst]
        have hne_col : col d.fst ≠ col d.snd := col.valid d.adj
        rcases hfin2_cases (col d.fst) with h1 | h1 <;>
          rcases hfin2_cases (col d.snd) with h2' | h2'
        · exact (hne_col (h1.trans h2'.symm)).elim
        · simp only [bipartiteSpin_apply, h1, h2', show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; ring
        · simp only [bipartiteSpin_apply, h1, h2', show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; ring
        · exact (hne_col (h1.trans h2'.symm)).elim
    let c : InternalFace R f_out → ZMod 3 := fun f ↦ Φ f.val - Φ f_out
    have hcFull_eq : ∀ f : Face R, cFull f_out c f = Φ f - Φ f_out := fun f ↦ by
      by_cases hf : f ≠ f_out
      · rw [cFull_coe f_out c ⟨f, hf⟩]
      · push Not at hf; subst f; simp
    refine ⟨c, ?_, ?_⟩
    · obtain ⟨d_out, hd_out⟩ := faceOf_surjective R f_out
      have hf1_ne : faceOf R d_out.symm ≠ f_out := by
        rw [← hd_out]; exact (faceOf_ne_faceOf_symm h2 hR d_out).symm
      intro hc0
      have h0 : c ⟨faceOf R d_out.symm, hf1_ne⟩ = 0 := congrFun hc0 _
      dsimp only [c] at h0
      rw [← hd_out, hΦ_step d_out] at h0
      exact (isHeawoodVector_bipartiteSpin h2 hR col).1 d_out.fst h0
    · rw [← mem_ker_mainSLECombLinearMap_iff, LinearMap.mem_ker]; funext v
      obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hcub.degree_eq v]; decide)
      let d : G.Dart := ⟨(v, w), hvw⟩
      rw [mainSLECombLinearMap_apply, mainSLEComb_three_faces h2 hcub hR f_out c (d := d) rfl,
        hcFull_eq, hcFull_eq, hcFull_eq]
      have h1 : Φ (faceOf R (R.rot d)) = Φ (faceOf R d) + bipartiteSpin col v := by
        rw [faceOf_rot_eq_symm R d]; change _ = _ + bipartiteSpin col d.fst
        rw [← hΦ_step d]; ring
      have h2' : Φ (faceOf R (R.rot (R.rot d))) =
          Φ (faceOf R (R.rot d)) + bipartiteSpin col v := by
        rw [faceOf_rot_eq_symm R (R.rot d)]
        have hs := hΦ_step (R.rot d); rw [R.fst_rot d] at hs
        change _ = _ + bipartiteSpin col d.fst; rw [← hs]; ring
      rw [h2', h1]
      have h3z : ∀ a s : ZMod 3,
          (a - Φ f_out) + (a + s - Φ f_out) + (a + s + s - Φ f_out) = 0 := by
        have h3 : ∀ x y z : ZMod 3, (x - z) + (x + y - z) + (x + y + y - z) = 0 := by decide
        exact fun a s ↦ h3 a s (Φ f_out)
      exact h3z (Φ (faceOf R d)) (bipartiteSpin col v)

/-- On a finite `2`-vertex-connected bipartite cubic planar map, the empty set `∅` is a zebra. -/
theorem isZebra_empty_of_isBipartite [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {f_out : Face R} (hbip : G.IsBipartite) :
    IsZebra R f_out ∅ := by
  obtain ⟨c, hc_ne, hemp⟩ := exists_combSupport_eq_empty_of_isBipartite h2 hcub hR f_out hbip
  obtain ⟨Z, hZ_sub⟩ := exists_zebra_subset_mainSLECombSupport_of_ne_zero h2 hcub hR hc_ne
  rw [hemp, Set.subset_empty_iff] at hZ_sub
  exact ⟨Z, hZ_sub.symm⟩

/-- On a finite `2`-vertex-connected cubic planar map, the empty set `∅` is a zebra if and only if
`G` is bipartite. -/
theorem isZebra_empty_iff_isBipartite [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {f_out : Face R} :
    IsZebra R f_out ∅ ↔ G.IsBipartite :=
  ⟨isBipartite_of_isZebra_empty h2 hcub hR, isZebra_empty_of_isBipartite h2 hcub hR⟩

/-- When `G` is bipartite, the kernel of `mainSLECombLinearMap R f_out` has dimension `1`. -/
theorem finrank_ker_mainSLECombLinearMap_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hbip : G.IsBipartite) :
    Module.finrank (ZMod 3) (LinearMap.ker (mainSLECombLinearMap R f_out)) = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hle := finrank_ker_mainSLECombLinearMap_le_one h2 hcub hR f_out
  obtain ⟨c, hc_ne, hemp⟩ := exists_combSupport_eq_empty_of_isBipartite h2 hcub hR f_out hbip
  have hpos : 0 < Module.finrank (ZMod 3) (LinearMap.ker (mainSLECombLinearMap R f_out)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨c, (mem_ker_mainSLECombLinearMap_iff R f_out c).mpr hemp⟩,
        fun h0 ↦ hc_ne (congrArg Subtype.val h0)⟩
  omega

/-- When `G` is non-bipartite, `mainSLECombLinearMap R f_out` has trivial kernel. -/
theorem ker_mainSLECombLinearMap_eq_bot_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite) :
    LinearMap.ker (mainSLECombLinearMap R f_out) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro c hc
  by_contra hc_ne
  exact hnb (isBipartite_of_mainSLECombSupport_eq_empty h2 hcub hR hc_ne
    ((mem_ker_mainSLECombLinearMap_iff R f_out c).mp hc))

/-- For a non-bipartite finite `2`-vertex-connected cubic planar map, all internal-face equations in
the main SLE are linearly independent over `ZMod 3`. -/
theorem linearIndependent_mainSLEEquations_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite) :
    LinearIndependent (ZMod 3)
      (fun f : InternalFace R f_out ↦ (LinearMap.proj f).comp (mainSLEMap R f_out)) := by
  classical
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  rw [Fintype.linearIndependent_iff]; intro c hc_sum
  have hker : c ∈ LinearMap.ker (mainSLECombLinearMap R f_out) := by
    rw [LinearMap.mem_ker]; funext v
    have hev := congrArg (fun L : (V → ZMod 3) →ₗ[ZMod 3] ZMod 3 ↦ L (Pi.single v 1)) hc_sum
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul, LinearMap.zero_apply] at hev
    have hpair := sum_mainSLEComb_mul_eq_sum_mul_mainSLEMap R f_out c (Pi.single v 1)
    have hL1 : ∑ u : V, mainSLEComb R f_out c u * (Pi.single v (1 : ZMod 3) : V → ZMod 3) u =
        mainSLEComb R f_out c v := Finset.sum_eq_single v
      (fun u _ huv ↦ by simp [Pi.single_eq_of_ne huv])
      (fun hv ↦ (hv (mem_univ v)).elim) |>.trans (by simp)
    rw [mainSLECombLinearMap_apply, ← hL1, hpair]; exact hev
  rw [ker_mainSLECombLinearMap_eq_bot_of_not_isBipartite h2 hcub hR f_out hnb,
    Submodule.mem_bot] at hker
  exact fun f ↦ congrFun hker f

/-- For a non-bipartite finite `2`-vertex-connected cubic planar map, `mainSLEMap R f_out` is
surjective. -/
theorem surjective_mainSLEMap_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite) :
    Function.Surjective (mainSLEMap R f_out) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype (InternalFace R f_out) := Fintype.ofFinite (InternalFace R f_out)
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hsum := finrank_range_mainSLEMap_add_ker_comb R f_out
  rw [ker_mainSLECombLinearMap_eq_bot_of_not_isBipartite h2 hcub hR f_out hnb,
    finrank_bot, add_zero, Nat.card_eq_fintype_card] at hsum
  rw [hsum, Module.finrank_pi (R := ZMod 3)]

/-- For a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, the rank
of the main SLE over `ZMod 3` equals `n + 1`. -/
theorem finrank_range_mainSLEMap_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite)
    {n : ℕ} (hV : Fintype.card V = 2 * n) :
    Module.finrank (ZMod 3) (LinearMap.range (mainSLEMap R f_out)) = n + 1 := by
  have hsum := finrank_range_mainSLEMap_add_ker_comb R f_out
  rw [ker_mainSLECombLinearMap_eq_bot_of_not_isBipartite h2 hcub hR f_out hnb,
    finrank_bot, add_zero, card_internalFace_eq_of_twoConnected_cubic h2 hcub hR f_out hV] at hsum
  exact hsum

/-- For a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, the
solution space `ker (mainSLEMap R f_out)` has dimension `n - 1`. -/
theorem finrank_ker_mainSLEMap_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite)
    {n : ℕ} (hV : Fintype.card V = 2 * n) :
    Module.finrank (ZMod 3) (LinearMap.ker (mainSLEMap R f_out)) = n - 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hn := two_le_half_card_of_twoConnected_cubic h2 hcub hV
  have h := LinearMap.finrank_range_add_finrank_ker (mainSLEMap R f_out)
  rw [finrank_range_mainSLEMap_of_not_isBipartite h2 hcub hR f_out hnb hV,
    Module.finrank_pi (R := ZMod 3), hV] at h
  omega

/-- For a bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, the rank of
the main SLE over `ZMod 3` equals `n`. -/
theorem finrank_range_mainSLEMap_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hbip : G.IsBipartite)
    {n : ℕ} (hV : Fintype.card V = 2 * n) :
    Module.finrank (ZMod 3) (LinearMap.range (mainSLEMap R f_out)) = n := by
  have hsum := finrank_range_mainSLEMap_add_ker_comb R f_out
  rw [finrank_ker_mainSLECombLinearMap_of_isBipartite h2 hcub hR f_out hbip,
    card_internalFace_eq_of_twoConnected_cubic h2 hcub hR f_out hV] at hsum
  omega

/-- For a bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, the solution
space `ker (mainSLEMap R f_out)` has dimension `n`. -/
theorem finrank_ker_mainSLEMap_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hbip : G.IsBipartite)
    {n : ℕ} (hV : Fintype.card V = 2 * n) :
    Module.finrank (ZMod 3) (LinearMap.ker (mainSLEMap R f_out)) = n := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := LinearMap.finrank_range_add_finrank_ker (mainSLEMap R f_out)
  rw [finrank_range_mainSLEMap_of_isBipartite h2 hcub hR f_out hbip hV,
    Module.finrank_pi (R := ZMod 3), hV] at h
  omega

/-- Complete rank dichotomy for the main SLE on a finite `2`-vertex-connected cubic planar map with
`2n` vertices: the rank equals `n` when `G` is bipartite and `n + 1` when `G` is non-bipartite. -/
theorem finrank_range_mainSLEMap [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) {n : ℕ} (hV : Fintype.card V = 2 * n) :
    (G.IsBipartite ∧ Module.finrank (ZMod 3) (LinearMap.range (mainSLEMap R f_out)) = n) ∨
      (¬ G.IsBipartite ∧
        Module.finrank (ZMod 3) (LinearMap.range (mainSLEMap R f_out)) = n + 1) := by
  by_cases hbip : G.IsBipartite
  · exact Or.inl ⟨hbip, finrank_range_mainSLEMap_of_isBipartite h2 hcub hR f_out hbip hV⟩
  · exact Or.inr ⟨hbip, finrank_range_mainSLEMap_of_not_isBipartite h2 hcub hR f_out hbip hV⟩

/-- Bipartiteness of a finite `2`-vertex-connected cubic planar map with `2n` vertices is
equivalent to the main SLE having rank `n` (rather than `n + 1`). -/
theorem isBipartite_iff_finrank_range_mainSLEMap_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) {n : ℕ}
    (hV : Fintype.card V = 2 * n) :
    G.IsBipartite ↔ Module.finrank (ZMod 3) (LinearMap.range (mainSLEMap R f_out)) = n := by
  refine ⟨fun hbip ↦ finrank_range_mainSLEMap_of_isBipartite h2 hcub hR f_out hbip hV, fun h ↦ ?_⟩
  by_contra hnb
  have h1 := finrank_range_mainSLEMap_of_not_isBipartite h2 hcub hR f_out hnb hV
  omega

end RankAndEmptyZebra

/-! ### 2. Zebra Characterization of Dependent Variables, Free Sets, and Minimal Defining Sets -/

section DependentAndFreeSets
variable {V : Type*}

/-- On any finite `2`-vertex-connected cubic planar map, if the variables indexed by `S` are
linearly dependent in the main SLE, then `S` contains a zebra. -/
theorem exists_isZebra_subset_of_isMainSLEDependentVars [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R} {S : Set V}
    (hdep : IsMainSLEDependentVars R f_out S) :
    ∃ T : Set V, IsZebra R f_out T ∧ T ⊆ S := by
  obtain ⟨c, ⟨v₀, hv₀⟩, hsub⟩ :=
    (isMainSLEDependentVars_iff_exists_combSupport_subset R f_out S).mp hdep
  have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hv₀
  obtain ⟨Z, hZ⟩ := exists_zebra_subset_mainSLECombSupport_of_ne_zero h2 hcub hR hc_ne
  exact ⟨Z.zebraSet, ⟨Z, rfl⟩, hZ.trans hsub⟩

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map, variables indexed by `S ⊆ V`
are linearly dependent in the main SLE if and only if `S` contains a zebra. -/
theorem isMainSLEDependentVars_iff_exists_isZebra_subset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R} (hnb : ¬ G.IsBipartite)
    (S : Set V) :
    IsMainSLEDependentVars R f_out S ↔ ∃ T : Set V, IsZebra R f_out T ∧ T ⊆ S := by
  refine ⟨exists_isZebra_subset_of_isMainSLEDependentVars h2 hcub hR, ?_⟩
  rintro ⟨T, hZ, hTS⟩
  obtain ⟨c, rfl⟩ := isMainSLESupport_of_isZebra h2 hcub hR hZ
  have hne : (mainSLECombSupport R f_out c).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnb (isBipartite_of_isZebra_empty h2 hcub hR (hemp ▸ hZ))
  exact (isMainSLEDependentVars_iff_exists_combSupport_subset R f_out S).mpr ⟨c, hne, hTS⟩

private lemma finrank_dual_ker_mainSLEMap [Fintype V] {G : SimpleGraph V}
    (R : G.RotationScheme) (f_out : Face R) :
    Module.finrank (ZMod 3) (Module.Dual (ZMod 3) (LinearMap.ker (mainSLEMap R f_out))) =
      Module.finrank (ZMod 3) (LinearMap.ker (mainSLEMap R f_out)) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact Subspace.dual_finrank_eq

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, any vertex
set `S` of cardinality `n ≤ S.ncard` indexes linearly dependent variables in the main SLE. -/
theorem isMainSLEDependentVars_of_ncard_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite) {n : ℕ}
    (hV : Fintype.card V = 2 * n) {S : Set V} (hS : n ≤ S.ncard) :
    IsMainSLEDependentVars R f_out S := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype S := Fintype.ofFinite S
  have hn := two_le_half_card_of_twoConnected_cubic h2 hcub hV
  rw [isMainSLEDependentVars_def]; intro hli
  have hle := hli.fintype_card_le_finrank
  rw [finrank_dual_ker_mainSLEMap,
    finrank_ker_mainSLEMap_of_not_isBipartite h2 hcub hR f_out hnb hV,
    Set.fintypeCard_eq_ncard] at hle
  omega

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, any set of
`n` variables in the main SLE is linearly dependent. -/
theorem isMainSLEDependentVars_of_ncard_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite) {n : ℕ}
    (hV : Fintype.card V = 2 * n) {S : Set V} (hS : S.ncard = n) :
    IsMainSLEDependentVars R f_out S :=
  isMainSLEDependentVars_of_ncard_ge h2 hcub hR f_out hnb hV hS.ge

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, any vertex
set `S` with `n ≤ S.ncard` contains a zebra. -/
theorem exists_isZebra_subset_of_ncard_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite) {n : ℕ}
    (hV : Fintype.card V = 2 * n) {S : Set V} (hS : n ≤ S.ncard) :
    ∃ T : Set V, IsZebra R f_out T ∧ T ⊆ S :=
  exists_isZebra_subset_of_isMainSLEDependentVars h2 hcub hR
    (isMainSLEDependentVars_of_ncard_ge h2 hcub hR f_out hnb hV hS)

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, every
`n`-element set of vertices contains a zebra. -/
theorem exists_isZebra_subset_of_ncard_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite) {n : ℕ}
    (hV : Fintype.card V = 2 * n) {S : Set V} (hS : S.ncard = n) :
    ∃ T : Set V, IsZebra R f_out T ∧ T ⊆ S :=
  exists_isZebra_subset_of_ncard_ge h2 hcub hR f_out hnb hV hS.ge

private lemma span_coordProj_ker_eq_top [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme)
    (f_out : Face R) :
    Submodule.span (ZMod 3)
      (Set.range fun v : V ↦
        (LinearMap.proj v).comp (LinearMap.ker (mainSLEMap R f_out)).subtype) = ⊤ := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := LinearMap.ker (mainSLEMap R f_out)
  let fam : V → Module.Dual (ZMod 3) K := fun v ↦ (LinearMap.proj v).comp K.subtype
  rw [eq_top_iff]; intro φ _
  have hsurj : LinearMap.range K.subtype.dualMap = ⊤ := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.ker_subtype,
      Submodule.dualAnnihilator_bot]
  obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.mp (hsurj.symm ▸ Submodule.mem_top : φ ∈ _)
  have hdecomp : K.subtype.dualMap ψ = ∑ v : V, ψ (Pi.single v 1) • fam v := by
    ext ⟨σ, hσ⟩
    simp only [LinearMap.dualMap_apply, Submodule.coe_subtype, LinearMap.sum_apply,
      LinearMap.smul_apply, fam, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
    have hσ_eq : σ = ∑ v : V, σ v • Pi.single v (1 : ZMod 3) := by
      ext u; rw [Finset.sum_apply, Finset.sum_eq_single u
        (fun v _ hvu ↦ by simp [Pi.single_eq_of_ne (Ne.symm hvu)])
        (fun hu ↦ (hu (mem_univ u)).elim)]; simp
    conv_lhs => rw [hσ_eq]
    rw [map_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hdecomp]
  exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

private lemma isMainSLEFreeSet_iff_finrank_and_not_dep [Fintype V] {G : SimpleGraph V}
    (R : G.RotationScheme) (f_out : Face R) (S : Set V) :
    IsMainSLEFreeSet R f_out S ↔
      S.ncard = Module.finrank (ZMod 3) (LinearMap.ker (mainSLEMap R f_out)) ∧
        ¬ IsMainSLEDependentVars R f_out S := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fintype S := Fintype.ofFinite S
  let K := LinearMap.ker (mainSLEMap R f_out)
  let famS : S → Module.Dual (ZMod 3) K := fun v ↦ (LinearMap.proj v.1).comp K.subtype
  constructor
  · intro hfree
    have heqv := mainSLEFreeSetLinearEquiv hfree
    have hcard : S.ncard = Module.finrank (ZMod 3) K := by
      rw [← Set.fintypeCard_eq_ncard, ← Module.finrank_pi (R := ZMod 3), heqv.finrank_eq]
    refine ⟨hcard, ?_⟩
    rw [isMainSLEDependentVars_def, not_not, Fintype.linearIndependent_iff]
    intro α hα v
    obtain ⟨σ, hσ⟩ := hfree.2 (Pi.single v 1)
    have heval := congrArg (fun L : Module.Dual (ZMod 3) K ↦ L σ) hα
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.coe_subtype, smul_eq_mul, LinearMap.zero_apply] at heval
    have hσv : ∀ u : S, σ.1 u.1 = (Pi.single v (1 : ZMod 3) : S → ZMod 3) u := congrFun hσ
    simp_rw [hσv] at heval
    rw [Finset.sum_eq_single v (fun u _ huv ↦ by simp [Pi.single_eq_of_ne huv])
      (fun hv ↦ (hv (mem_univ v)).elim)] at heval
    simpa using heval
  · rintro ⟨hcard, hnot_dep⟩
    rw [isMainSLEDependentVars_def, not_not] at hnot_dep
    have hcard_dual : Fintype.card S = Module.finrank (ZMod 3) (Module.Dual (ZMod 3) K) := by
      rw [Set.fintypeCard_eq_ncard, hcard, finrank_dual_ker_mainSLEMap]
    have hspan_top : Submodule.span (ZMod 3) (Set.range famS) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hnot_dep, hcard_dual]
    have hinj : Function.Injective (mainSLERestrictLinearMap R f_out S) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro σ hσ
      apply Subtype.ext; funext u
      have hmem : (LinearMap.proj u).comp K.subtype ∈
          Submodule.span (ZMod 3) (Set.range famS) := by rw [hspan_top]; trivial
      have hvan : ∀ φ ∈ Submodule.span (ZMod 3) (Set.range famS), φ σ = 0 := fun φ hφ ↦
        Submodule.span_induction
          (by rintro _ ⟨v, rfl⟩; exact congrFun (LinearMap.mem_ker.mp hσ) v)
          (LinearMap.zero_apply σ)
          (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
          (fun a _ _ hx ↦ by simp [hx]) hφ
      exact hvan _ hmem
    have hdim_eq : Module.finrank (ZMod 3) K = Module.finrank (ZMod 3) (S → ZMod 3) := by
      rw [Module.finrank_pi (R := ZMod 3), Set.fintypeCard_eq_ncard, hcard]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

/-- Every finite graph with rotation scheme `R` and chosen face `f_out` admits a set of free
variables `IsMainSLEFreeSet R f_out S` for the main SLE. -/
theorem exists_isMainSLEFreeSet [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme)
    (f_out : Face R) : ∃ S : Set V, IsMainSLEFreeSet R f_out S := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := LinearMap.ker (mainSLEMap R f_out)
  let fam : V → Module.Dual (ZMod 3) K := fun v ↦ (LinearMap.proj v).comp K.subtype
  obtain ⟨κ, a, ha_inj, hspan_eq, hli⟩ := exists_linearIndependent' (ZMod 3) fam
  let S : Set V := Set.range a
  let _ : Fintype S := Fintype.ofFinite S
  let e : κ ≃ S := Equiv.ofInjective a ha_inj
  let _ : Fintype κ := Fintype.ofEquiv S e.symm
  have hspan_top : Submodule.span (ZMod 3) (Set.range (fam ∘ a)) = ⊤ :=
    hspan_eq.trans (span_coordProj_ker_eq_top R f_out)
  let b : Module.Basis κ (ZMod 3) (Module.Dual (ZMod 3) K) :=
    Module.Basis.mk hli (by rw [hspan_top])
  have hcard_κ : Fintype.card κ = Module.finrank (ZMod 3) K := by
    rw [← finrank_dual_ker_mainSLEMap R f_out, Module.finrank_eq_card_basis b]
  have hcard_S : S.ncard = Module.finrank (ZMod 3) K := by
    rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr e, hcard_κ]
  have hli_S : LinearIndependent (ZMod 3) (fun v : S ↦ fam v.1) := by
    have hcomp : (fun k : κ ↦ (fun v : S ↦ fam v.1) (e k)) = fam ∘ a := rfl
    exact (linearIndependent_equiv e).mp (hcomp ▸ hli)
  exact ⟨S, (isMainSLEFreeSet_iff_finrank_and_not_dep R f_out S).mpr
    ⟨hcard_S, fun hdep ↦ hdep hli_S⟩⟩

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, every free
variable set of the main SLE has cardinality `n - 1`. -/
theorem ncard_eq_of_isMainSLEFreeSet_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R} (hnb : ¬ G.IsBipartite)
    {n : ℕ} (hV : Fintype.card V = 2 * n) {S : Set V} (hS : IsMainSLEFreeSet R f_out S) :
    S.ncard = n - 1 := by
  rw [((isMainSLEFreeSet_iff_finrank_and_not_dep R f_out S).mp hS).1,
    finrank_ker_mainSLEMap_of_not_isBipartite h2 hcub hR f_out hnb hV]

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, there
exists a free variable set `S` of the main SLE, which is a defining set of cardinality `n - 1`. -/
theorem exists_isMainSLEFreeSet_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite)
    {n : ℕ} (hV : Fintype.card V = 2 * n) :
    ∃ S : Set V, IsMainSLEFreeSet R f_out S ∧ IsDefiningSet R S ∧ S.ncard = n - 1 := by
  obtain ⟨S, hS⟩ := exists_isMainSLEFreeSet R f_out
  exact ⟨S, hS, hS.isDefiningSet,
    ncard_eq_of_isMainSLEFreeSet_of_not_isBipartite h2 hcub hR hnb hV hS⟩

/-- Characterization of free variable sets of the main SLE on a non-bipartite finite
`2`-vertex-connected cubic planar map with `2n` vertices: `S` is a free variable set if and only if
`S.ncard = n - 1` and `S` contains no zebra. -/
theorem isMainSLEFreeSet_iff_ncard_and_no_zebra [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (f_out : Face R) (hnb : ¬ G.IsBipartite)
    {n : ℕ} (hV : Fintype.card V = 2 * n) (S : Set V) :
    IsMainSLEFreeSet R f_out S ↔
      S.ncard = n - 1 ∧ ¬ ∃ T : Set V, IsZebra R f_out T ∧ T ⊆ S := by
  rw [isMainSLEFreeSet_iff_finrank_and_not_dep,
    finrank_ker_mainSLEMap_of_not_isBipartite h2 hcub hR f_out hnb hV,
    isMainSLEDependentVars_iff_exists_isZebra_subset h2 hcub hR hnb S]

/-- Unique solution `σ : V → ZMod 3` of the main SLE extending a prescribed assignment
`τ : S → ZMod 3` on a free variable set `S`. -/
noncomputable def mainSLEExtend {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {f_out : Face R} {S : Set V} (hS : IsMainSLEFreeSet R f_out S) (τ : S → ZMod 3) :
    V → ZMod 3 :=
  ((mainSLEFreeSetLinearEquiv hS).symm τ).val

/-- `mainSLEExtend hS τ` solves the main SLE (`ker (mainSLEMap R f_out)`). -/
theorem mainSLEExtend_mem_ker {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {f_out : Face R} {S : Set V} (hS : IsMainSLEFreeSet R f_out S) (τ : S → ZMod 3) :
    mainSLEExtend hS τ ∈ LinearMap.ker (mainSLEMap R f_out) :=
  ((mainSLEFreeSetLinearEquiv hS).symm τ).prop

/-- Applying `mainSLEMap R f_out` to `mainSLEExtend hS τ` yields `0`. -/
@[simp] theorem mainSLEMap_mainSLEExtend {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {f_out : Face R} {S : Set V} (hS : IsMainSLEFreeSet R f_out S) (τ : S → ZMod 3) :
    mainSLEMap R f_out (mainSLEExtend hS τ) = 0 :=
  LinearMap.mem_ker.mp (mainSLEExtend_mem_ker hS τ)

/-- `mainSLEExtend hS τ` agrees with `τ` on every free variable `v : S`. -/
@[simp] theorem mainSLEExtend_apply_mem {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {f_out : Face R} {S : Set V} (hS : IsMainSLEFreeSet R f_out S) (τ : S → ZMod 3) (v : S) :
    mainSLEExtend hS τ v.1 = τ v := by
  change mainSLEFreeSetLinearEquiv hS ((mainSLEFreeSetLinearEquiv hS).symm τ) v = τ v
  rw [LinearEquiv.apply_symm_apply]

/-- Uniqueness of the solution to the main SLE with prescribed values `τ` on a free set `S`. -/
theorem existsUnique_ker_mainSLEMap_eq_on {G : SimpleGraph V} [Fintype V] {R : G.RotationScheme}
    {f_out : Face R} {S : Set V} (hS : IsMainSLEFreeSet R f_out S) (τ : S → ZMod 3) :
    ∃! σ : V → ZMod 3, σ ∈ LinearMap.ker (mainSLEMap R f_out) ∧ ∀ v : S, σ v.1 = τ v := by
  refine ⟨mainSLEExtend hS τ, ⟨mainSLEExtend_mem_ker hS τ, mainSLEExtend_apply_mem hS τ⟩, ?_⟩
  rintro σ ⟨hker, heq⟩
  have h1 : (⟨σ, hker⟩ : LinearMap.ker (mainSLEMap R f_out)) =
      (mainSLEFreeSetLinearEquiv hS).symm τ :=
    (mainSLEFreeSetLinearEquiv hS).injective
      (by rw [LinearEquiv.apply_symm_apply]; exact funext heq)
  exact congrArg Subtype.val h1

/-- On a finite `2`-vertex-connected cubic planar map, the unique main-SLE extension
`mainSLEExtend hS τ` of values on a free set `S` is a Heawood vector if and only if all of its
calculated spin values are nonzero (`IsSpinVector`). -/
theorem isHeawoodVector_mainSLEExtend_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) {f_out : Face R} {S : Set V} (hS : IsMainSLEFreeSet R f_out S)
    (τ : S → ZMod 3) :
    IsHeawoodVector R (mainSLEExtend hS τ) ↔ IsSpinVector (mainSLEExtend hS τ) :=
  ⟨fun h ↦ h.1, fun hspin ↦ ⟨hspin,
    (mem_ker_mainSLEMap_iff_forall_isProperForFace h2 hcub hR f_out _).mp
      (mainSLEExtend_mem_ker hS τ)⟩⟩

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map, no vertex set `S` containing a
zebra is a minimal defining set. -/
theorem not_isMinimalDefiningSet_of_isZebra_subset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {f_out : Face R} (hnb : ¬ G.IsBipartite)
    {S T : Set V} (hZ : IsZebra R f_out T) (hTS : T ⊆ S) :
    ¬ IsMinimalDefiningSet R S := by
  obtain ⟨c, rfl⟩ := isMainSLESupport_of_isZebra h2 hcub hR hZ
  have hne : (mainSLECombSupport R f_out c).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnb (isBipartite_of_isZebra_empty h2 hcub hR (hemp ▸ hZ))
  exact not_isMinimalDefiningSet_of_combSupport_subset hne hTS

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, no vertex
set `S` with `n ≤ S.ncard` is a minimal defining set. -/
theorem not_isMinimalDefiningSet_of_ncard_ge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (hnb : ¬ G.IsBipartite) {n : ℕ} (hV : Fintype.card V = 2 * n)
    {S : Set V} (hS : n ≤ S.ncard) :
    ¬ IsMinimalDefiningSet R S := by
  obtain ⟨e₀, he₀⟩ := edgeSet_nonempty_of_twoConnected h2
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    let f_out : Face R := faceOf R ⟨(u₀, v₀), he₀⟩
    obtain ⟨T, hZ, hTS⟩ := exists_isZebra_subset_of_ncard_ge h2 hcub hR f_out hnb hV hS
    exact not_isMinimalDefiningSet_of_isZebra_subset h2 hcub hR hnb hZ hTS

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, no set
consisting of `n` vertices is a minimal defining set. -/
theorem not_isMinimalDefiningSet_of_ncard_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (hnb : ¬ G.IsBipartite) {n : ℕ} (hV : Fintype.card V = 2 * n)
    {S : Set V} (hS : S.ncard = n) :
    ¬ IsMinimalDefiningSet R S :=
  not_isMinimalDefiningSet_of_ncard_ge h2 hcub hR hnb hV hS.ge

/-- Every minimal defining set on a non-bipartite finite `2`-vertex-connected cubic planar map with
`2n` vertices has cardinality at most `n - 1`. -/
theorem ncard_le_of_isMinimalDefiningSet [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3) {R : G.RotationScheme}
    (hR : G.IsPlanarMap R) (hnb : ¬ G.IsBipartite) {n : ℕ} (hV : Fintype.card V = 2 * n)
    {S : Set V} (hmin : IsMinimalDefiningSet R S) :
    S.ncard ≤ n - 1 := by
  have hn := two_le_half_card_of_twoConnected_cubic h2 hcub hV
  by_contra hgt
  exact not_isMinimalDefiningSet_of_ncard_ge h2 hcub hR hnb hV (by omega) hmin

end DependentAndFreeSets

/-! ### 3. Upper Bounds on Tait Colorings, Minimal Defining Cardinality, and Sharpness -/

section TaitColoringBounds
variable {V : Type*}

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices, the number
of Heawood vectors is at most `2 ^ (n - 1)`. -/
theorem card_heawoodVector_le_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (hnb : ¬ G.IsBipartite) {n : ℕ}
    (hV : Fintype.card V = 2 * n) :
    Nat.card (HeawoodVector R) ≤ 2 ^ (n - 1) := by
  obtain ⟨e₀, he₀⟩ := edgeSet_nonempty_of_twoConnected h2
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
    let f_out : Face R := faceOf R ⟨(u₀, v₀), he₀⟩
    obtain ⟨S, _, hdef, hcard⟩ :=
      exists_isMainSLEFreeSet_of_not_isBipartite h2 hcub hR f_out hnb hV
    simpa [hcard] using card_heawoodVector_le_two_pow_of_isDefiningSet hdef

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map `(G, R)` with `2n` vertices,
`χ'_3(G) ≤ 3 · 2 ^ (n - 1)`. -/
theorem taitColoringCount_le_of_isPlanarMap_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (hnb : ¬ G.IsBipartite) {n : ℕ}
    (hV : Fintype.card V = 2 * n) :
    taitColoringCount G ≤ 3 * 2 ^ (n - 1) := by
  rw [taitColoringCount_eq_three_mul_card_heawood h2 hcub hR]
  exact Nat.mul_le_mul_left 3 (card_heawoodVector_le_of_not_isBipartite h2 hcub hR hnb hV)

/-- Any finite `2`-vertex-connected non-bipartite planar cubic simple graph `G` with `2n` vertices
satisfies `χ'_3(G) ≤ 3 · 2 ^ (n - 1)`. -/
theorem taitColoringCount_le_three_mul_two_pow [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hnb : ¬ G.IsBipartite)
    (hplan : G.IsTopologicallyPlanar) (hcub : G.IsRegularOfDegree 3) {n : ℕ}
    (hV : Fintype.card V = 2 * n) :
    taitColoringCount G ≤ 3 * 2 ^ (n - 1) := by
  obtain ⟨R, hR⟩ := exists_isPlanarMap_of_isTopologicallyPlanar hplan
  exact taitColoringCount_le_of_isPlanarMap_of_not_isBipartite h2 hcub hR hnb hV

/-- Every defining vertex set on a finite graph contains a minimal defining vertex set. -/
theorem exists_isMinimalDefiningSet_subset [Fintype V] {G : SimpleGraph V}
    {R : G.RotationScheme} {S : Set V} (hdef : IsDefiningSet R S) :
    ∃ M : Set V, M ⊆ S ∧ IsMinimalDefiningSet R M := by
  suffices ∀ (k : ℕ) (T : Set V), T.ncard = k → IsDefiningSet R T →
      ∃ M : Set V, M ⊆ T ∧ IsMinimalDefiningSet R M from this S.ncard S rfl hdef
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hcard hT
    by_cases hmin : ∀ v ∈ T, ¬ IsDefiningSet R (T \ {v})
    · exact ⟨T, Set.Subset.refl T, hT, hmin⟩
    · push Not at hmin; obtain ⟨v, hvT, hT_sub⟩ := hmin
      have hlt : (T \ {v}).ncard < k := by
        rw [← hcard]
        exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hall ↦ (hall hvT).2 rfl⟩ (Set.toFinite T)
      obtain ⟨M, hM_sub, hM_min⟩ := ih _ hlt (T \ {v}) rfl hT_sub
      exact ⟨M, hM_sub.trans Set.sdiff_subset, hM_min⟩

/-- Every finite graph with rotation scheme `R` admits at least one minimal defining vertex set. -/
theorem exists_isMinimalDefiningSet [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme) :
    ∃ M : Set V, IsMinimalDefiningSet R M := by
  have huniv : IsDefiningSet R Set.univ :=
    fun _ _ _ _ heq ↦ funext fun v ↦ heq (Set.mem_univ v)
  obtain ⟨M, _, hM⟩ := exists_isMinimalDefiningSet_subset huniv
  exact ⟨M, hM⟩

/-- The minimum cardinality `m(G)` of a minimal defining vertex set on `(G, R)`. -/
noncomputable def minDefiningSetCard [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme) : ℕ :=
  sInf {k : ℕ | ∃ M : Set V, IsMinimalDefiningSet R M ∧ M.ncard = k}

/-- Definitional unfolding of `minDefiningSetCard`. -/
lemma minDefiningSetCard_def [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme) :
    minDefiningSetCard R = sInf {k : ℕ | ∃ M : Set V, IsMinimalDefiningSet R M ∧ M.ncard = k} := by
  unfold minDefiningSetCard; rfl

/-- There exists a minimal defining vertex set on `(G, R)` attaining `minDefiningSetCard R`. -/
theorem exists_isMinimalDefiningSet_ncard_eq [Fintype V] {G : SimpleGraph V}
    (R : G.RotationScheme) :
    ∃ M : Set V, IsMinimalDefiningSet R M ∧ M.ncard = minDefiningSetCard R := by
  obtain ⟨M₀, hM₀⟩ := exists_isMinimalDefiningSet R
  exact Nat.sInf_mem (s := {k : ℕ | ∃ M : Set V, IsMinimalDefiningSet R M ∧ M.ncard = k})
    ⟨M₀.ncard, M₀, hM₀, rfl⟩

/-- `minDefiningSetCard R` bounds the cardinality of every defining vertex set from below. -/
theorem minDefiningSetCard_le_of_isDefiningSet [Fintype V] {G : SimpleGraph V}
    {R : G.RotationScheme} {S : Set V} (hdef : IsDefiningSet R S) :
    minDefiningSetCard R ≤ S.ncard := by
  obtain ⟨M, hMS, hmin⟩ := exists_isMinimalDefiningSet_subset hdef
  exact le_trans (Nat.sInf_le ⟨M, hmin, rfl⟩) (Set.ncard_le_ncard hMS (Set.toFinite S))

/-- On a non-bipartite finite `2`-vertex-connected cubic planar map with `2n` vertices,
`minDefiningSetCard R ≤ n - 1`. -/
theorem minDefiningSetCard_le_of_not_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (hnb : ¬ G.IsBipartite) {n : ℕ}
    (hV : Fintype.card V = 2 * n) :
    minDefiningSetCard R ≤ n - 1 := by
  obtain ⟨M, hM_min, hM_card⟩ := exists_isMinimalDefiningSet_ncard_eq R
  rw [← hM_card]
  exact ncard_le_of_isMinimalDefiningSet h2 hcub hR hnb hV hM_min

/-- Strengthened Tait coloring upper bound in terms of `minDefiningSetCard R` (`m(G)`):
`χ'_3(G) ≤ 3 · 2 ^ minDefiningSetCard R`. -/
theorem taitColoringCount_le_three_mul_two_pow_minDefiningSetCard [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) :
    taitColoringCount G ≤ 3 * 2 ^ minDefiningSetCard R := by
  obtain ⟨M, hM_min, hM_card⟩ := exists_isMinimalDefiningSet_ncard_eq R
  rw [taitColoringCount_eq_three_mul_card_heawood h2 hcub hR, ← hM_card]
  exact Nat.mul_le_mul_left 3 (card_heawoodVector_le_two_pow_of_isDefiningSet hM_min.1)

/-- On the triangular prism `(circularLadder 3, cl3Rot)`, the minimum cardinality of a minimal
defining vertex set equals `1`. -/
theorem minDefiningSetCard_cl3Rot : minDefiningSetCard cl3Rot = 1 := by
  apply le_antisymm
  · have h1 := isMinimalDefiningSet_cl3_singleton ((0 : Fin 3), (0 : Fin 2))
    have hle := minDefiningSetCard_le_of_isDefiningSet h1.1
    simpa using hle
  · obtain ⟨M, hM_min, hM_card⟩ := exists_isMinimalDefiningSet_ncard_eq cl3Rot
    have hne : M.Nonempty := (isDefiningSet_cl3_iff_nonempty M).mp hM_min.1
    have hpos : 0 < M.ncard := Set.ncard_pos (Set.toFinite M) |>.mpr hne
    omega

/-- The triangular prism `circularLadder 3` (`n = 3`) satisfies all hypotheses of
`taitColoringCount_le_three_mul_two_pow` and attains the upper bound `6 ≤ 3 · 2 ^ (3 - 1)` with
equality (`3 · 2 ^ 1 = 6` via `m(CL_3) = 1`, whereas `3 · 2 ^ (3 - 1) = 12`). -/
theorem taitColoringCount_circularLadder_three_eq_three_mul_two_pow_minDefining :
    ¬ (circularLadder 3).IsBipartite ∧
      taitColoringCount (circularLadder 3) = 3 * 2 ^ minDefiningSetCard cl3Rot ∧
      taitColoringCount (circularLadder 3) < 3 * 2 ^ (3 - 1) := by
  refine ⟨(not_isBipartite_circularLadder_iff_odd (by decide : 2 < 3)).mpr (by decide), ?_, ?_⟩
  · rw [taitColoringCount_circularLadder_three, minDefiningSetCard_cl3Rot]; decide
  · rw [taitColoringCount_circularLadder_three]; decide

/-- Any spin vector proper for a triangular (`3`-vertex) face assigns equal spins to all three
vertices of that face. -/
theorem eq_of_isProperForFace_card_three [Fintype V] {G : SimpleGraph V} {R : G.RotationScheme}
    {σ : V → ZMod 3} (hspin : IsSpinVector σ) {f : Face R} (hprop : IsProperForFace R σ f)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hf : faceVertSet R f = ({u, v, w} : Set V)) :
    σ u = σ v ∧ σ v = σ w := by
  classical
  have hset : faceVertSet R f = (({u, v, w} : Finset V) : Set V) := by simpa using hf
  have hsum : σ u + (σ v + σ w) = 0 := by
    have hs := (faceSpinSum_eq_sum_of_faceVertSet_eq R σ f {u, v, w} hset).symm.trans hprop
    rwa [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
      Finset.sum_singleton] at hs
  have htri : ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + (b + c) = 0 → a = b ∧ b = c :=
    by decide
  exact htri (σ u) (σ v) (σ w) (hspin u) (hspin v) (hspin w) hsum

end TaitColoringBounds

end Papers.arxiv_2411_15992
