module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2410_11957.Defs
public import Papers.arxiv_2410_11957.QuadPhase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical `n`-Qubit Stabilizer States, Grassmannian Counting, and Sixth-Moment Overlap

This module formalizes:
1. The binary Grassmannian recurrence `G(n+1, k) = 2^k G(n, k) + G(n, k-1)` and the `q`-binomial
   identity `∑_k G(n, k) 2^{k(k-1)/2} x^k = ∏_{j < n} (1 + 2^j x)`.
2. Canonical `n`-qubit stabilizer states `StabState n` parametrized by `(W, coset, phase)`, with
   normalized state vectors `StabState.vec`, projectors `StabState.proj`, basepoint-independent
   constructor `StabState.mkFromRep`, and projector injectivity `StabState.proj_injective`.
3. Exact cardinality `|StabState n| = 2^n ∏_{j < n} (1 + 2^{j+1})` (`StabState.card_stabState`)
   and the exact sixth-moment overlap identity (`StabState.overlap_six_mul_symDim_eq`)
   `(∑_s |⟨0^n | s⟩|⁶) · 2^n (2^n + 1)(2^n + 2) = 6 |StabState n|`.

## Main definitions

* `grassmannCard`: count of `k`-dimensional subspaces of `Fin n → ZMod 2`.
* `StabState`, `StabState.mkFromRep`, `StabState.vec`, `StabState.proj`, `StabState.basisStab`.

## Main results

* `grassmannCard_succ`, `qBinomial_sum`: Grassmannian recurrence and `q`-binomial identity.
* `StabState.proj_injective`: injectivity of canonical stabilizer projectors.
* `StabState.card_stabState`, `StabState.overlap_six_mul_symDim_eq`: cardinality and 6th moment.
-/

public section

namespace Papers.arxiv_2410_11957

open Matrix Finset Cslib.Quantum
open scoped BigOperators

/-! ### Binary Grassmannian counting and the `q`-binomial identity -/

/-- Number of `k`-dimensional subspaces of `Fin n → ZMod 2`. -/
noncomputable def grassmannCard (n k : ℕ) : ℕ :=
  Nat.card {W : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W = k}

/-- Projection `Fin (n + 1) → ZMod 2` onto the last `n` coordinates. -/
private def tailLin (n : ℕ) : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem tailLin_apply (n : ℕ) (x : Fin (n + 1) → ZMod 2) :
    tailLin n x = Fin.tail x := rfl

/-- Graph embedding `W' → (Fin (n + 1) → ZMod 2)` associated to `g : W' →ₗ[ZMod 2] ZMod 2`. -/
private def graphMap {n : ℕ} (W' : Submodule (ZMod 2) (Fin n → ZMod 2))
    (g : W' →ₗ[ZMod 2] ZMod 2) : W' →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) where
  toFun y := Fin.cons (g y) y.1
  map_add' y₁ y₂ := funext fun i => Fin.cases (by simp [map_add]) (fun _ => rfl) i
  map_smul' c y := funext fun i => Fin.cases (by simp [map_smul]) (fun _ => rfl) i

private theorem grassmannCard_zero_zero : grassmannCard 0 0 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Unique {W : Submodule (ZMod 2) (Fin 0 → ZMod 2) // Module.finrank (ZMod 2) W = 0} :=
    { default := ⟨⊥, by simp⟩
      uniq := fun ⟨W, _⟩ => by
        ext x
        have hx : x = 0 := funext fun i => Fin.elim0 i
        rw [hx]
        exact ⟨fun _ => Submodule.zero_mem _, fun _ => W.zero_mem⟩ }
  exact Nat.card_unique

private theorem grassmannCard_gt {n k : ℕ} (hk : n < k) : grassmannCard n k = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsEmpty {W : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W = k} :=
    ⟨fun ⟨W, hW⟩ => by
      have hle : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
        Submodule.finrank_le W
      rw [Module.finrank_pi, Fintype.card_fin] at hle
      omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty _›)

/-- The binary Grassmannian recurrence:
`G(n + 1, k) = 2^k · G(n, k) + G(n, k - 1)` (with `G(n, -1) = 0`). -/
theorem grassmannCard_succ (n k : ℕ) :
    grassmannCard (n + 1) k =
      2 ^ k * grassmannCard n k + if k = 0 then 0 else grassmannCard n (k - 1) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)) :=
    Finite.of_injective (fun W => (W : Set (Fin (n + 1) → ZMod 2))) SetLike.coe_injective
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective (fun W => (W : Set (Fin n → ZMod 2))) SetLike.coe_injective
  let : Fintype (Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)) := Fintype.ofFinite _
  let : Fintype (Submodule (ZMod 2) (Fin n → ZMod 2)) := Fintype.ofFinite _
  let e0 : Fin (n + 1) → ZMod 2 := Pi.single 0 1
  have hker_tail : LinearMap.ker (tailLin n) = Submodule.span (ZMod 2) {e0} := by
    ext x
    simp only [LinearMap.mem_ker, tailLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x 0, funext fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · simp [e0]
      · intro j
        have hj : x j.succ = 0 := congrFun hx j
        simp [e0, hj]
    · rintro ⟨c, rfl⟩
      funext j
      change c * e0 j.succ = 0
      simp [e0]
  have hsurj_tail : Function.Surjective (tailLin n) := fun y =>
    ⟨Fin.cons 0 y, funext fun _ => rfl⟩
  let S := {W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2) // Module.finrank (ZMod 2) W = k}
  let S_no := {W : S // e0 ∉ W.1}
  let S_yes := {W : S // e0 ∈ W.1}
  have hpart : Fintype.card S = Fintype.card S_no + Fintype.card S_yes := by
    let e : S ≃ S_no ⊕ S_yes :=
      { toFun := fun W => if h : e0 ∈ W.1 then Sum.inr ⟨W, h⟩ else Sum.inl ⟨W, h⟩
        invFun := fun s => match s with | Sum.inl W => W.1 | Sum.inr W => W.1
        left_inv := fun W => by by_cases h : e0 ∈ W.1 <;> simp [h]
        right_inv := fun s => by
          cases s with
          | inl W => simp [W.2]
          | inr W => simp [W.2] }
    rw [Fintype.card_congr e, Fintype.card_sum]
  have hno_card : Fintype.card S_no = 2 ^ k * grassmannCard n k := by
    let T := {W' : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W' = k}
    have hker_bot : ∀ (W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)), e0 ∉ W →
        LinearMap.ker ((tailLin n).domRestrict W) = ⊥ := by
      intro W he0
      rw [Submodule.eq_bot_iff]
      intro ⟨x, hxW⟩ hxker
      have hxk : x ∈ LinearMap.ker (tailLin n) := hxker
      rw [hker_tail, Submodule.mem_span_singleton] at hxk
      obtain ⟨c, rfl⟩ := hxk
      rcases zmod2_cases c with rfl | rfl
      · ext i; simp
      · exfalso; exact he0 (by simpa only [one_smul] using hxW)
    let toEquiv : ∀ (W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)), e0 ∉ W →
        W ≃ₗ[ZMod 2] W.map (tailLin n) := fun W he0 =>
      LinearEquiv.ofBijective
        (((tailLin n).domRestrict W).codRestrict (W.map (tailLin n))
          fun x => Submodule.mem_map_of_mem x.2)
        ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => by
          have hdiff : (⟨x, hx⟩ : W) - ⟨y, hy⟩ ∈ LinearMap.ker ((tailLin n).domRestrict W) := by
            simp only [LinearMap.mem_ker, map_sub, LinearMap.domRestrict_apply, sub_eq_zero]
            exact congrArg Subtype.val hxy
          rw [hker_bot W he0, Submodule.mem_bot, sub_eq_zero] at hdiff
          exact hdiff,
        fun ⟨y, hy⟩ => by
          obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp hy
          exact ⟨⟨x, hxW⟩, rfl⟩⟩
    let coord0 : ∀ W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2), W →ₗ[ZMod 2] ZMod 2 := fun W =>
      { toFun := fun x => x.1 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have htoEquiv_symm : ∀ (W : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)) (he0 : e0 ∉ W)
        (z : W), (toEquiv W he0).symm ⟨tailLin n z.1, Submodule.mem_map_of_mem z.2⟩ = z := by
      intro W he0 z
      exact (toEquiv W he0).symm_apply_apply z
    let eNo : S_no ≃ Σ W' : T, (W'.1 →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun ⟨⟨W, hW⟩, he0⟩ =>
          have hrank : Module.finrank (ZMod 2) (W.map (tailLin n)) = k := by
            have h1 := LinearMap.finrank_range_add_finrank_ker ((tailLin n).domRestrict W)
            rw [hker_bot W he0, finrank_bot, add_zero] at h1
            have hrange : LinearMap.range ((tailLin n).domRestrict W) = W.map (tailLin n) := by
              ext y; simp [Submodule.mem_map]
            rw [hrange] at h1
            omega
          ⟨⟨W.map (tailLin n), hrank⟩, (coord0 W).comp (toEquiv W he0).symm.toLinearMap⟩
        invFun := fun ⟨⟨W', hW'⟩, g⟩ =>
          have hinj : Function.Injective (graphMap W' g) := fun y₁ y₂ h =>
            Subtype.ext (funext fun j => congrFun h j.succ)
          have hrank : Module.finrank (ZMod 2) (LinearMap.range (graphMap W' g)) = k := by
            rw [LinearMap.finrank_range_of_inj hinj, hW']
          have hne0 : e0 ∉ LinearMap.range (graphMap W' g) := by
            rintro ⟨y, hy⟩
            have hy0 : y.1 = 0 := funext fun j => by
              have h := congrFun hy j.succ
              simpa [graphMap, e0] using h
            have hyzero : y = 0 := Subtype.ext hy0
            subst hyzero
            have h0 := congrFun hy 0
            simp [graphMap, e0] at h0
          ⟨⟨LinearMap.range (graphMap W' g), hrank⟩, hne0⟩
        left_inv := fun ⟨⟨W, hW⟩, he0⟩ => by
          ext x
          simp only [LinearMap.mem_range, graphMap, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · rintro ⟨⟨y, hy⟩, rfl⟩
            obtain ⟨z, hzW, hzy⟩ := Submodule.mem_map.mp hy
            have heq : Fin.cons (z 0) (tailLin n z) = z :=
              funext fun i => Fin.cases rfl (fun _ => rfl) i
            have hinv : (toEquiv W he0).symm ⟨y, hy⟩ = ⟨z, hzW⟩ := by
              have h := htoEquiv_symm W he0 ⟨z, hzW⟩
              simpa only [hzy] using h
            have hval : ((coord0 W).comp (toEquiv W he0).symm.toLinearMap) ⟨y, hy⟩ = z 0 := by
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hinv, coord0,
                LinearMap.coe_mk, AddHom.coe_mk]
            rw [hval]
            change Fin.cons (z 0) y ∈ W
            rw [← hzy, heq]
            exact hzW
          · intro hxW
            refine ⟨⟨tailLin n x, Submodule.mem_map_of_mem hxW⟩, ?_⟩
            have hinv := htoEquiv_symm W he0 ⟨x, hxW⟩
            funext i
            refine Fin.cases ?_ (fun _ => rfl) i
            simp only [Fin.cons_zero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hinv,
              coord0, LinearMap.coe_mk, AddHom.coe_mk]
        right_inv := fun ⟨⟨W', hW'⟩, g⟩ => by
          have hmap : (LinearMap.range (graphMap W' g)).map (tailLin n) = W' := by
            ext y
            simp only [Submodule.mem_map, LinearMap.mem_range, graphMap, tailLin_apply,
              LinearMap.coe_mk, AddHom.coe_mk]
            constructor
            · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
              exact hu
            · intro hy
              exact ⟨Fin.cons (g ⟨y, hy⟩) y, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
          have hfst : (⟨(LinearMap.range (graphMap W' g)).map (tailLin n), by
              rw [hmap]; exact hW'⟩ : T) = ⟨W', hW'⟩ := Subtype.ext hmap
          have hheq : ∀ {A B : T} (hAB : A = B) (hW_eq : A.1 = B.1)
              (f : A.1 →ₗ[ZMod 2] ZMod 2) (g0 : B.1 →ₗ[ZMod 2] ZMod 2),
              (∀ u : B.1, f ⟨u.1, hW_eq.symm ▸ u.2⟩ = g0 u) → HEq f g0 := by
            rintro A _ rfl _ f g0 h
            exact heq_of_eq (LinearMap.ext fun u => h u)
          refine Sigma.ext hfst (hheq hfst hmap _ _ fun ⟨y, hy⟩ => ?_)
          have hne0 : e0 ∉ LinearMap.range (graphMap W' g) := by
            rintro ⟨u, hu⟩
            have hu0 : u.1 = 0 := funext fun j => by
              have h := congrFun hu j.succ
              simpa [graphMap, e0] using h
            have huzero : u = 0 := Subtype.ext hu0
            subst huzero
            have h0 := congrFun hu 0
            simp [graphMap, e0] at h0
          have hmem : Fin.cons (g ⟨y, hy⟩) y ∈ LinearMap.range (graphMap W' g) := ⟨⟨y, hy⟩, rfl⟩
          have hinv := htoEquiv_symm (LinearMap.range (graphMap W' g)) hne0
            ⟨Fin.cons (g ⟨y, hy⟩) y, hmem⟩
          change ((coord0 (LinearMap.range (graphMap W' g))).comp
            (toEquiv (LinearMap.range (graphMap W' g)) hne0).symm.toLinearMap)
            ⟨y, hmap.symm ▸ hy⟩ = g ⟨y, hy⟩
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          have hsub :
              (⟨y, hmap.symm ▸ hy⟩ :
                (LinearMap.range (graphMap W' g)).map (tailLin n)) =
              ⟨tailLin n (Fin.cons (g ⟨y, hy⟩) y), Submodule.mem_map_of_mem hmem⟩ := rfl
          rw [hsub, hinv]
          rfl }
    have : ∀ W' : Submodule (ZMod 2) (Fin n → ZMod 2), Finite (W' →ₗ[ZMod 2] ZMod 2) := fun _ =>
      Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
    let : ∀ W' : Submodule (ZMod 2) (Fin n → ZMod 2), Fintype (W' →ₗ[ZMod 2] ZMod 2) :=
      fun _ => Fintype.ofFinite _
    rw [Fintype.card_congr eNo, Fintype.card_sigma]
    have hlin_card : ∀ W' : T, Fintype.card (W'.1 →ₗ[ZMod 2] ZMod 2) = 2 ^ k := by
      intro ⟨W', hW'⟩
      let bW' := Module.finBasisOfFinrankEq (ZMod 2) W' hW'
      let eLin : (W' →ₗ[ZMod 2] ZMod 2) ≃ (Fin k → ZMod 2) := bW'.constr (ZMod 2) |>.symm.toEquiv
      rw [Fintype.card_congr eLin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp_rw [hlin_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    congr 1
    rw [grassmannCard, Nat.card_eq_fintype_card]
  have hyes_card : Fintype.card S_yes = if k = 0 then 0 else grassmannCard n (k - 1) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      have : IsEmpty S_yes := ⟨fun ⟨⟨W, hW⟩, he0⟩ => by
        have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
        have he0' : e0 ∈ W := he0
        rw [hbot, Submodule.mem_bot] at he0'
        have h0 := congrFun he0' 0
        simp [e0] at h0⟩
      exact Fintype.card_eq_zero
    · rw [ite_eq_right_iff.mpr (fun h => (hk0 h).elim)]
      let T' := {W' : Submodule (ZMod 2) (Fin n → ZMod 2) // Module.finrank (ZMod 2) W' = k - 1}
      let eYes : S_yes ≃ T' :=
        { toFun := fun ⟨⟨W, hW⟩, he0⟩ =>
            have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker ((tailLin n).domRestrict W)) =
                1 := by
              have h1 : LinearMap.ker ((tailLin n).domRestrict W) =
                  Submodule.span (ZMod 2) {(⟨e0, he0⟩ : W)} := by
                ext ⟨x, hxW⟩
                simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply,
                  Submodule.mem_span_singleton]
                have hxk : tailLin n x = 0 ↔ x ∈ LinearMap.ker (tailLin n) := Iff.rfl
                rw [hxk, hker_tail, Submodule.mem_span_singleton]
                constructor
                · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
                · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
              rw [h1, finrank_span_singleton]
              intro h0
              have h0' := congrFun (congrArg Subtype.val h0) 0
              simp [e0] at h0'
            have hrank : Module.finrank (ZMod 2) (W.map (tailLin n)) = k - 1 := by
              have h1 := LinearMap.finrank_range_add_finrank_ker ((tailLin n).domRestrict W)
              rw [hker_eq] at h1
              have hrange : LinearMap.range ((tailLin n).domRestrict W) = W.map (tailLin n) := by
                ext y; simp [Submodule.mem_map]
              rw [hrange] at h1
              omega
            ⟨W.map (tailLin n), hrank⟩
          invFun := fun ⟨W', hW'⟩ =>
            have he0 : e0 ∈ W'.comap (tailLin n) := by
              change tailLin n e0 ∈ W'
              have h0 : tailLin n e0 = 0 := funext fun j => by
                rw [tailLin_apply]
                change e0 j.succ = 0
                simp [e0]
              rw [h0]
              exact W'.zero_mem
            have hrank : Module.finrank (ZMod 2) (W'.comap (tailLin n)) = k := by
              have hker_eq : Module.finrank (ZMod 2)
                  (LinearMap.ker ((tailLin n).domRestrict (W'.comap (tailLin n)))) = 1 := by
                have h1 : LinearMap.ker ((tailLin n).domRestrict (W'.comap (tailLin n))) =
                    Submodule.span (ZMod 2) {(⟨e0, he0⟩ : W'.comap (tailLin n))} := by
                  ext ⟨x, hx⟩
                  simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply,
                    Submodule.mem_span_singleton]
                  have hxk : tailLin n x = 0 ↔ x ∈ LinearMap.ker (tailLin n) := Iff.rfl
                  rw [hxk, hker_tail, Submodule.mem_span_singleton]
                  constructor
                  · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
                  · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
                rw [h1, finrank_span_singleton]
                intro h0
                have h0' := congrFun (congrArg Subtype.val h0) 0
                simp [e0] at h0'
              have hrange : LinearMap.range ((tailLin n).domRestrict (W'.comap (tailLin n))) =
                  W' := by
                ext y
                simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
                  Submodule.mem_comap]
                constructor
                · rintro ⟨x, hx, rfl⟩; exact hx
                · intro hy
                  obtain ⟨x, rfl⟩ := hsurj_tail y
                  exact ⟨x, hy, rfl⟩
              have h1 := LinearMap.finrank_range_add_finrank_ker
                ((tailLin n).domRestrict (W'.comap (tailLin n)))
              rw [hrange, hker_eq, hW'] at h1
              omega
            ⟨⟨W'.comap (tailLin n), hrank⟩, he0⟩
          left_inv := fun ⟨⟨W, hW⟩, he0⟩ => by
            ext x
            simp only [Submodule.mem_comap, Submodule.mem_map]
            constructor
            · rintro ⟨y, hyW, hyx⟩
              have hdiff : x - y ∈ LinearMap.ker (tailLin n) := by
                simp only [LinearMap.mem_ker, map_sub, hyx, sub_self]
              rw [hker_tail, Submodule.mem_span_singleton] at hdiff
              obtain ⟨c, hc⟩ := hdiff
              have hx : x = c • e0 + y := by rw [hc]; abel
              rw [hx]
              exact W.add_mem (W.smul_mem c he0) hyW
            · intro hxW
              exact ⟨x, hxW, rfl⟩
          right_inv := fun ⟨W', hW'⟩ => by
            ext y
            simp only [Submodule.mem_map, Submodule.mem_comap]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hy
              obtain ⟨x, rfl⟩ := hsurj_tail y
              exact ⟨x, hy, rfl⟩ }
      rw [Fintype.card_congr eYes, grassmannCard, Nat.card_eq_fintype_card]
  rw [grassmannCard, Nat.card_eq_fintype_card]
  change Fintype.card S = _
  rw [hpart, hno_card, hyes_card]

/-- Exact `q`-binomial identity for binary Grassmannian counts:
`∑_{k=0}^n G(n, k) · 2^{k(k-1)/2} · x^k = ∏_{j=0}^{n-1} (1 + 2^j · x)`. -/
theorem qBinomial_sum (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      (grassmannCard n k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * x ^ k =
      ∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ j * x) := by
  induction n generalizing x with
  | zero =>
    simp [grassmannCard_zero_zero]
  | succ n ih =>
    have hsplit :
        ∑ k ∈ Finset.range (n + 2),
          (grassmannCard (n + 1) k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * x ^ k =
        (∑ k ∈ Finset.range (n + 2),
          ((2 : ℝ) ^ k * (grassmannCard n k : ℝ)) * (2 : ℝ) ^ (k * (k - 1) / 2) * x ^ k) +
        (∑ k ∈ Finset.range (n + 2),
          (if k = 0 then (0 : ℝ) else (grassmannCard n (k - 1) : ℝ)) *
            (2 : ℝ) ^ (k * (k - 1) / 2) * x ^ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [grassmannCard_succ]
      push_cast
      split_ifs <;> ring
    rw [hsplit]
    have hsum1 :
        ∑ k ∈ Finset.range (n + 2),
          ((2 : ℝ) ^ k * (grassmannCard n k : ℝ)) * (2 : ℝ) ^ (k * (k - 1) / 2) * x ^ k =
        ∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ (j + 1) * x) := by
      rw [Finset.sum_range_succ, grassmannCard_gt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hterm : ∀ k : ℕ,
          ((2 : ℝ) ^ k * (grassmannCard n k : ℝ)) * (2 : ℝ) ^ (k * (k - 1) / 2) * x ^ k =
            (grassmannCard n k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (2 * x) ^ k := by
        intro k; rw [mul_pow]; ring
      simp_rw [hterm]
      rw [ih (2 * x)]
      refine Finset.prod_congr rfl fun j _ => by rw [pow_succ]; ring
    have hsum2 :
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then (0 : ℝ) else (grassmannCard n (k - 1) : ℝ)) *
            (2 : ℝ) ^ (k * (k - 1) / 2) * x ^ k =
        x * ∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ (j + 1) * x) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hterm : ∀ m : ℕ,
          (grassmannCard n m : ℝ) * (2 : ℝ) ^ ((m + 1) * m / 2) * x ^ (m + 1) =
            x * ((grassmannCard n m : ℝ) * (2 : ℝ) ^ (m * (m - 1) / 2) * (2 * x) ^ m) := by
        intro m
        have hexp : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
          have hmul : (m + 1) * m = m * (m - 1) + 2 * m := by
            cases m with
            | zero => simp
            | succ r => simp only [Nat.add_sub_cancel]; ring
          omega
        rw [hexp, pow_add, pow_succ, mul_pow]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ih (2 * x)]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hsum1, hsum2, Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    ring

/-! ### Canonical `n`-qubit stabilizer states (`StabState n`) -/

/-- Canonical `n`-qubit stabilizer state parametrized by a binary subspace `W ≤ 𝔽₂ⁿ`,
an affine coset `c ∈ 𝔽₂ⁿ ⧸ W`, and a normalized quadratic `ZMod 4` phase `φ : QuadPhase W`. -/
structure StabState (n : ℕ) : Type where
  /-- Supporting linear subspace `W ≤ (Fin n → ZMod 2)`. -/
  subspace : Submodule (ZMod 2) (Fin n → ZMod 2)
  /-- Affine coset `v₀ + W ∈ (Fin n → ZMod 2) ⧸ W`. -/
  coset : (Fin n → ZMod 2) ⧸ subspace
  /-- Normalized quadratic phase `φ : QuadPhase W` relative to `coset.out`. -/
  phase : QuadPhase subspace

namespace StabState

/-- Construct a canonical `StabState n` from ANY representative `v : Fin n → ZMod 2` of the coset
and any `QuadPhase W` relative to `v` (automatically shifting to the canonical basepoint
`coset.out`). -/
noncomputable def mkFromRep {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) (φ : QuadPhase W) : StabState n :=
  let c : (Fin n → ZMod 2) ⧸ W := Submodule.Quotient.mk v
  let hu : c.out - v ∈ W := (Submodule.Quotient.eq W).mp (Quotient.out_eq c)
  ⟨W, c, φ.shift ⟨c.out - v, hu⟩⟩

/-- Normalized state vector `|ψ_s⟩ = |W|^{-1/2} ∑_{w ∈ W} i^{φ(w)} |v₀ + w⟩` in
`EuclideanSpace ℂ (Fin n → Bool)`. -/
noncomputable def vec {n : ℕ} (s : StabState n) : EuclideanSpace ℂ (Fin n → Bool) := by
  classical
  exact WithLp.toLp 2 fun b =>
    let x := boolVecEquivZ2 n b
    if h : x - s.coset.out ∈ s.subspace then
      (((Real.sqrt (Fintype.card s.subspace))⁻¹ : ℝ) : ℂ) *
        iPow (s.phase.toFun ⟨x - s.coset.out, h⟩)
    else 0

/-- Rank-1 density-matrix projector `|ψ_s⟩⟨ψ_s|`. -/
noncomputable def proj {n : ℕ} (s : StabState n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pureState s.vec

theorem proj_eq_pureState {n : ℕ} (s : StabState n) : s.proj = pureState s.vec := by rfl

@[simp] theorem mkFromRep_subspace {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) (φ : QuadPhase W) : (mkFromRep W v φ).subspace = W := by rfl

/-- Explicit entry of `s.vec` at a computational basis vector `b : Fin n → Bool`. -/
theorem vec_apply {n : ℕ} (s : StabState n) (b : Fin n → Bool) :
    s.vec.ofLp b =
      let x := boolVecEquivZ2 n b
      @dite ℂ (x - s.coset.out ∈ s.subspace) (Classical.propDecidable _)
        (fun h => (((Real.sqrt (Nat.card s.subspace))⁻¹ : ℝ) : ℂ) *
          iPow (s.phase.toFun ⟨x - s.coset.out, h⟩))
        (fun _ => 0) := by
  classical
  simp only [vec, Nat.card_eq_fintype_card]

/-- Explicit entry formula for `(mkFromRep W v φ).vec` up to a global unit phase `ω`. -/
theorem mkFromRep_vec_phase {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) (φ : QuadPhase W) :
    ∃ ω : ℂ, ω * star ω = 1 ∧ ∀ b : Fin n → Bool,
      (mkFromRep W v φ).vec.ofLp b =
        ω * (@dite ℂ (boolVecEquivZ2 n b - v ∈ W) (Classical.propDecidable _)
          (fun h => (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
            iPow (φ.toFun ⟨boolVecEquivZ2 n b - v, h⟩))
          (fun _ => 0)) := by
  classical
  set q : (Fin n → ZMod 2) ⧸ W := Submodule.Quotient.mk v
  set u : W := ⟨q.out - v, (Submodule.Quotient.eq W).mp (Quotient.out_eq q)⟩
  refine ⟨iPow (-φ.toFun u), iPow_mul_star_self _, fun b => ?_⟩
  rw [vec_apply]
  change (if h : boolVecEquivZ2 n b - q.out ∈ W then
      (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
        iPow ((φ.shift u).toFun ⟨boolVecEquivZ2 n b - q.out, h⟩)
    else 0) = _
  set x := boolVecEquivZ2 n b
  have hmem : x - q.out ∈ W ↔ x - v ∈ W := by
    constructor
    · intro hx
      have : x - v = (x - q.out) + (q.out - v) := by abel
      rw [this]; exact W.add_mem hx u.2
    · intro hx
      have : x - q.out = (x - v) - (q.out - v) := by abel
      rw [this]; exact W.sub_mem hx u.2
  by_cases hx : x - v ∈ W
  · have hx' : x - q.out ∈ W := hmem.mpr hx
    simp only [hx, hx', ↓reduceDIte, QuadPhase.shift_toFun]
    have hux : u + ⟨x - q.out, hx'⟩ = ⟨x - v, hx⟩ := by
      ext i
      change (q.out - v) i + (x - q.out) i = (x - v) i
      simp only [Pi.sub_apply]
      abel
    rw [hux, sub_eq_add_neg, iPow_add]
    ring
  · have hx' : x - q.out ∉ W := fun h => hx (hmem.mp h)
    simp [hx, hx']

/-- Explicit matrix entry of `(mkFromRep W v φ).proj`, independent of `coset.out`. -/
theorem proj_mkFromRep_apply {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) (φ : QuadPhase W) (b c : Fin n → Bool) :
    (mkFromRep W v φ).proj b c =
      let x := boolVecEquivZ2 n b
      let y := boolVecEquivZ2 n c
      @dite ℂ (x - v ∈ W) (Classical.propDecidable _)
        (fun hx => @dite ℂ (y - v ∈ W) (Classical.propDecidable _)
          (fun hy => ((Nat.card W : ℂ)⁻¹) * iPow (φ.toFun ⟨x - v, hx⟩ - φ.toFun ⟨y - v, hy⟩))
          (fun _ => 0))
        (fun _ => 0) := by
  classical
  obtain ⟨ω, hω, hvec⟩ := mkFromRep_vec_phase W v φ
  rw [proj_eq_pureState, pureState_apply, hvec b, hvec c]
  set x := boolVecEquivZ2 n b
  set y := boolVecEquivZ2 n c
  have hcard_pos : (0 : ℝ) ≤ (Nat.card W : ℝ) := Nat.cast_nonneg _
  have hsqrt : (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
      star (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) = ((Nat.card W : ℂ)⁻¹) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hcard_pos]
    push_cast
    rfl
  by_cases hx : x - v ∈ W
  · by_cases hy : y - v ∈ W
    · simp only [hx, hy, ↓reduceDIte, star_mul']
      calc
        ω * ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun ⟨x - v, hx⟩)) *
            (star ω * (star (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
              star (iPow (φ.toFun ⟨y - v, hy⟩))))
            = (ω * star ω) *
              ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
                star (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ)) *
              (iPow (φ.toFun ⟨x - v, hx⟩) * star (iPow (φ.toFun ⟨y - v, hy⟩))) := by ring
        _ = ((Nat.card W : ℂ)⁻¹) * iPow (φ.toFun ⟨x - v, hx⟩ - φ.toFun ⟨y - v, hy⟩) := by
          rw [hω, one_mul, hsqrt, ← iPow_sub]
    · simp [hx, hy]
  · simp [hx]

/-- Every canonical stabilizer state vector is a unit vector: `‖s.vec‖ = 1`. -/
theorem norm_vec {n : ℕ} (s : StabState n) : ‖s.vec‖ = 1 := by
  classical
  have hsq : ‖s.vec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ b : Fin n → Bool, ‖s.vec.ofLp b‖ ^ 2 =
        if boolVecEquivZ2 n b - s.coset.out ∈ s.subspace then
          (Fintype.card s.subspace : ℝ)⁻¹
        else 0 := by
      intro b
      simp only [vec]
      split_ifs with h
      · rw [norm_mul, norm_iPow, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      · simp
    simp_rw [hpt]
    rw [Fintype.sum_equiv (boolVecEquivZ2 n) _
      (fun x : Fin n → ZMod 2 =>
        if x - s.coset.out ∈ s.subspace then (Fintype.card s.subspace : ℝ)⁻¹ else 0)
      (fun _ => rfl)]
    let shiftEquiv : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.subRight s.coset.out
    rw [Fintype.sum_equiv shiftEquiv
      (fun x : Fin n → ZMod 2 =>
        if x - s.coset.out ∈ s.subspace then (Fintype.card s.subspace : ℝ)⁻¹ else 0)
      (fun w : Fin n → ZMod 2 =>
        if w ∈ s.subspace then (Fintype.card s.subspace : ℝ)⁻¹ else 0)
      (fun _ => rfl)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun w : Fin n → ZMod 2 => w ∈ s.subspace).card =
        Fintype.card s.subspace := by
      rw [← Fintype.card_subtype]
    rw [hcard]
    have hpos : (0 : ℝ) < (Fintype.card s.subspace : ℝ) := by
      have : Nonempty s.subspace := ⟨⟨0, s.subspace.zero_mem⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg s.vec]

theorem isDensityMatrix_proj {n : ℕ} (s : StabState n) : IsDensityMatrix s.proj :=
  isDensityMatrix_pureState s.norm_vec

/-- **Projector injectivity**: distinct canonical stabilizer states have distinct projectors. -/
theorem proj_injective {n : ℕ} : Function.Injective (proj (n := n)) := by
  classical
  intro s₁ s₂ hproj
  have hcoset_mem : ∀ x : Fin n → ZMod 2,
      x - s₁.coset.out ∈ s₁.subspace ↔ x - s₂.coset.out ∈ s₂.subspace := by
    intro x
    have hdiag := congrFun (congrFun hproj ((boolVecEquivZ2 n).symm x)) ((boolVecEquivZ2 n).symm x)
    have hnz : ∀ s : StabState n,
        s.proj ((boolVecEquivZ2 n).symm x) ((boolVecEquivZ2 n).symm x) ≠ 0 ↔
        x - s.coset.out ∈ s.subspace := by
      intro s
      simp only [proj, pureState_apply, vec, Equiv.apply_symm_apply]
      split_ifs with hx
      · have : Nonempty s.subspace := ⟨⟨0, s.subspace.zero_mem⟩⟩
        have hpos : (0 : ℝ) < Fintype.card s.subspace := Nat.cast_pos.mpr Fintype.card_pos
        have hinv_ne : (((Real.sqrt (Fintype.card s.subspace))⁻¹ : ℝ) : ℂ) ≠ 0 := by
          simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
        have hip : iPow (s.phase.toFun ⟨x - s.coset.out, hx⟩) ≠ 0 := by
          intro h0
          have := norm_iPow (s.phase.toFun ⟨x - s.coset.out, hx⟩)
          rw [h0, norm_zero] at this
          norm_num at this
        have hval_ne : (((Real.sqrt (Fintype.card s.subspace))⁻¹ : ℝ) : ℂ) *
            iPow (s.phase.toFun ⟨x - s.coset.out, hx⟩) ≠ 0 := mul_ne_zero hinv_ne hip
        exact ⟨fun _ => hx, fun _ => mul_ne_zero hval_ne (star_ne_zero.mpr hval_ne)⟩
      · simp [hx]
    rw [← hnz s₁, hdiag, hnz s₂]
  have hv1_in_2 : s₁.coset.out - s₂.coset.out ∈ s₂.subspace :=
    (hcoset_mem s₁.coset.out).mp (by simp)
  have hsub : s₁.subspace = s₂.subspace := by
    ext w
    have h1 : w ∈ s₁.subspace ↔ (w + s₁.coset.out) - s₁.coset.out ∈ s₁.subspace := by
      simp
    rw [h1, hcoset_mem]
    constructor
    · intro hw
      have : w = (w + s₁.coset.out - s₂.coset.out) - (s₁.coset.out - s₂.coset.out) := by abel
      rw [this]
      exact s₂.subspace.sub_mem hw hv1_in_2
    · intro hw
      have : w + s₁.coset.out - s₂.coset.out = w + (s₁.coset.out - s₂.coset.out) := by abel
      rw [this]
      exact s₂.subspace.add_mem hw hv1_in_2
  cases s₁ with
  | mk W₁ c₁ φ₁ =>
    cases s₂ with
    | mk W₂ c₂ φ₂ =>
      dsimp only at hsub hv1_in_2 hproj
      subst hsub
      have hc : c₁ = c₂ := by
        rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
        exact (Submodule.Quotient.eq W₁).mpr hv1_in_2
      subst hc
      congr 1
      ext ⟨w, hw⟩
      have hentry := congrFun (congrFun hproj
        ((boolVecEquivZ2 n).symm (w + c₁.out))) ((boolVecEquivZ2 n).symm c₁.out)
      have h0 : (⟨0, W₁.zero_mem⟩ : W₁) = 0 := rfl
      simp only [proj, pureState_apply, vec, Equiv.apply_symm_apply,
        add_sub_cancel_right, sub_self, hw, W₁.zero_mem, ↓reduceDIte,
        h0, QuadPhase.map_zero, iPow_zero, mul_one] at hentry
      have : Nonempty W₁ := ⟨⟨0, W₁.zero_mem⟩⟩
      have hpos : (0 : ℝ) < Fintype.card W₁ := Nat.cast_pos.mpr Fintype.card_pos
      have hinv_ne : (((Real.sqrt (Fintype.card W₁))⁻¹ : ℝ) : ℂ) ≠ 0 := by
        simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
      have hstar_ne : star (((Real.sqrt (Fintype.card W₁))⁻¹ : ℝ) : ℂ) ≠ 0 :=
        star_ne_zero.mpr hinv_ne
      have hcancel : iPow (φ₁.toFun ⟨w, hw⟩) = iPow (φ₂.toFun ⟨w, hw⟩) := by
        have h1 : (((Real.sqrt (Fintype.card W₁))⁻¹ : ℝ) : ℂ) * iPow (φ₁.toFun ⟨w, hw⟩) =
            (((Real.sqrt (Fintype.card W₁))⁻¹ : ℝ) : ℂ) * iPow (φ₂.toFun ⟨w, hw⟩) :=
          mul_right_cancel₀ hstar_ne hentry
        exact mul_left_cancel₀ hinv_ne h1
      exact iPow_injective hcancel

/-- Computational basis state `|b⟩` as a canonical `StabState n` (`W = ⊥`, coset `{b}`, `φ = 0`). -/
noncomputable def basisStab {n : ℕ} (b : Fin n → Bool) : StabState n :=
  mkFromRep ⊥ (boolVecEquivZ2 n b) 0

/-- The projector of `basisStab b` is `pureState (ket b)`. -/
theorem basisStab_proj {n : ℕ} (b : Fin n → Bool) :
    (basisStab b).proj = pureState (ket b) := by
  ext u v
  rw [basisStab, proj_mkFromRep_apply]
  simp only [Submodule.mem_bot, sub_eq_zero, Equiv.apply_eq_iff_eq,
    QuadPhase.zero_toFun, sub_self, iPow_zero, mul_one, pureState_apply, ket_apply]
  by_cases hu : u = b <;> by_cases hv : v = b <;> simp [hu, hv]

noncomputable instance instFintypeStabState (n : ℕ) : Fintype (StabState n) := by
  classical
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective (fun W => (W : Set (Fin n → ZMod 2))) SetLike.coe_injective
  let : Fintype (Submodule (ZMod 2) (Fin n → ZMod 2)) := Fintype.ofFinite _
  let e : StabState n ≃
      Σ W : Submodule (ZMod 2) (Fin n → ZMod 2), ((Fin n → ZMod 2) ⧸ W) × QuadPhase W :=
    { toFun := fun s => ⟨s.subspace, s.coset, s.phase⟩
      invFun := fun ⟨W, c, φ⟩ => ⟨W, c, φ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Exact cardinality of `StabState n`:
`|StabState n| = 2^n · ∏_{j=0}^{n-1} (1 + 2^{j+1})`. -/
theorem card_stabState (n : ℕ) :
    (Fintype.card (StabState n) : ℝ) =
      (2 : ℝ) ^ n * ∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ j * 2) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective (fun W => (W : Set (Fin n → ZMod 2))) SetLike.coe_injective
  let : Fintype (Submodule (ZMod 2) (Fin n → ZMod 2)) := Fintype.ofFinite _
  let e : StabState n ≃
      Σ W : Submodule (ZMod 2) (Fin n → ZMod 2), ((Fin n → ZMod 2) ⧸ W) × QuadPhase W :=
    ⟨fun s => ⟨s.subspace, s.coset, s.phase⟩, fun ⟨W, c, φ⟩ => ⟨W, c, φ⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hcard_nat : Fintype.card (StabState n) =
      ∑ W : Submodule (ZMod 2) (Fin n → ZMod 2),
        Fintype.card ((Fin n → ZMod 2) ⧸ W) * Fintype.card (QuadPhase W) := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun W _ => Fintype.card_prod _ _
  have hterm : ∀ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      let k := Module.finrank (ZMod 2) W
      ((Fintype.card ((Fin n → ZMod 2) ⧸ W) * Fintype.card (QuadPhase W) : ℕ) : ℝ) =
        (2 : ℝ) ^ n * (2 : ℝ) ^ (k * (k - 1) / 2) * (2 : ℝ) ^ k := by
    intro W k
    have hq_rank : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ W) + k = n := by
      have h := Submodule.finrank_quotient_add_finrank W
      rwa [Module.finrank_pi, Fintype.card_fin] at h
    have hq_card : Fintype.card ((Fin n → ZMod 2) ⧸ W) = 2 ^ (n - k) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      congr 1
      omega
    have hk_le : k ≤ n := by omega
    rw [hq_card, QuadPhase.card_quadPhase]
    push_cast
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [h4, show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk_le]]
    ring
  rw [hcard_nat, Nat.cast_sum]
  simp_rw [hterm]
  have hgroup :
      (∑ W : Submodule (ZMod 2) (Fin n → ZMod 2),
        (2 : ℝ) ^ n * (2 : ℝ) ^ (Module.finrank (ZMod 2) W *
          (Module.finrank (ZMod 2) W - 1) / 2) * (2 : ℝ) ^ Module.finrank (ZMod 2) W) =
      (2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (grassmannCard n k : ℝ) * (2 : ℝ) ^ (k * (k - 1) / 2) * (2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    have hmaps : ∀ W ∈ (Finset.univ : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))),
        Module.finrank (ZMod 2) W ∈ Finset.range (n + 1) := by
      intro W _
      rw [Finset.mem_range]
      have hle : Module.finrank (ZMod 2) W ≤ n := by
        have h := Submodule.finrank_le W
        rwa [Module.finrank_pi, Fintype.card_fin] at h
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : ∀ W ∈ Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) =>
        Module.finrank (ZMod 2) W = k),
        (2 : ℝ) ^ n * (2 : ℝ) ^ (Module.finrank (ZMod 2) W *
          (Module.finrank (ZMod 2) W - 1) / 2) * (2 : ℝ) ^ Module.finrank (ZMod 2) W =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (k * (k - 1) / 2) * (2 : ℝ) ^ k) := by
      intro W hW
      rw [(Finset.mem_filter.mp hW).2]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hgc : (Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) =>
        Module.finrank (ZMod 2) W = k)).card = grassmannCard n k := by
      rw [grassmannCard, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [hgc]
    ring
  rw [hgroup, qBinomial_sum]

/-- Exact sixth-moment overlap sum with `|0^n⟩`:
`∑_{s : StabState n} |⟨0^n | s⟩|⁶ = ∏_{j=0}^{n-1} (1 + 2^j · 2⁻¹)`. -/
theorem sum_stabState_overlap_pow_six (n : ℕ) :
    ∑ s : StabState n, ‖s.vec.ofLp (fun _ => false)‖ ^ 6 =
      ∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ j * (2 : ℝ)⁻¹) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective (fun W => (W : Set (Fin n → ZMod 2))) SetLike.coe_injective
  let : Fintype (Submodule (ZMod 2) (Fin n → ZMod 2)) := Fintype.ofFinite _
  let e : StabState n ≃
      Σ W : Submodule (ZMod 2) (Fin n → ZMod 2), ((Fin n → ZMod 2) ⧸ W) × QuadPhase W :=
    ⟨fun s => ⟨s.subspace, s.coset, s.phase⟩, fun ⟨W, c, φ⟩ => ⟨W, c, φ⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.sum_equiv e _ (fun x => ‖(e.symm x).vec.ofLp (fun _ => false)‖ ^ 6)
    (fun s => by simp [e])]
  rw [Fintype.sum_sigma]
  have hWsum : ∀ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      let k := Module.finrank (ZMod 2) W
      ∑ p : ((Fin n → ZMod 2) ⧸ W) × QuadPhase W,
          ‖(e.symm ⟨W, p⟩).vec.ofLp (fun _ => false)‖ ^ 6 =
        (2 : ℝ) ^ (k * (k - 1) / 2) * ((2 : ℝ)⁻¹) ^ k := by
    intro W k
    rw [Fintype.sum_prod_type]
    have hpt : ∀ (c : (Fin n → ZMod 2) ⧸ W) (φ : QuadPhase W),
        ‖(e.symm ⟨W, (c, φ)⟩).vec.ofLp (fun _ => false)‖ ^ 6 =
          if c = 0 then ((2 : ℝ)⁻¹) ^ (3 * k) else 0 := by
      intro c φ
      have h0 : boolVecEquivZ2 n (fun _ => false) = 0 := funext fun _ => by simp
      have hmem : (0 : Fin n → ZMod 2) - c.out ∈ W ↔ c = 0 := by
        rw [zero_sub, Submodule.neg_mem_iff]
        have hq : c.out ∈ W ↔ Submodule.Quotient.mk c.out = (0 : (Fin n → ZMod 2) ⧸ W) :=
          (Submodule.Quotient.mk_eq_zero W).symm
        have hmk : Submodule.Quotient.mk c.out = c := Quotient.out_eq c
        rwa [hmk] at hq
      simp only [e, Equiv.coe_fn_symm_mk, vec, h0]
      split_ifs with h1 h2 h3
      · rw [norm_mul, norm_iPow, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          inv_pow]
        have hcardW : Fintype.card W = 2 ^ k := by
          rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
        have hsq6 : (Real.sqrt (Fintype.card W : ℝ)) ^ 6 = ((Fintype.card W : ℝ) ^ 3) := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hsq6, hcardW]
        push_cast
        rw [inv_pow, ← pow_mul, mul_comm k 3, ← inv_pow]
      · exact absurd (hmem.mp h1) h2
      · exact absurd (hmem.mpr h3) h1
      · simp
    simp_rw [hpt]
    have hinner : ∀ c : (Fin n → ZMod 2) ⧸ W,
        (∑ _φ : QuadPhase W, if c = 0 then ((2 : ℝ)⁻¹) ^ (3 * k) else 0) =
          if c = 0 then (Fintype.card (QuadPhase W) : ℝ) * ((2 : ℝ)⁻¹) ^ (3 * k) else 0 := by
      intro c
      by_cases hc : c = 0
      · subst hc; simp [Finset.sum_const, nsmul_eq_mul]
      · simp [hc]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (0 : (Fin n → ZMod 2) ⧸ W)]
    simp only [Finset.mem_univ, ↓reduceIte, QuadPhase.card_quadPhase]
    push_cast
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
      rw [pow_mul]; norm_num
    rw [h4, inv_pow, inv_pow]
    have h2 : (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k := by
      rw [← pow_add, show 2 * k + k = 3 * k by omega]
    rw [h2]
    have hne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hne, hne2]
    rfl
  simp_rw [hWsum]
  have hmaps : ∀ W ∈ (Finset.univ : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))),
      Module.finrank (ZMod 2) W ∈ Finset.range (n + 1) := by
    intro W _
    rw [Finset.mem_range]
    have hle : Module.finrank (ZMod 2) W ≤ n := by
      have h := Submodule.finrank_le W
      rwa [Module.finrank_pi, Fintype.card_fin] at h
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← qBinomial_sum n (2 : ℝ)⁻¹]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ W ∈ Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) =>
      Module.finrank (ZMod 2) W = k),
      (2 : ℝ) ^ (Module.finrank (ZMod 2) W * (Module.finrank (ZMod 2) W - 1) / 2) *
        ((2 : ℝ)⁻¹) ^ Module.finrank (ZMod 2) W =
      (2 : ℝ) ^ (k * (k - 1) / 2) * ((2 : ℝ)⁻¹) ^ k := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hgc : (Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin n → ZMod 2) =>
      Module.finrank (ZMod 2) W = k)).card = grassmannCard n k := by
    rw [grassmannCard, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  rw [hgc]
  ring

/-- Key Welch-bound identity for the `n`-qubit stabilizer 3-design:
`(∑_{s : StabState n} |⟨0^n | s⟩|⁶) · 2^n (2^n + 1)(2^n + 2) = 6 · |StabState n|`. -/
theorem overlap_six_mul_symDim_eq (n : ℕ) :
    (∑ s : StabState n, ‖s.vec.ofLp (fun _ => false)‖ ^ 6) *
      ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) * ((2 : ℝ) ^ n + 2)) =
      6 * (Fintype.card (StabState n) : ℝ) := by
  rw [sum_stabState_overlap_pow_six, card_stabState]
  induction n with
  | zero =>
    simp
    norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : (1 + (2 : ℝ) ^ n * (2 : ℝ)⁻¹) * ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1) + 1) *
        ((2 : ℝ) ^ (n + 1) + 2)) =
      ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) * ((2 : ℝ) ^ n + 2)) *
        (2 * (1 + (2 : ℝ) ^ n * 2)) := by
      rw [pow_succ]
      ring
    calc
      ((∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ j * (2 : ℝ)⁻¹)) *
          (1 + (2 : ℝ) ^ n * (2 : ℝ)⁻¹)) *
          ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1) + 1) * ((2 : ℝ) ^ (n + 1) + 2))
          = (∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ j * (2 : ℝ)⁻¹)) *
              ((1 + (2 : ℝ) ^ n * (2 : ℝ)⁻¹) *
                ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1) + 1) * ((2 : ℝ) ^ (n + 1) + 2))) := by
        ring
      _ = ((∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ j * (2 : ℝ)⁻¹)) *
            ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) * ((2 : ℝ) ^ n + 2))) *
            (2 * (1 + (2 : ℝ) ^ n * 2)) := by
        rw [h1]; ring
      _ = (6 * ((2 : ℝ) ^ n * ∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ j * 2))) *
            (2 * (1 + (2 : ℝ) ^ n * 2)) := by
        rw [ih]
      _ = 6 * ((2 : ℝ) ^ (n + 1) *
            ((∏ j ∈ Finset.range n, (1 + (2 : ℝ) ^ j * 2)) * (1 + (2 : ℝ) ^ n * 2))) := by
        rw [pow_succ]; ring

end StabState

end Papers.arxiv_2410_11957
