module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, Aoi
   Murakami, Shoma Morimoto, "A Problem of Knot", arXiv:2409.02932 (v1),
   https://arxiv.org/abs/2409.02932. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02932.Defs
public import TauCeti.KnotTheory.PDCode.Components
public import TauCeti.KnotTheory.PDCode.Planar

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.ComputedCycleType
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Planarity and Connectivity Classification for Tied Six-Blades (`arXiv:2409.02932v1`)

This module proves spherical planarity (`IsPlanar`), computes exact link component counts for all
256 glued six-blade diagrams `gluedPDCode L R b` via fast `ℕ`-valued cycle-minimum and memoized
monodromy-component algorithms, and characterizes Type I (`componentCount > 1`) versus Type II
(`componentCount = 1`) diagrams via `HasCommonColumn L R`.

## Main declarations

* `orbitCountNat`, `gluedCrossComp`, `gluedMonodromyCountNat`, `gluedComponentCount`: executable
  face, monodromy, and component-count algorithms.
* `isPlanar_gluedPDCode`, `gluedPDCode_componentCount_eq`: spherical planarity and crossing-sign
  invariance of `componentCount` for all 256 glued diagrams.
* `IsTypeI`, `IsTypeII`, `isTypeI_iff_hasCommonColumn`, `isTypeII_iff_not_isTypeI`: connectivity
  classification and its equivalence to sharing a matrix column.

## Source correspondence

* `main.tex`: Definition `\label{defoftype}` (`IsTypeI` and
  `IsTypeII`).

## Formalization Notes

None.

All declarations stay strictly inside `namespace Papers.arxiv_2409_02932`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_02932

open TauCeti Equiv Equiv.Perm

/-- Pure `ℕ` face permutation for `gluedPDCode L R`. -/
@[expose] def gluedFaceNat (L R : EndType) (x : ℕ) : ℕ :=
  gluedEdgeNat L R (4 * (x / 4) + (x + 1) % 4)

/-- Pure `ℕ` component permutation for `gluedPDCode L R`. -/
@[expose] def gluedCompNat (L R : EndType) (x : ℕ) : ℕ :=
  let y := gluedEdgeNat L R x
  4 * (y / 4) + (y + 2) % 4

/-- Linear-time cycle-minimum test: `true` iff `i` is the minimum element on its `f`-orbit within
at most `steps` steps. -/
@[expose] def minCycleLoop (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | steps + 1, cur =>
    let nxt := f cur
    if nxt < i then false
    else if nxt = i then true
    else minCycleLoop f i steps nxt

/-- Executable orbit count of `f` on `{0, ..., k - 1}`. -/
@[expose] def orbitCountNat (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  (List.range k).countP fun i ↦ minCycleLoop f i k i

private theorem perm_pow_apply_eq_iterate {α : Type*} (σ : Perm α) :
    ∀ (s : ℕ) (x : α), (σ ^ s) x = Nat.iterate σ s x
  | 0, _ => rfl
  | s + 1, x => by
    rw [pow_succ, Perm.mul_apply, Function.iterate_succ_apply, perm_pow_apply_eq_iterate σ s]

private theorem exists_iterate_pos_le_eq_self {k : ℕ} (σ : Perm (Fin k)) (x : Fin k) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ Nat.iterate σ t x = x := by
  let g : Fin (k + 1) → Fin k := fun i ↦ Nat.iterate σ i.1 x
  obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hdiff : ∀ {u v : ℕ}, u < v → v ≤ k →
      Nat.iterate σ u x = Nat.iterate σ v x → ∃ t, 1 ≤ t ∧ t ≤ k ∧ Nat.iterate σ t x = x := by
    intro u v huv hvk hguv
    refine ⟨v - u, by omega, by omega, ?_⟩
    have hadd : Nat.iterate σ v x = Nat.iterate σ u (Nat.iterate σ (v - u) x) := by
      rw [← Function.iterate_add_apply, show u + (v - u) = v by omega]
    rw [hadd, ← perm_pow_apply_eq_iterate, ← perm_pow_apply_eq_iterate] at hguv
    exact (σ ^ u).injective hguv.symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
  · exact hdiff hlt (Nat.le_of_lt_succ b.isLt) hgab
  · exact hdiff hlt (Nat.le_of_lt_succ a.isLt) hgab.symm

private theorem sameCycle_iff_exists_lt {k : ℕ} (σ : Perm (Fin k)) (x y : Fin k) :
    σ.SameCycle x y ↔ ∃ s : ℕ, s < k ∧ Nat.iterate σ s x = y := by
  constructor
  · rintro ⟨z, hz⟩
    let q : ℕ := (-z).toNat + 1
    have hnonneg : 0 ≤ z + (q : ℤ) * (orderOf σ : ℤ) := by
      have : (1 : ℤ) ≤ orderOf σ := Int.ofNat_le.mpr (orderOf_pos σ)
      have : -z ≤ q := by omega
      nlinarith
    let m : ℕ := (z + (q : ℤ) * (orderOf σ : ℤ)).toNat
    have hm : (m : ℤ) = z + (q : ℤ) * (orderOf σ : ℤ) := Int.toNat_of_nonneg hnonneg
    have hzp : σ ^ (m : ℤ) = σ ^ z := by
      have hord : σ ^ (orderOf σ : ℤ) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
      rw [hm, zpow_add, mul_comm (q : ℤ), zpow_mul, hord, one_zpow, mul_one]
    have hex : ∃ n : ℕ, Nat.iterate σ n x = y := ⟨m, by
      rw [← perm_pow_apply_eq_iterate, ← zpow_natCast σ m, hzp]; exact hz⟩
    let n := Nat.find hex
    refine ⟨n, ?_, Nat.find_spec hex⟩
    by_contra hge
    have hnk : k ≤ n := Nat.le_of_not_lt hge
    obtain ⟨d, hd1, hdk, hd_fix⟩ := exists_iterate_pos_le_eq_self σ x
    have hdn : d ≤ n := le_trans hdk hnk
    have hsmaller : Nat.iterate σ (n - d) x = y := by
      calc
        Nat.iterate σ (n - d) x = Nat.iterate σ (n - d) (Nat.iterate σ d x) := by rw [hd_fix]
        _ = Nat.iterate σ (n - d + d) x := (Function.iterate_add_apply σ (n - d) d x).symm
        _ = Nat.iterate σ n x := by rw [Nat.sub_add_cancel hdn]
        _ = y := Nat.find_spec hex
    exact Nat.find_min hex (by omega) hsmaller
  · rintro ⟨s, _, rfl⟩
    refine ⟨(s : ℤ), ?_⟩
    rw [zpow_natCast, perm_pow_apply_eq_iterate]

private theorem iterate_mod_eq_of_iterate_eq {k t : ℕ} (σ : Perm (Fin k)) (x : Fin k)
    (hfix : Nat.iterate σ t x = x) :
    ∀ m : ℕ, Nat.iterate σ m x = Nat.iterate σ (m % t) x := by
  have hmul : ∀ q : ℕ, Nat.iterate σ (q * t) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hfix, ih]
  intro m
  have hdiv : m % t + m / t * t = m := by rw [mul_comm]; exact Nat.mod_add_div m t
  calc
    Nat.iterate σ m x = Nat.iterate σ (m % t + m / t * t) x := by rw [hdiv]
    _ = Nat.iterate σ (m % t) (Nat.iterate σ (m / t * t) x) :=
      Function.iterate_add_apply σ (m % t) (m / t * t) x
    _ = Nat.iterate σ (m % t) x := by rw [hmul]

private theorem minCycleLoop_eq_true_iff {k : ℕ} (σ : Perm (Fin k)) (f : ℕ → ℕ)
    (hf : ∀ z : Fin k, (σ z).1 = f z.1) (x : Fin k) :
    ∀ (s : ℕ) (y : Fin k),
      minCycleLoop f x.1 s y.1 = true ↔
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ Nat.iterate σ t y = x ∧
          ∀ r : ℕ, 1 ≤ r → r < t → x.1 < (Nat.iterate σ r y).1
  | 0, _ => by simp [minCycleLoop]
  | s + 1, y => by
    dsimp only [minCycleLoop]
    rw [← hf y]
    split_ifs with hlt heq
    · simp only [false_iff, not_exists, not_and]
      intro t ht1 _ ht hmin
      rcases eq_or_lt_of_le ht1 with rfl | htgt
      · rw [Function.iterate_one] at ht; subst ht; omega
      · have h1 := hmin 1 le_rfl htgt
        rw [Function.iterate_one] at h1; omega
    · simp only [true_iff]
      refine ⟨1, le_rfl, Nat.le_add_left 1 s, by rw [Function.iterate_one]; exact Fin.ext heq,
        fun r hr1 hrt ↦ by omega⟩
    · have hgt : x.1 < (σ y).1 := by omega
      rw [minCycleLoop_eq_true_iff σ f hf x s (σ y)]
      constructor
      · rintro ⟨t', ht'1, ht's, ht', hmin'⟩
        refine ⟨t' + 1, by omega, by omega, ?_, fun r hr1 hrt ↦ ?_⟩
        · rw [Function.iterate_succ_apply]; exact ht'
        · rcases eq_or_lt_of_le hr1 with rfl | hrgt
          · rw [Function.iterate_one]; exact hgt
          · have hr' : r = (r - 1) + 1 := by omega
            rw [hr', Function.iterate_succ_apply]
            exact hmin' (r - 1) (by omega) (by omega)
      · rintro ⟨t, ht1, hts, ht, hmin⟩
        have htne1 : t ≠ 1 := by
          rintro rfl
          rw [Function.iterate_one] at ht
          subst ht; omega
        have htsucc : (t - 1).succ = t := by omega
        refine ⟨t - 1, by omega, by omega, ?_, fun r hr1 hrt ↦ ?_⟩
        · rw [← Function.iterate_succ_apply σ (t - 1) y, htsucc]
          exact ht
        · rw [← Function.iterate_succ_apply σ r y]
          exact hmin (r + 1) (by omega) (by omega)

private theorem sum_fin_ite_eq_countP (p : ℕ → Bool) :
    ∀ k : ℕ, (∑ x : Fin k, if p x.1 = true then 1 else 0) = (List.range k).countP p
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc, List.range_succ, List.countP_append]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_ite_eq_countP p k]
    by_cases hk : p k <;> simp [hk]

private theorem orbitCount_eq_orbitCountNat {k : ℕ} (σ : Perm (Fin k)) (f : ℕ → ℕ)
    (hf : ∀ x : Fin k, (σ x).1 = f x.1) :
    orbitCount σ = orbitCountNat f k := by
  rw [orbitCount_def]
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ {x : Fin k // σ.IsCycleMin x} :=
    { toFun := Quotient.lift (fun x ↦ ⟨σ.cycleMin x, σ.isCycleMin_cycleMin x⟩)
        (fun _ _ h ↦ Subtype.ext (σ.cycleMin_eq_cycleMin_iff.mpr h))
      invFun := fun x ↦ Quotient.mk _ x.1
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        Quotient.sound (σ.sameCycle_cycleMin x).symm
      right_inv := fun x ↦ Subtype.ext (Equiv.Perm.cycleMin_eq_self_iff.mpr x.2) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hiff : ∀ x : Fin k, σ.IsCycleMin x ↔ minCycleLoop f x.1 k x.1 = true := by
    intro x
    rw [minCycleLoop_eq_true_iff σ f hf x k x]
    constructor
    · intro hmin
      have hex := exists_iterate_pos_le_eq_self σ x
      let t := Nat.find hex
      obtain ⟨ht1, htk, htx⟩ := Nat.find_spec hex
      refine ⟨t, ht1, htk, htx, fun r hr1 hrt ↦ ?_⟩
      have hne : Nat.iterate σ r x ≠ x := fun hrx ↦
        Nat.find_min hex hrt ⟨hr1, by omega, hrx⟩
      have hle : x ≤ Nat.iterate σ r x :=
        hmin (Nat.iterate σ r x) ⟨(r : ℤ), by rw [zpow_natCast, perm_pow_apply_eq_iterate]⟩
      exact Nat.lt_of_le_of_ne (Fin.le_def.mp hle) (Fin.val_ne_of_ne hne).symm
    · rintro ⟨t, ht1, _, htx, hmin⟩ y hy
      obtain ⟨s, _, rfl⟩ := (sameCycle_iff_exists_lt σ x y).mp hy
      rw [iterate_mod_eq_of_iterate_eq σ x htx s]
      rcases Nat.eq_zero_or_pos (s % t) with hz | hpos
      · rw [hz, Function.iterate_zero_apply]
      · exact Fin.le_def.mpr (le_of_lt (hmin (s % t) hpos (Nat.mod_lt s ht1)))
  have hfilter : Finset.univ.filter σ.IsCycleMin =
      Finset.univ.filter (fun x : Fin k ↦ minCycleLoop f x.1 k x.1 = true) := by
    ext x; simp [hiff]
  rw [hfilter, Finset.card_filter, orbitCountNat]
  exact sum_fin_ite_eq_countP (fun i ↦ minCycleLoop f i k i) k

private theorem gluedPDCode_facePerm_val (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    ((gluedPDCode L R b).facePerm x).1 = gluedFaceNat L R x.1 := by
  let n := L.crossingCount + R.crossingCount
  let i : Fin n := ⟨x.1 / 4, by omega⟩
  let s : Fin 4 := ⟨x.1 % 4, Nat.mod_lt _ (by decide)⟩
  have hx : (gluedPDCode L R b).halfEdge (PDCode.crossingSlotEquiv n (i, s)) = x := by
    rw [gluedPDCode_halfEdge, Perm.coe_one, id_eq, ← slotFin_eq_crossingSlotEquiv]
    ext; rw [slotFin_val]; simp [i, s]; omega
  conv_lhs =>
    rw [PDCode.facePerm_apply, ← hx, PDCode.crossingRotation_crossing, PDCode.crossing_apply,
      gluedPDCode_halfEdge, Perm.coe_one, id_eq, gluedPDCode_edgePair_apply]
  change gluedEdgeNat L R (PDCode.crossingSlotEquiv n (i, s + 1)).1 =
    gluedEdgeNat L R (4 * (x.1 / 4) + (x.1 + 1) % 4)
  congr 1
  rw [PDCode.crossingSlotEquiv_apply_val]
  simp only [Fin.val_add, Fin.val_one, i, s]
  omega

private theorem gluedPDCode_faceCount_eq (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    (gluedPDCode L R b).faceCount =
      orbitCountNat (gluedFaceNat L R) (4 * (L.crossingCount + R.crossingCount)) := by
  rw [PDCode.faceCount_def]
  exact orbitCount_eq_orbitCountNat _ _ (gluedPDCode_facePerm_val L R b)

private theorem gluedPDCode_componentPerm_val (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    ((gluedPDCode L R b).componentPerm x).1 = gluedCompNat L R x.1 := by
  let n := L.crossingCount + R.crossingCount
  let y := (gluedPDCode L R b).edgePair.val x
  let i : Fin n := ⟨y.1 / 4, by omega⟩
  let s : Fin 4 := ⟨y.1 % 4, Nat.mod_lt _ (by decide)⟩
  have hy_eq : (gluedPDCode L R b).halfEdge (PDCode.crossingSlotEquiv n (i, s)) = y := by
    rw [gluedPDCode_halfEdge, Perm.coe_one, id_eq, ← slotFin_eq_crossingSlotEquiv]
    ext; rw [slotFin_val]; simp [i, s]; omega
  rw [PDCode.componentPerm_apply]
  change ((gluedPDCode L R b).crossingTurn y).1 = _
  rw [← hy_eq, PDCode.crossingTurn_crossing, PDCode.crossing_apply, gluedPDCode_halfEdge,
    Perm.coe_one, id_eq, PDCode.crossingSlotEquiv_apply_val, PDCode.oppositeCrossingSlot_apply]
  have hyval : y.1 = gluedEdgeNat L R x.1 := by
    simp only [y, gluedPDCode_edgePair_apply]
    rfl
  rw [gluedCompNat, ← hyval]
  simp only [Fin.val_add, i, s]
  omega

/-- Relaxation step propagating the minimum crossing label across incident arcs. -/
@[expose] def relaxCrossingComp (L R : EndType) (comp : ℕ → ℕ) (i : ℕ) : ℕ :=
  min (comp i)
    (min (min (comp (gluedEdgeNat L R (4 * i) / 4))
              (comp (gluedEdgeNat L R (1 + 4 * i) / 4)))
         (min (comp (gluedEdgeNat L R (2 + 4 * i) / 4))
              (comp (gluedEdgeNat L R (3 + 4 * i) / 4))))

/-- Reference functional iteration for crossing-component minimum propagation. -/
@[expose] def gluedCrossCompStep (L R : EndType) (k i : ℕ) : ℕ :=
  Nat.iterate (relaxCrossingComp L R) k id i

/-- Memoized list-based relaxation propagating minimum crossing labels without `5^k` blowup. -/
@[expose] def relaxCrossingList (L R : EndType) (arr : List ℕ) : List ℕ :=
  (List.range arr.length).map fun i ↦
    min (arr.getD i 0)
      (min (min (arr.getD (gluedEdgeNat L R (4 * i) / 4) 0)
                (arr.getD (gluedEdgeNat L R (1 + 4 * i) / 4) 0))
           (min (arr.getD (gluedEdgeNat L R (2 + 4 * i) / 4) 0)
                (arr.getD (gluedEdgeNat L R (3 + 4 * i) / 4) 0)))

/-- Memoized list encoding minimum crossing representatives after `n` relaxation steps. -/
@[expose] def gluedCrossCompList (L R : EndType) : List ℕ :=
  let n := L.crossingCount + R.crossingCount
  Nat.iterate (relaxCrossingList L R) n (List.range n)

/-- Minimum crossing representative for crossing `i` in `gluedPDCode L R`. -/
@[expose] def gluedCrossComp (L R : EndType) (i : ℕ) : ℕ :=
  (gluedCrossCompList L R).getD i 0

/-- Executable monodromy-orbit count for `gluedPDCode L R`. -/
@[expose] def gluedMonodromyCountNat (L R : EndType) : ℕ :=
  let n := L.crossingCount + R.crossingCount
  (List.range n).countP fun c ↦ decide (gluedCrossComp L R c = c)

private theorem gluedEdgeNat_div4_lt (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    gluedEdgeNat L R x.1 / 4 < L.crossingCount + R.crossingCount :=
  Nat.div_lt_of_lt_mul (gluedEdgeNat_lt L R x)

private theorem relaxCrossingList_length (L R : EndType) (arr : List ℕ) :
    (relaxCrossingList L R arr).length = arr.length := by
  simp [relaxCrossingList]

private theorem iterate_relaxCrossingList_length (L R : EndType) (k n : ℕ) :
    (Nat.iterate (relaxCrossingList L R) k (List.range n)).length = n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', relaxCrossingList_length, ih]

private theorem iterate_relaxCrossingList_getD (L R : EndType) :
    ∀ (k : ℕ) (i : Fin (L.crossingCount + R.crossingCount)),
      (Nat.iterate (relaxCrossingList L R) k
        (List.range (L.crossingCount + R.crossingCount))).getD i.1 0 =
      gluedCrossCompStep L R k i.1
  | 0, i => by simp [gluedCrossCompStep, List.getD_eq_getElem?_getD, i.isLt]
  | k + 1, i => by
    rw [Function.iterate_succ_apply', gluedCrossCompStep, Function.iterate_succ_apply']
    dsimp only [relaxCrossingList, relaxCrossingComp]
    have hlen := iterate_relaxCrossingList_length L R k (L.crossingCount + R.crossingCount)
    have hi : i.1 < (Nat.iterate (relaxCrossingList L R) k
        (List.range (L.crossingCount + R.crossingCount))).length := by
      rw [hlen]; exact i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    have hs (s : Fin 4) := gluedEdgeNat_div4_lt L R ⟨s.1 + 4 * i.1, by omega⟩
    let step := iterate_relaxCrossingList_getD L R k
    have ih0 := step i
    have ih1 := step ⟨gluedEdgeNat L R (4 * i.1) / 4, by simpa using hs 0⟩
    have ih2 := step ⟨gluedEdgeNat L R (1 + 4 * i.1) / 4, hs 1⟩
    have ih3 := step ⟨gluedEdgeNat L R (2 + 4 * i.1) / 4, hs 2⟩
    have ih4 := step ⟨gluedEdgeNat L R (3 + 4 * i.1) / 4, hs 3⟩
    dsimp only [gluedCrossCompStep] at ih0 ih1 ih2 ih3 ih4
    rw [ih0, ih1, ih2, ih3, ih4]

private theorem gluedCrossComp_eq_step (L R : EndType)
    (i : Fin (L.crossingCount + R.crossingCount)) :
    gluedCrossComp L R i.1 =
      gluedCrossCompStep L R (L.crossingCount + R.crossingCount) i.1 :=
  iterate_relaxCrossingList_getD L R (L.crossingCount + R.crossingCount) i

private theorem gluedCrossComp_lt (L R : EndType)
    (i : Fin (L.crossingCount + R.crossingCount)) :
    gluedCrossComp L R i.1 < L.crossingCount + R.crossingCount := by
  cases L <;> cases R <;> revert i <;> decide

private theorem gluedCrossComp_idemp (L R : EndType)
    (i : Fin (L.crossingCount + R.crossingCount)) :
    gluedCrossComp L R (gluedCrossComp L R i.1) = gluedCrossComp L R i.1 := by
  cases L <;> cases R <;> revert i <;> decide

private theorem gluedCrossComp_edge (L R : EndType)
    (i : Fin (L.crossingCount + R.crossingCount)) (s : Fin 4) :
    gluedCrossComp L R (gluedEdgeNat L R (s.1 + 4 * i.1) / 4) = gluedCrossComp L R i.1 := by
  cases L <;> cases R <;> revert i s <;> decide

private theorem gluedCrossCompStep_lt (L R : EndType) (k : ℕ)
    (i : Fin (L.crossingCount + R.crossingCount)) :
    gluedCrossCompStep L R k i.1 < L.crossingCount + R.crossingCount := by
  induction k generalizing i with
  | zero => exact i.isLt
  | succ k ih =>
    rw [gluedCrossCompStep, Function.iterate_succ_apply']
    change relaxCrossingComp L R (gluedCrossCompStep L R k) i.1 < _
    have hs (s : Fin 4) := ih ⟨_, gluedEdgeNat_div4_lt L R ⟨s.1 + 4 * i.1, by omega⟩⟩
    have h0 := ih i
    have h1 := ih ⟨gluedEdgeNat L R (4 * i.1) / 4,
      gluedEdgeNat_div4_lt L R ⟨4 * i.1, by omega⟩⟩
    have h2 := hs 1; have h3 := hs 2; have h4 := hs 3
    simp only [relaxCrossingComp]; omega

private theorem quotient_slotFin_eq_zero (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool)
    (i : Fin (L.crossingCount + R.crossingCount)) :
    ∀ s : Fin 4,
      (Quotient.mk (MulAction.orbitRel (gluedPDCode L R b).toPermutationTriple.monodromyGroup
        (Fin (4 * (L.crossingCount + R.crossingCount)))) (slotFin _ (i, s))) =
      Quotient.mk _ (slotFin _ (i, 0)) := by
  let t := (gluedPDCode L R b).toPermutationTriple
  have hstep : ∀ (u : Fin 4),
      (Quotient.mk (MulAction.orbitRel t.monodromyGroup
        (Fin (4 * (L.crossingCount + R.crossingCount)))) (slotFin _ (i, u + 1))) =
      Quotient.mk _ (slotFin _ (i, u)) := by
    intro u
    have hrot : t.σ0 (slotFin _ (i, u)) = slotFin _ (i, u + 1) := by
      rw [PDCode.toPermutationTriple_σ0, ← gluedPDCode_crossing L R b i u, PDCode.crossing_apply,
        PDCode.crossingRotation_crossing, gluedPDCode_crossing]
    rw [← hrot]
    exact Quotient.sound ⟨⟨t.σ0, t.σ0_mem_monodromyGroup⟩, rfl⟩
  intro s
  have hall : ∀ (k : ℕ) (hk : k < 4),
      (Quotient.mk (MulAction.orbitRel t.monodromyGroup
        (Fin (4 * (L.crossingCount + R.crossingCount)))) (slotFin _ (i, ⟨k, hk⟩))) =
      Quotient.mk _ (slotFin _ (i, 0)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk4 : k < 4 := by omega
      have hsucc : (⟨k, hk4⟩ : Fin 4) + 1 = ⟨k + 1, hk⟩ := by
        ext; simp only [Fin.val_add, Fin.val_one]; omega
      rw [← hsucc, hstep, ih hk4]
  exact hall s.1 s.isLt

private theorem gluedCrossCompStep_orbit (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    ∀ (k : ℕ) (i : Fin (L.crossingCount + R.crossingCount)),
      (Quotient.mk (MulAction.orbitRel (gluedPDCode L R b).toPermutationTriple.monodromyGroup
        (Fin (4 * (L.crossingCount + R.crossingCount))))
        (slotFin _ (⟨gluedCrossCompStep L R k i.1, gluedCrossCompStep_lt L R k i⟩, 0))) =
      Quotient.mk _ (slotFin _ (i, 0)) := by
  let t := (gluedPDCode L R b).toPermutationTriple
  have hedge : ∀ (i : Fin (L.crossingCount + R.crossingCount)) (s : Fin 4),
      (Quotient.mk (MulAction.orbitRel t.monodromyGroup
        (Fin (4 * (L.crossingCount + R.crossingCount))))
        (slotFin _ (⟨gluedEdgeNat L R (s.1 + 4 * i.1) / 4,
          gluedEdgeNat_div4_lt L R ⟨s.1 + 4 * i.1, by omega⟩⟩, 0))) =
        Quotient.mk _ (slotFin _ (i, 0)) := by
    intro i s
    let x : Fin (4 * (L.crossingCount + R.crossingCount)) := ⟨s.1 + 4 * i.1, by omega⟩
    let y : Fin (4 * (L.crossingCount + R.crossingCount)) := t.σ1 (slotFin _ (i, s))
    have hyval : y.1 = gluedEdgeNat L R (s.1 + 4 * i.1) := by
      simp only [y, t, PDCode.toPermutationTriple_σ1, gluedPDCode_edgePair_apply]
      rfl
    have hy_slot : y = slotFin _ (⟨gluedEdgeNat L R (s.1 + 4 * i.1) / 4,
        gluedEdgeNat_div4_lt L R x⟩, ⟨y.1 % 4, Nat.mod_lt _ (by decide)⟩) := by
      ext; rw [slotFin_val]; simp [hyval]; omega
    have hq1 : Quotient.mk (MulAction.orbitRel t.monodromyGroup
        (Fin (4 * (L.crossingCount + R.crossingCount)))) y =
        Quotient.mk _ (slotFin _ (i, s)) :=
      Quotient.sound ⟨⟨t.σ1, t.σ1_mem_monodromyGroup⟩, rfl⟩
    rw [← quotient_slotFin_eq_zero L R b _ ⟨y.1 % 4, Nat.mod_lt _ (by decide)⟩, ← hy_slot,
      hq1, quotient_slotFin_eq_zero]
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    let n := L.crossingCount + R.crossingCount
    let c := gluedCrossCompStep L R k
    have hs (s : Fin 4) : gluedEdgeNat L R (s.1 + 4 * i.1) / 4 < n :=
      gluedEdgeNat_div4_lt L R ⟨s.1 + 4 * i.1, by omega⟩
    let j0 : Fin n := ⟨gluedEdgeNat L R (4 * i.1) / 4, by simpa using hs 0⟩
    let j1 : Fin n := ⟨gluedEdgeNat L R (1 + 4 * i.1) / 4, hs 1⟩
    let j2 : Fin n := ⟨gluedEdgeNat L R (2 + 4 * i.1) / 4, hs 2⟩
    let j3 : Fin n := ⟨gluedEdgeNat L R (3 + 4 * i.1) / 4, hs 3⟩
    have hval : gluedCrossCompStep L R (k + 1) i.1 =
        min (c i.1) (min (min (c j0.1) (c j1.1)) (min (c j2.1) (c j3.1))) := by
      rw [gluedCrossCompStep, Function.iterate_succ_apply']
      rfl
    have hcases :
        gluedCrossCompStep L R (k + 1) i.1 = c i.1 ∨
        gluedCrossCompStep L R (k + 1) i.1 = c j0.1 ∨
        gluedCrossCompStep L R (k + 1) i.1 = c j1.1 ∨
        gluedCrossCompStep L R (k + 1) i.1 = c j2.1 ∨
        gluedCrossCompStep L R (k + 1) i.1 = c j3.1 := by
      rw [hval]; omega
    have hstep : ∀ s : Fin 4,
        gluedCrossCompStep L R (k + 1) i.1 =
          c (gluedEdgeNat L R (s.1 + 4 * i.1) / 4) →
        Quotient.mk (MulAction.orbitRel t.monodromyGroup (Fin (4 * n)))
          (slotFin _ (⟨gluedCrossCompStep L R (k + 1) i.1,
            gluedCrossCompStep_lt L R (k + 1) i⟩, 0)) =
        Quotient.mk _ (slotFin _ (i, 0)) := by
      intro s hs'
      have hfin : (⟨gluedCrossCompStep L R (k + 1) i.1,
          gluedCrossCompStep_lt L R (k + 1) i⟩ : Fin n) =
          ⟨c (gluedEdgeNat L R (s.1 + 4 * i.1) / 4),
            gluedCrossCompStep_lt L R k ⟨_, hs s⟩⟩ := Fin.ext hs'
      rw [hfin, ih ⟨_, hs s⟩]
      exact hedge i s
    rcases hcases with h | h | h | h | h
    · have hfin : (⟨gluedCrossCompStep L R (k + 1) i.1,
          gluedCrossCompStep_lt L R (k + 1) i⟩ : Fin n) =
          ⟨c i.1, gluedCrossCompStep_lt L R k i⟩ := Fin.ext h
      rw [hfin]; exact ih i
    · exact hstep 0 (by simpa using h)
    · exact hstep 1 h
    · exact hstep 2 h
    · exact hstep 3 h

private theorem card_monodromyOrbit_eq_gluedMonodromyCountNat (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    Nat.card (gluedPDCode L R b).toPermutationTriple.MonodromyOrbit =
      gluedMonodromyCountNat L R := by
  let n := L.crossingCount + R.crossingCount
  let t := (gluedPDCode L R b).toPermutationTriple
  let S := {c : Fin n // gluedCrossComp L R c.1 = c.1}
  let toRep : Fin (4 * n) → S := fun x ↦
    let i : Fin n := ⟨x.1 / 4, by omega⟩
    ⟨⟨gluedCrossComp L R i.1, gluedCrossComp_lt L R i⟩, gluedCrossComp_idemp L R i⟩
  have h0 : ∀ x, toRep (t.σ0 x) = toRep x := by
    intro x
    apply Subtype.ext; apply Fin.ext
    dsimp only [toRep]
    have hx0 : (t.σ0 x).1 / 4 = x.1 / 4 := by
      let i : Fin n := ⟨x.1 / 4, by omega⟩
      let s : Fin 4 := ⟨x.1 % 4, Nat.mod_lt _ (by decide)⟩
      have hx' : (gluedPDCode L R b).halfEdge (PDCode.crossingSlotEquiv n (i, s)) = x := by
        rw [gluedPDCode_halfEdge, Perm.coe_one, id_eq, ← slotFin_eq_crossingSlotEquiv]
        ext; rw [slotFin_val]; simp [i, s]; omega
      have hsig : (t.σ0 x).1 = (s + 1).1 + 4 * i.1 := by
        rw [PDCode.toPermutationTriple_σ0, ← hx', PDCode.crossingRotation_crossing,
          PDCode.crossing_apply, gluedPDCode_halfEdge, Perm.coe_one, id_eq,
          PDCode.crossingSlotEquiv_apply_val]
      have hxorig : x.1 = s.1 + 4 * i.1 := by dsimp only [i, s]; omega
      have hs1 : (s + 1).1 < 4 := (s + 1).isLt
      have hs0 : s.1 < 4 := s.isLt
      rw [hsig, hxorig]; omega
    rw [hx0]
  have h1 : ∀ x, toRep (t.σ1 x) = toRep x := by
    intro x
    apply Subtype.ext; apply Fin.ext
    dsimp only [toRep]
    let i : Fin n := ⟨x.1 / 4, by omega⟩
    let s : Fin 4 := ⟨x.1 % 4, Nat.mod_lt _ (by decide)⟩
    have hx1 : (t.σ1 x).1 = gluedEdgeNat L R (s.1 + 4 * i.1) := by
      rw [PDCode.toPermutationTriple_σ1, gluedPDCode_edgePair_apply]
      have hxval : x.1 = s.1 + 4 * i.1 := by dsimp [i, s]; omega
      change gluedEdgeNat L R x.1 = _
      rw [hxval]
    rw [hx1]
    exact gluedCrossComp_edge L R i s
  let f : t.MonodromyOrbit → S :=
    Quotient.lift toRep (fun x y ⟨⟨g, hg⟩, hxy⟩ ↦ by
      rw [← hxy]; exact PermutationTriple.apply_eq_of_mem_monodromyGroup t h0 h1 hg y)
  have hf_bij : Function.Bijective f := by
    have horb : ∀ z : Fin (4 * n),
        Quotient.mk (MulAction.orbitRel t.monodromyGroup (Fin (4 * n))) z =
          Quotient.mk _ (slotFin n ((toRep z).1, 0)) := by
      intro z
      let i : Fin n := ⟨z.1 / 4, by omega⟩
      let s : Fin 4 := ⟨z.1 % 4, Nat.mod_lt _ (by decide)⟩
      have hzs : z = slotFin n (i, s) := by ext; rw [slotFin_val]; simp [i, s]; omega
      have hstep_eq : (toRep z).1 =
          ⟨gluedCrossCompStep L R n i.1, gluedCrossCompStep_lt L R n i⟩ :=
        Fin.ext (gluedCrossComp_eq_step L R i)
      conv_lhs =>
        rw [hzs, quotient_slotFin_eq_zero, ← gluedCrossCompStep_orbit L R b n i, ← hstep_eq]
    refine ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
      have hrep : toRep x = toRep y := hxy
      rw [horb x, horb y, hrep]
    · refine ⟨Quotient.mk _ (slotFin n (c.1, 0)), ?_⟩
      apply Subtype.ext; apply Fin.ext
      change gluedCrossComp L R ((slotFin n (c.1, 0)).1 / 4) = c.1.1
      have hdiv : (slotFin n (c.1, 0)).1 / 4 = c.1.1 := by
        rw [slotFin_val, Fin.val_zero, zero_add]; omega
      rw [hdiv]
      exact c.2
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hfilter : Finset.univ.filter (fun c : Fin n ↦ gluedCrossComp L R c.1 = c.1) =
      Finset.univ.filter (fun c : Fin n ↦ decide (gluedCrossComp L R c.1 = c.1) = true) := by
    ext c; simp
  rw [hfilter, Finset.card_filter, gluedMonodromyCountNat]
  exact sum_fin_ite_eq_countP (fun c ↦ decide (gluedCrossComp L R c = c)) n

/-- Every glued six-blade diagram `gluedPDCode L R b` is spherically planar (`IsPlanar`). -/
theorem isPlanar_gluedPDCode (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    (gluedPDCode L R b).IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq, gluedPDCode_faceCount_eq,
    card_monodromyOrbit_eq_gluedMonodromyCountNat]
  cases L <;> cases R <;> decide

/-- Executable count of link components of `gluedPDCode L R b`. -/
@[expose] def gluedComponentCount (L R : EndType) : ℕ :=
  orbitCountNat (gluedCompNat L R) (4 * (L.crossingCount + R.crossingCount)) / 2 +
    gluedCrossinglessCount L R

theorem gluedPDCode_componentCount_eq (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    (gluedPDCode L R b).componentCount = gluedComponentCount L R := by
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_def,
    orbitCount_eq_orbitCountNat _ _ (gluedPDCode_componentPerm_val L R b),
    gluedPDCode_crossinglessComponentCount, gluedComponentCount]

theorem gluedComponentCount_ge_two_iff_hasCommonColumn (L R : EndType) :
    1 < gluedComponentCount L R ↔ HasCommonColumn L R := by
  cases L <;> cases R <;> decide

theorem gluedComponentCount_pos (L R : EndType) : 0 < gluedComponentCount L R := by
  cases L <;> cases R <;> decide

/-- A tied six-blade diagram is **Type I** if its crossing shadow splits into more than one
separated closed component (`1 < componentCount`). -/
def IsTypeI (L R : EndType) : Prop :=
  1 < (gluedPDCode L R (fun _ ↦ false)).componentCount

/-- A tied six-blade diagram is **Type II** if its crossing shadow consists of a single
connected link component (`componentCount = 1`). -/
def IsTypeII (L R : EndType) : Prop :=
  (gluedPDCode L R (fun _ ↦ false)).componentCount = 1

theorem isTypeI_def (L R : EndType) :
    IsTypeI L R ↔ 1 < (gluedPDCode L R (fun _ ↦ false)).componentCount := Iff.rfl

theorem isTypeII_def (L R : EndType) :
    IsTypeII L R ↔ (gluedPDCode L R (fun _ ↦ false)).componentCount = 1 := Iff.rfl

@[simp] theorem isTypeI_iff_hasCommonColumn (L R : EndType) :
    IsTypeI L R ↔ HasCommonColumn L R := by
  rw [isTypeI_def, gluedPDCode_componentCount_eq, gluedComponentCount_ge_two_iff_hasCommonColumn]

@[simp] theorem isTypeII_iff_not_isTypeI (L R : EndType) :
    IsTypeII L R ↔ ¬ IsTypeI L R := by
  rw [isTypeII_def, isTypeI_def, gluedPDCode_componentCount_eq]
  have hpos := gluedComponentCount_pos L R
  omega

theorem isTypeII_iff_not_hasCommonColumn (L R : EndType) :
    IsTypeII L R ↔ ¬ HasCommonColumn L R := by
  rw [isTypeII_iff_not_isTypeI, isTypeI_iff_hasCommonColumn]

instance instDecidableIsTypeI (L R : EndType) : Decidable (IsTypeI L R) :=
  decidable_of_iff _ (isTypeI_iff_hasCommonColumn L R).symm

instance instDecidableIsTypeII (L R : EndType) : Decidable (IsTypeII L R) :=
  decidable_of_iff _ (isTypeII_iff_not_hasCommonColumn L R).symm

theorem gluedPDCode_componentCount_of_isTypeII {L R : EndType} (h : IsTypeII L R)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    (gluedPDCode L R b).componentCount = 1 := by
  rw [isTypeII_def, gluedPDCode_componentCount_eq] at h
  rw [gluedPDCode_componentCount_eq]
  exact h

end Papers.arxiv_2409_02932
