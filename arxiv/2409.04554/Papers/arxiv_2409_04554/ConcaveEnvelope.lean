module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04554.Formulations

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concave Envelope Characterization and Best LP Relaxation Bound

Optimal-value MIP invariance across the concave extension family `KSet`, binary hypercube
enumerations, the convex-combination linear programming characterization of the tightest concave
extension `tightV` over `{0, 1}^V`, and optimality of `tightV` among continuous LP relaxations in
`KSet` for `arXiv:2409.04554v2` under standard Lean axioms. All declarations reside in
`namespace Papers.arxiv_2409_04554`.

## Main declarations

- `FRLPInstance.aggValIPOptVal_eq_of_mem_KSet`, `CyclicFRLPInstance.aggValIPOptVal_eq_of_mem_KSet`:
  invariance of the integer optimal value when replacing `aggV q` by any `v q ∈ KSet (aggV q)`.
- `binaryCubeEquivBoolFun`, `binaryCubeEquivFin`, `instFintypeBinaryCube`: canonical Boolean
  coordinate bijection, `Fin (2 ^ |V|)` enumeration, and `Fintype` instance on `binaryCube V`.
- `tightV_mem_KSet`, `tightV_le_of_mem_KSet`, `tightV_eq_sSup_convexComb`,
  `tightV_attained_convexComb`, `tightV_eq_sSup_fin`, `tightV_attained_fin`: membership in `KSet`,
  pointwise minimality on `unitBox V`, and attained convex-combination LP representation of
  `tightV` (together with `FRLPInstance` and `CyclicFRLPInstance` specializations).
- `CyclicFRLPInstance.tightLPOptVal_le_of_mem_KSet`, `FRLPInstance.tightLPOptVal_le_of_mem_KSet`:
  `tightV` yields the tightest LP relaxation upper bound over `lpFeasible` among all families in
  `KSet`.

## Source correspondence

Formalizes the concave-envelope results of `main.tex`
(`arXiv:2409.04554v2`), Section 3:

- Equation (9):
  `FRLPInstance.aggValIPOptVal_eq_of_mem_KSet`,
  `CyclicFRLPInstance.aggValIPOptVal_eq_of_mem_KSet`.
- Equation (10) and Lemma 8:
  `binaryCubeEquivBoolFun`, `binaryCubeEquivFin`, `tightV_mem_KSet`, `tightV_le_of_mem_KSet`,
  `tightV_eq_sSup_convexComb`, `tightV_attained_convexComb`, `tightV_eq_sSup_fin`,
  `tightV_attained_fin`, `FRLPInstance.tightV_mem_KSet`, `CyclicFRLPInstance.tightV_mem_KSet`,
  `FRLPInstance.tightV_eq_sSup_fin`, `FRLPInstance.tightV_attained_fin`,
  `CyclicFRLPInstance.tightV_eq_sSup_fin`, `CyclicFRLPInstance.tightV_attained_fin`.
- Best LP relaxation bound over `K_q` (`main.tex` lines 745–750):
  `CyclicFRLPInstance.tightLPOptVal_le_of_mem_KSet`,
  `FRLPInstance.tightLPOptVal_le_of_mem_KSet`.
-/

public section

namespace Papers.arxiv_2409_04554

/-! ### Optimal-value invariance across `KSet` -/

section TightValueFunction

/-- Replacing each demand value function `inst.aggV q` by any `v q ∈ KSet (inst.aggV q)` leaves
the mixed-integer optimal value unchanged. -/
theorem FRLPInstance.aggValIPOptVal_eq_of_mem_KSet {V Q : Type*} [Fintype Q]
    (inst : FRLPInstance V Q) {v : Q → (V → ℝ) → ℝ}
    (hv : ∀ q : Q, v q ∈ KSet (inst.aggV q)) :
    sSup ((fun x ↦ ∑ q : Q, v q x) '' inst.feasiblePlacements) = inst.aggValIPOptVal := by
  rw [FRLPInstance.aggValIPOptVal_def]; congr 1
  exact Set.image_congr fun x hx ↦ Finset.sum_congr rfl fun q _ ↦
    (mem_KSet_iff.mp (hv q)).2 x (FRLPInstance.mem_feasiblePlacements_iff.mp hx).2

/-- Cyclic counterpart: replacing each `cinst.aggV q` by any `v q ∈ KSet (cinst.aggV q)` leaves
the mixed-integer optimal value unchanged. -/
theorem CyclicFRLPInstance.aggValIPOptVal_eq_of_mem_KSet {V Q : Type*} [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) {v : Q → (V → ℝ) → ℝ}
    (hv : ∀ q : Q, v q ∈ KSet (cinst.aggV q)) :
    sSup ((fun x ↦ ∑ q : Q, v q x) '' cinst.feasiblePlacements) = cinst.aggValIPOptVal := by
  rw [CyclicFRLPInstance.aggValIPOptVal_def]; congr 1
  exact Set.image_congr fun x hx ↦ Finset.sum_congr rfl fun q _ ↦
    (mem_KSet_iff.mp (hv q)).2 x (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2

/-! ### Binary hypercube enumerations -/

/-- Canonical bijection `(V → Bool) ≃ binaryCube V` mapping `b ↦ (fun j ↦ if b j then 1 else 0)`.
-/
noncomputable def binaryCubeEquivBoolFun (V : Type*) : (V → Bool) ≃ binaryCube V where
  toFun b :=
    ⟨fun j ↦ if b j then 1 else 0, mem_binaryCube_iff.mpr fun j ↦ by cases b j <;> simp⟩
  invFun x j := by classical exact decide (x.1 j = 1)
  left_inv b := by
    classical
    funext j
    by_cases h : b j = true <;> simp [h]
  right_inv x := by
    classical
    exact Subtype.ext
      (funext fun j ↦ by rcases mem_binaryCube_iff.mp x.2 j with h | h <;> simp [h])

/-- Coordinate evaluation of `binaryCubeEquivBoolFun V`. -/
@[simp]
lemma binaryCubeEquivBoolFun_apply_val {V : Type*} (b : V → Bool) (j : V) :
    (binaryCubeEquivBoolFun V b).1 j = if b j then 1 else 0 := by
  rfl

/-- Finite enumeration of `binaryCube V` by `Fin (2 ^ Fintype.card V)`. -/
noncomputable def binaryCubeEquivFin (V : Type*) [Fintype V] :
    Fin (2 ^ Fintype.card V) ≃ binaryCube V := by
  classical
  exact (Fintype.equivFinOfCardEq
    (by simp : Fintype.card (V → Bool) = 2 ^ Fintype.card V)).symm.trans
    (binaryCubeEquivBoolFun V)

/-- Finite type structure on `binaryCube V` for finite `V`. -/
noncomputable instance instFintypeBinaryCube {V : Type*} [Fintype V] : Fintype (binaryCube V) := by
  classical
  exact Fintype.ofEquiv (V → Bool) (binaryCubeEquivBoolFun V)

/-! ### Convex-combination LP characterization of `tightV` -/

private lemma convex_unitBox (V : Type*) : Convex ℝ (unitBox V) := by
  intro x hx y hy a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hxj := mem_unitBox_iff.mp hx j
  have hyj := mem_unitBox_iff.mp hy j
  refine ⟨add_nonneg (mul_nonneg ha hxj.1) (mul_nonneg hb hyj.1), ?_⟩
  calc a * x j + b * y j ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hxj.2 ha) (mul_le_mul_of_nonneg_left hyj.2 hb)
    _ = 1 := by linarith

private lemma exists_convexComb_binaryCube {V : Type*} [Fintype V] {x : V → ℝ}
    (hx : x ∈ unitBox V) :
    ∃ α : binaryCube V → ℝ,
      (∀ b, 0 ≤ α b) ∧ ∑ b : binaryCube V, α b = 1 ∧ ∑ b : binaryCube V, α b • b.1 = x := by
  classical
  let w : (V → Bool) → ℝ := fun f ↦ ∏ j : V, if f j then x j else 1 - x j
  have hw_nn : ∀ f, 0 ≤ w f := fun f ↦ Finset.prod_nonneg fun j _ ↦ by
    have hxj := mem_unitBox_iff.mp hx j; cases f j <;> simp <;> linarith
  have hpi : Fintype.piFinset (fun _ : V ↦ (Finset.univ : Finset Bool)) = Finset.univ := by
    ext; simp
  have hw_sum : ∑ f : V → Bool, w f = 1 := by
    have hprod := Finset.prod_univ_sum (t := fun _ : V ↦ (Finset.univ : Finset Bool))
      (f := fun j b ↦ if b then x j else 1 - x j)
    rw [hpi] at hprod; rw [← hprod]; exact Finset.prod_eq_one fun j _ ↦ by simp
  have hw_coord : ∀ j : V, ∑ f : V → Bool, w f * (if f j then (1 : ℝ) else 0) = x j := fun j₀ ↦ by
    have hprod := Finset.prod_univ_sum (t := fun _ : V ↦ (Finset.univ : Finset Bool))
      (f := fun j b ↦ if j = j₀ then (if b then x j else 0) else (if b then x j else 1 - x j))
    rw [hpi] at hprod
    have hterm : ∀ f : V → Bool, w f * (if f j₀ then (1 : ℝ) else 0) =
        ∏ j : V, if j = j₀ then (if f j then x j else 0) else (if f j then x j else 1 - x j) := by
      intro f; dsimp only [w]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have her : ∏ j ∈ Finset.univ.erase j₀, (if f j then x j else 1 - x j) =
          ∏ j ∈ Finset.univ.erase j₀,
            if j = j₀ then (if f j then x j else 0) else (if f j then x j else 1 - x j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [her]; cases f j₀ <;> simp
    calc ∑ f : V → Bool, w f * (if f j₀ then (1 : ℝ) else 0)
        = ∏ j : V, ∑ b : Bool,
            if j = j₀ then (if b then x j else 0) else (if b then x j else 1 - x j) :=
          (Finset.sum_congr rfl fun f _ ↦ hterm f).trans hprod.symm
      _ = x j₀ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
          have h1 : (∑ b : Bool, if j₀ = j₀ then (if b then x j₀ else 0)
              else (if b then x j₀ else 1 - x j₀)) = x j₀ := by simp
          have h2 : ∏ j ∈ Finset.univ.erase j₀, ∑ b : Bool,
              (if j = j₀ then (if b then x j else 0) else (if b then x j else 1 - x j)) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
          rw [h1, h2, mul_one]
  let e := binaryCubeEquivBoolFun V
  refine ⟨fun b ↦ w (e.symm b), fun _ ↦ hw_nn _, (Equiv.sum_comp e.symm w).trans hw_sum, ?_⟩
  ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hval : ∀ b : binaryCube V,
      w (e.symm b) * b.1 j = w (e.symm b) * (if e.symm b j then (1 : ℝ) else 0) := fun b ↦ by
    have hb : (e (e.symm b)).1 j = b.1 j :=
      congrFun (congrArg Subtype.val (e.apply_symm_apply b)) j
    rw [← hb]; rfl
  exact (Finset.sum_congr rfl fun b _ ↦ hval b).trans
    ((Equiv.sum_comp e.symm fun f : V → Bool ↦ w f * (if f j then 1 else 0)).trans (hw_coord j))

private def convexWeightSet {V : Type*} [Fintype V] (x : V → ℝ) : Set (binaryCube V → ℝ) :=
  {α | (∀ b, 0 ≤ α b) ∧ ∑ b : binaryCube V, α b = 1 ∧ ∑ b : binaryCube V, α b • b.1 = x}

private lemma isCompact_convexWeightSet {V : Type*} [Fintype V] (x : V → ℝ) :
    IsCompact (convexWeightSet x) := by
  have hsub : convexWeightSet x ⊆ Set.pi Set.univ fun _ : binaryCube V ↦ Set.Icc (0 : ℝ) 1 :=
    fun α hα b _ ↦ ⟨hα.1 b, (Finset.single_le_sum (fun b' _ ↦ hα.1 b') (Finset.mem_univ b)).trans
      hα.2.1.le⟩
  have hc1 : IsClosed {α : binaryCube V → ℝ | ∀ b, 0 ≤ α b} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_le continuous_const (continuous_apply b)
  have hc2 : IsClosed {α : binaryCube V → ℝ | ∑ b : binaryCube V, α b = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc3 : IsClosed {α : binaryCube V → ℝ | ∑ b : binaryCube V, α b • b.1 = x} :=
    isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (hc1.inter (hc2.inter hc3))
    hsub

private lemma convexWeightSet_singleton_of_mem_binaryCube {V : Type*} [Fintype V]
    {b₀ : binaryCube V} {α : binaryCube V → ℝ} (hα : α ∈ convexWeightSet b₀.1) :
    ∀ b : binaryCube V, b ≠ b₀ → α b = 0 := by
  intro b hne
  have hex : ∃ j : V, b.1 j ≠ b₀.1 j := by
    by_contra hall; push Not at hall; exact hne (Subtype.ext (funext hall))
  obtain ⟨j, hj⟩ := hex
  have hcoord : ∑ b' : binaryCube V, α b' * b'.1 j = b₀.1 j := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hα.2.2 j
  rcases mem_binaryCube_iff.mp b₀.2 j with h0 | h1
  · have hb1 : b.1 j = 1 := (mem_binaryCube_iff.mp b.2 j).resolve_left (h0 ▸ hj)
    have hnn : ∀ b' ∈ (Finset.univ : Finset (binaryCube V)), 0 ≤ α b' * b'.1 j :=
      fun b' _ ↦ mul_nonneg (hα.1 b') (binaryCube_subset_unitBox V b'.2 j).1
    have hle : α b * b.1 j ≤ 0 :=
      (Finset.single_le_sum hnn (Finset.mem_univ b)).trans_eq (hcoord.trans h0)
    rw [hb1, mul_one] at hle; exact le_antisymm hle (hα.1 b)
  · have hb0 : b.1 j = 0 := (mem_binaryCube_iff.mp b.2 j).resolve_right (h1 ▸ hj)
    have hdiff : ∑ b' : binaryCube V, α b' * (1 - b'.1 j) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hα.2.1, hcoord, h1, sub_self]
    have hnn : ∀ b' ∈ (Finset.univ : Finset (binaryCube V)), 0 ≤ α b' * (1 - b'.1 j) :=
      fun b' _ ↦ mul_nonneg (hα.1 b') (sub_nonneg.mpr (binaryCube_subset_unitBox V b'.2 j).2)
    have hle : α b * (1 - b.1 j) ≤ 0 :=
      (Finset.single_le_sum hnn (Finset.mem_univ b)).trans_eq hdiff
    rw [hb0, sub_zero, mul_one] at hle; exact le_antisymm hle (hα.1 b)

private noncomputable def lpTight {V : Type*} [Fintype V] (v₀ : (V → ℝ) → ℝ) (x : V → ℝ) : ℝ :=
  sSup ((fun α : binaryCube V → ℝ ↦ ∑ b : binaryCube V, α b * v₀ b.1) '' convexWeightSet x)

private lemma lpTight_attained {V : Type*} [Fintype V] (v₀ : (V → ℝ) → ℝ) {x : V → ℝ}
    (hx : x ∈ unitBox V) :
    ∃ α ∈ convexWeightSet x, ∑ b : binaryCube V, α b * v₀ b.1 = lpTight v₀ x := by
  have hne : (convexWeightSet x).Nonempty := exists_convexComb_binaryCube hx
  have hcont : ContinuousOn (fun α : binaryCube V → ℝ ↦ ∑ b : binaryCube V, α b * v₀ b.1)
      (convexWeightSet x) := Continuous.continuousOn (by fun_prop)
  obtain ⟨α, hα, hmax⟩ := (isCompact_convexWeightSet x).exists_isMaxOn hne hcont
  refine ⟨α, hα, ?_⟩
  rw [lpTight]
  refine le_antisymm ?_ (csSup_le (hne.image _) ?_)
  · refine le_csSup ⟨∑ b : binaryCube V, α b * v₀ b.1, ?_⟩ ⟨α, hα, rfl⟩
    rintro _ ⟨β, hβ, rfl⟩; exact hmax hβ
  · rintro _ ⟨β, hβ, rfl⟩; exact hmax hβ

private lemma lpTight_mem_KSet {V : Type*} [Fintype V] (v₀ : (V → ℝ) → ℝ) :
    lpTight v₀ ∈ KSet v₀ := by
  classical
  refine mem_KSet_iff.mpr ⟨⟨convex_unitBox V, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨αx, hαx, hvalx⟩ := lpTight_attained v₀ hx
    obtain ⟨αy, hαy, hvaly⟩ := lpTight_attained v₀ hy
    let α : binaryCube V → ℝ := a • αx + b • αy
    have hα_mem : α ∈ convexWeightSet (a • x + b • y) := by
      refine ⟨fun u ↦ ?_, ?_, ?_⟩
      · simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hαx.1 u)) (mul_nonneg hb (hαy.1 u))
      · calc ∑ u : binaryCube V, α u
            = a * ∑ u : binaryCube V, αx u + b * ∑ u : binaryCube V, αy u := by
              simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                Finset.mul_sum]
          _ = 1 := by rw [hαx.2.1, hαy.2.1]; linarith
      · calc ∑ u : binaryCube V, α u • u.1
            = a • (∑ u : binaryCube V, αx u • u.1) + b • (∑ u : binaryCube V, αy u • u.1) := by
              ext j
              simp only [α, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.mul_sum]
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring
          _ = a • x + b • y := by rw [hαx.2.2, hαy.2.2]
    have hcomp := (isCompact_convexWeightSet (a • x + b • y)).image
      (by fun_prop : Continuous fun β : binaryCube V → ℝ ↦ ∑ u : binaryCube V, β u * v₀ u.1)
    have hle : ∑ u : binaryCube V, α u * v₀ u.1 ≤ lpTight v₀ (a • x + b • y) :=
      le_csSup hcomp.bddAbove ⟨α, hα_mem, rfl⟩
    have hlin : a • lpTight v₀ x + b • lpTight v₀ y = ∑ u : binaryCube V, α u * v₀ u.1 := by
      simp only [smul_eq_mul, ← hvalx, ← hvaly, α, Pi.add_apply, Pi.smul_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    exact hlin.le.trans hle
  · obtain ⟨α, hα, hval⟩ := lpTight_attained v₀ (binaryCube_subset_unitBox V hx)
    let b₀ : binaryCube V := ⟨x, hx⟩
    have hzero := convexWeightSet_singleton_of_mem_binaryCube (b₀ := b₀) hα
    have hα1 : α b₀ = 1 := by
      have h := hα.2.1
      rwa [Finset.sum_eq_single b₀ (fun b _ hb ↦ hzero b hb)
        (fun hmem ↦ absurd (Finset.mem_univ b₀) hmem)] at h
    rw [← hval, Finset.sum_eq_single b₀ (fun b _ hb ↦ by rw [hzero b hb, zero_mul])
      (fun hmem ↦ absurd (Finset.mem_univ b₀) hmem), hα1, one_mul]

private lemma lpTight_le_of_mem_KSet {V : Type*} [Fintype V] {v₀ v : (V → ℝ) → ℝ}
    (hv : v ∈ KSet v₀) {x : V → ℝ} (hx : x ∈ unitBox V) : lpTight v₀ x ≤ v x := by
  obtain ⟨α, hα, hval⟩ := lpTight_attained v₀ hx
  obtain ⟨hv_conc, hv_bin⟩ := mem_KSet_iff.mp hv
  rw [← hval, show ∑ b : binaryCube V, α b * v₀ b.1 = ∑ b : binaryCube V, α b • v b.1 from
    Finset.sum_congr rfl fun b _ ↦ by rw [smul_eq_mul, hv_bin b.1 b.2], ← hα.2.2]
  exact hv_conc.le_map_sum (fun b _ ↦ hα.1 b) hα.2.1 (fun b _ ↦ binaryCube_subset_unitBox V b.2)

private lemma tightV_eq_lpTight {V : Type*} [Fintype V] (v₀ : (V → ℝ) → ℝ) {x : V → ℝ}
    (hx : x ∈ unitBox V) : tightV v₀ x = lpTight v₀ x := by
  rw [tightV_def]
  refine le_antisymm ?_ (le_csInf ⟨lpTight v₀ x, ⟨lpTight v₀, lpTight_mem_KSet v₀, rfl⟩⟩ ?_)
  · refine csInf_le ⟨lpTight v₀ x, ?_⟩ ⟨lpTight v₀, lpTight_mem_KSet v₀, rfl⟩
    rintro _ ⟨v, hv, rfl⟩; exact lpTight_le_of_mem_KSet hv hx
  · rintro _ ⟨v, hv, rfl⟩; exact lpTight_le_of_mem_KSet hv hx

/-- For finite `V`, `tightV v₀` belongs to `KSet v₀`. -/
theorem tightV_mem_KSet {V : Type*} [Finite V] (v₀ : (V → ℝ) → ℝ) : tightV v₀ ∈ KSet v₀ := by
  cases nonempty_fintype V
  obtain ⟨hconc, hbin⟩ := mem_KSet_iff.mp (lpTight_mem_KSet v₀)
  refine mem_KSet_iff.mpr ⟨⟨convex_unitBox V, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [tightV_eq_lpTight v₀ hx, tightV_eq_lpTight v₀ hy,
      tightV_eq_lpTight v₀ (convex_unitBox V hx hy ha hb hab)]
    exact hconc.2 hx hy ha hb hab
  · rw [tightV_eq_lpTight v₀ (binaryCube_subset_unitBox V hx)]; exact hbin x hx

/-- For finite `V`, `tightV v₀ x ≤ v x` for every `v ∈ KSet v₀` and `x ∈ unitBox V`. -/
theorem tightV_le_of_mem_KSet {V : Type*} [Finite V] {v₀ v : (V → ℝ) → ℝ} (hv : v ∈ KSet v₀)
    {x : V → ℝ} (hx : x ∈ unitBox V) : tightV v₀ x ≤ v x := by
  cases nonempty_fintype V
  rw [tightV_eq_lpTight v₀ hx]; exact lpTight_le_of_mem_KSet hv hx

/-- Index-free convex-combination LP representation of `tightV v₀ x` over `binaryCube V`. -/
theorem tightV_eq_sSup_convexComb {V : Type*} [Fintype V] (v₀ : (V → ℝ) → ℝ) {x : V → ℝ}
    (hx : x ∈ unitBox V) :
    tightV v₀ x =
      sSup {r : ℝ | ∃ α : binaryCube V → ℝ,
        (∀ b, 0 ≤ α b) ∧ (∑ b : binaryCube V, α b = 1) ∧
        (∑ b : binaryCube V, α b • b.1 = x) ∧
        (∑ b : binaryCube V, α b * v₀ b.1 = r)} := by
  rw [tightV_eq_lpTight v₀ hx, lpTight]; congr 1; ext r
  simp only [Set.mem_image, convexWeightSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨α, ⟨h1, h2, h3⟩, h4⟩ ↦ ⟨α, h1, h2, h3, h4⟩,
    fun ⟨α, h1, h2, h3, h4⟩ ↦ ⟨α, ⟨h1, h2, h3⟩, h4⟩⟩

/-- Index-free attainment of `tightV v₀ x` by convex weights over `binaryCube V`. -/
theorem tightV_attained_convexComb {V : Type*} [Fintype V] (v₀ : (V → ℝ) → ℝ) {x : V → ℝ}
    (hx : x ∈ unitBox V) :
    ∃ α : binaryCube V → ℝ,
      (∀ b, 0 ≤ α b) ∧ (∑ b : binaryCube V, α b = 1) ∧
      (∑ b : binaryCube V, α b • b.1 = x) ∧
      (∑ b : binaryCube V, α b * v₀ b.1 = tightV v₀ x) := by
  obtain ⟨α, hα, hval⟩ := lpTight_attained v₀ hx
  exact ⟨α, hα.1, hα.2.1, hα.2.2, hval.trans (tightV_eq_lpTight v₀ hx).symm⟩

/-- Enumerated convex-combination LP representation of `tightV v₀ x` over any bijection
`β : Fin (2 ^ Fintype.card V) ≃ binaryCube V`. -/
theorem tightV_eq_sSup_fin {V : Type*} [Fintype V] (v₀ : (V → ℝ) → ℝ)
    (β : Fin (2 ^ Fintype.card V) ≃ binaryCube V) {x : V → ℝ} (hx : x ∈ unitBox V) :
    tightV v₀ x =
      sSup {r : ℝ | ∃ α : Fin (2 ^ Fintype.card V) → ℝ,
        (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
        (∑ i, α i • (β i).1 = x) ∧
        (∑ i, α i * v₀ (β i).1 = r)} := by
  rw [tightV_eq_sSup_convexComb v₀ hx]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, hnn, hsum, hcomb, hobj⟩
    exact ⟨fun i ↦ α (β i), fun i ↦ hnn (β i), (Equiv.sum_comp β α).trans hsum,
      (Equiv.sum_comp β fun b : binaryCube V ↦ α b • b.1).trans hcomb,
      (Equiv.sum_comp β fun b : binaryCube V ↦ α b * v₀ b.1).trans hobj⟩
  · rintro ⟨α, hnn, hsum, hcomb, hobj⟩
    refine ⟨fun b ↦ α (β.symm b), fun b ↦ hnn (β.symm b),
      (Equiv.sum_comp β.symm α).trans hsum, ?_, ?_⟩
    · have h1 : ∑ b : binaryCube V, α (β.symm b) • b.1 =
          ∑ b : binaryCube V, α (β.symm b) • (β (β.symm b)).1 :=
        Finset.sum_congr rfl fun b _ ↦ by rw [β.apply_symm_apply b]
      exact h1.trans ((Equiv.sum_comp β.symm fun i ↦ α i • (β i).1).trans hcomb)
    · have h1 : ∑ b : binaryCube V, α (β.symm b) * v₀ b.1 =
          ∑ b : binaryCube V, α (β.symm b) * v₀ (β (β.symm b)).1 :=
        Finset.sum_congr rfl fun b _ ↦ by rw [β.apply_symm_apply b]
      exact h1.trans ((Equiv.sum_comp β.symm fun i ↦ α i * v₀ (β i).1).trans hobj)

/-- Enumerated attainment of `tightV v₀ x` over any bijection
`β : Fin (2 ^ Fintype.card V) ≃ binaryCube V`. -/
theorem tightV_attained_fin {V : Type*} [Fintype V] (v₀ : (V → ℝ) → ℝ)
    (β : Fin (2 ^ Fintype.card V) ≃ binaryCube V) {x : V → ℝ} (hx : x ∈ unitBox V) :
    ∃ α : Fin (2 ^ Fintype.card V) → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
      (∑ i, α i • (β i).1 = x) ∧
      (∑ i, α i * v₀ (β i).1 = tightV v₀ x) := by
  obtain ⟨α, hnn, hsum, hcomb, hobj⟩ := tightV_attained_convexComb v₀ hx
  exact ⟨fun i ↦ α (β i), fun i ↦ hnn (β i), (Equiv.sum_comp β α).trans hsum,
    (Equiv.sum_comp β fun b : binaryCube V ↦ α b • b.1).trans hcomb,
    (Equiv.sum_comp β fun b : binaryCube V ↦ α b * v₀ b.1).trans hobj⟩

/-- `inst.tightV q ∈ KSet (inst.aggV q)` for finite `V`. -/
theorem FRLPInstance.tightV_mem_KSet {V Q : Type*} [Finite V] (inst : FRLPInstance V Q) (q : Q) :
    inst.tightV q ∈ KSet (inst.aggV q) :=
  arxiv_2409_04554.tightV_mem_KSet (inst.aggV q)

/-- `cinst.tightV q ∈ KSet (cinst.aggV q)` for finite `V`. -/
theorem CyclicFRLPInstance.tightV_mem_KSet {V Q : Type*} [Finite V]
    (cinst : CyclicFRLPInstance V Q) (q : Q) : cinst.tightV q ∈ KSet (cinst.aggV q) :=
  arxiv_2409_04554.tightV_mem_KSet (cinst.aggV q)

/-- Enumerated LP characterization of `inst.tightV q x` on `unitBox V`. -/
theorem FRLPInstance.tightV_eq_sSup_fin {V Q : Type*} [Fintype V] (inst : FRLPInstance V Q)
    (q : Q) (β : Fin (2 ^ Fintype.card V) ≃ binaryCube V) {x : V → ℝ} (hx : x ∈ unitBox V) :
    inst.tightV q x =
      sSup {r : ℝ | ∃ α : Fin (2 ^ Fintype.card V) → ℝ,
        (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
        (∑ i, α i • (β i).1 = x) ∧
        (∑ i, α i * inst.aggV q (β i).1 = r)} := by
  rw [FRLPInstance.tightV_def]
  exact arxiv_2409_04554.tightV_eq_sSup_fin (inst.aggV q) β hx

/-- Enumerated LP attainment of `inst.tightV q x` on `unitBox V`. -/
theorem FRLPInstance.tightV_attained_fin {V Q : Type*} [Fintype V] (inst : FRLPInstance V Q)
    (q : Q) (β : Fin (2 ^ Fintype.card V) ≃ binaryCube V) {x : V → ℝ} (hx : x ∈ unitBox V) :
    ∃ α : Fin (2 ^ Fintype.card V) → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
      (∑ i, α i • (β i).1 = x) ∧
      (∑ i, α i * inst.aggV q (β i).1 = inst.tightV q x) := by
  rw [FRLPInstance.tightV_def]
  exact arxiv_2409_04554.tightV_attained_fin (inst.aggV q) β hx

/-- Enumerated LP characterization of `cinst.tightV q x` on `unitBox V`. -/
theorem CyclicFRLPInstance.tightV_eq_sSup_fin {V Q : Type*} [Fintype V]
    (cinst : CyclicFRLPInstance V Q) (q : Q) (β : Fin (2 ^ Fintype.card V) ≃ binaryCube V)
    {x : V → ℝ} (hx : x ∈ unitBox V) :
    cinst.tightV q x =
      sSup {r : ℝ | ∃ α : Fin (2 ^ Fintype.card V) → ℝ,
        (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
        (∑ i, α i • (β i).1 = x) ∧
        (∑ i, α i * cinst.aggV q (β i).1 = r)} := by
  rw [CyclicFRLPInstance.tightV_def]
  exact arxiv_2409_04554.tightV_eq_sSup_fin (cinst.aggV q) β hx

/-- Enumerated LP attainment of `cinst.tightV q x` on `unitBox V`. -/
theorem CyclicFRLPInstance.tightV_attained_fin {V Q : Type*} [Fintype V]
    (cinst : CyclicFRLPInstance V Q) (q : Q) (β : Fin (2 ^ Fintype.card V) ≃ binaryCube V)
    {x : V → ℝ} (hx : x ∈ unitBox V) :
    ∃ α : Fin (2 ^ Fintype.card V) → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧
      (∑ i, α i • (β i).1 = x) ∧
      (∑ i, α i * cinst.aggV q (β i).1 = cinst.tightV q x) := by
  rw [CyclicFRLPInstance.tightV_def]
  exact arxiv_2409_04554.tightV_attained_fin (cinst.aggV q) β hx

/-! ### Best continuous relaxation bound over `KSet` -/

private lemma bddAbove_of_mem_KSet_on_unitBox {V : Type*} [Finite V] {v₀ v : (V → ℝ) → ℝ}
    (hv : v ∈ KSet v₀) : BddAbove (v '' unitBox V) := by
  cases nonempty_fintype V
  have hne : (Finset.univ : Finset (binaryCube V)).Nonempty :=
    ⟨⟨fun _ ↦ 0, mem_binaryCube_iff.mpr fun _ ↦ Or.inl rfl⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne (fun b : binaryCube V ↦ v₀ b.1)
  refine ⟨2 * v (fun _ ↦ 1 / 2) - m, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let y : V → ℝ := fun j ↦ 1 - x j
  have hy : y ∈ unitBox V := mem_unitBox_iff.mpr fun j ↦ by
    have hxj := mem_unitBox_iff.mp hx j; exact ⟨by linarith, by linarith⟩
  have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = fun _ ↦ (1 / 2 : ℝ) := by
    ext j; simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hconc := (mem_KSet_iff.mp hv).1.2 hx hy (by linarith : (0 : ℝ) ≤ 1 / 2)
    (by linarith : (0 : ℝ) ≤ 1 / 2) (by linarith : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hcomb] at hconc
  obtain ⟨α, hnn, hsum, _, hobj⟩ := tightV_attained_convexComb v₀ hy
  have hm_le : m ≤ v y := by
    have hle_tight : m ≤ tightV v₀ y := by
      rw [← hobj]
      have h1 : m = ∑ b : binaryCube V, α b * m := by rw [← Finset.sum_mul, hsum, one_mul]
      rw [h1]
      exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun u : binaryCube V ↦ v₀ u.1) (Finset.mem_univ b)) (hnn b)
    exact hle_tight.trans (tightV_le_of_mem_KSet hv hy)
  simp only [smul_eq_mul] at hconc; linarith

/-- Cyclic counterpart: `cinst.tightV` achieves the tightest LP relaxation upper bound over
`cinst.lpFeasible` among all `v q ∈ KSet (cinst.aggV q)`. -/
theorem CyclicFRLPInstance.tightLPOptVal_le_of_mem_KSet {V Q : Type*} [Finite V] [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) {v : Q → (V → ℝ) → ℝ}
    (hv : ∀ q : Q, v q ∈ KSet (cinst.aggV q)) :
    cinst.tightLPOptVal ≤ sSup ((fun x ↦ ∑ q : Q, v q x) '' cinst.lpFeasible) := by
  rw [CyclicFRLPInstance.tightLPOptVal_def]
  by_cases hne : cinst.lpFeasible.Nonempty
  · have hbdd_each : ∀ q : Q, ∃ M : ℝ, ∀ x ∈ unitBox V, v q x ≤ M := fun q ↦ by
      obtain ⟨M, hM⟩ := bddAbove_of_mem_KSet_on_unitBox (hv q)
      exact ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩
    choose M hM using hbdd_each
    have hbdd : BddAbove ((fun x ↦ ∑ q : Q, v q x) '' cinst.lpFeasible) :=
      ⟨∑ q : Q, M q, by
        rintro _ ⟨x, hx, rfl⟩
        exact Finset.sum_le_sum fun q _ ↦ hM q x (cinst.lpFeasible_subset_unitBox hx)⟩
    refine csSup_le (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (Finset.sum_le_sum fun q _ ↦
      tightV_le_of_mem_KSet (hv q) (cinst.lpFeasible_subset_unitBox hx)).trans
      (le_csSup hbdd ⟨x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Among all families `v q ∈ KSet (inst.aggV q)`, `inst.tightV` achieves the tightest LP
relaxation upper bound over `inst.lpFeasible`. -/
theorem FRLPInstance.tightLPOptVal_le_of_mem_KSet {V Q : Type*} [Finite V] [Fintype Q]
    (inst : FRLPInstance V Q) {v : Q → (V → ℝ) → ℝ}
    (hv : ∀ q : Q, v q ∈ KSet (inst.aggV q)) :
    inst.tightLPOptVal ≤ sSup ((fun x ↦ ∑ q : Q, v q x) '' inst.lpFeasible) := by
  have hv' : ∀ q : Q, v q ∈ KSet (inst.toCyclicFRLPInstance.aggV q) := fun q ↦ by
    have heq : inst.toCyclicFRLPInstance.aggV q = inst.aggV q := funext fun x ↦ by simp
    rw [heq]
    exact hv q
  simpa [FRLPInstance.tightLPOptVal_def, CyclicFRLPInstance.tightLPOptVal_def] using
    inst.toCyclicFRLPInstance.tightLPOptVal_le_of_mem_KSet hv'

end TightValueFunction

end Papers.arxiv_2409_04554
