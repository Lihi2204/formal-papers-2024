module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_10194.WireCodeDefs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bare Logicals and Logical Dimension of Wire Codes (Lemma `lem:bare`, Corollary `cor:k`)

This module proves Lemma `lem:bare` (exact bijection between input logicals and wire-code bare
logicals $L \otimes C(L) \otimes A(L)$ with unique pure-$X$ copy and ancilla registers,
preserving commutation relations) and Corollary `cor:k` ($k_{\mathrm{wire}} = k_{\mathrm{in}}$).

## Main definitions

* `Papers.arxiv_2410_10194.WireCodeSpec.bareLiftVec`,
  `Papers.arxiv_2410_10194.WireCodeSpec.bareLiftOp`: canonical bare logical lift.

## Main results

* `Papers.arxiv_2410_10194.WireCodeSpec.centralizerSymplecticEquiv`,
  `Papers.arxiv_2410_10194.WireCodeSpec.bare_logical_structure` (**Lemma `lem:bare`**).
* `Papers.arxiv_2410_10194.WireCodeSpec.numLogicalQubits_wireCode` (**Corollary `cor:k`**).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 3
(lines 921–952: Lemma `lem:bare` and Corollary `cor:k`).
-/

public section

noncomputable section

open Finset Submodule InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

private lemma zmod2_add_self_p (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_cases_p (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_eq_zero_iff_p (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

namespace WireCodeSpec

section LiftDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {C : PresentedStabilizerCode ι κ}

/-- Linear lift `bareLiftVec` mapping a data symplectic vector `v : ι → ZMod 2 × ZMod 2` to its
canonical wire-code symplectic vector `(v, C(v), A(v))` with pure-$X$ copy and ancilla registers. -/
def bareLiftVec (spec : WireCodeSpec C) :
    (ι → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (WireQubit spec → ZMod 2 × ZMod 2) where
  toFun v r := match r with
    | .data q => v q
    | .copy q p _ => (symp1 (v q) p.toSymp, 0)
    | .anc s e => ((spec.tree s).solveNodeParity (spec.nodeDemand v s) e, 0)
  map_add' v₁ v₂ := by
    funext r
    cases r with
    | data q => rfl
    | copy q p i =>
      ext
      · exact symp1_add_left _ _ _
      · simp
    | anc s e =>
      ext
      · simp [nodeDemand_add, CheckTree.solveNodeParity_add]
      · simp
  map_smul' c v := by
    funext r
    cases r with
    | data q => rfl
    | copy q p i =>
      ext
      · exact symp1_smul_left _ _ _
      · simp
    | anc s e =>
      ext
      · simp [nodeDemand_smul, CheckTree.solveNodeParity_smul]
      · simp

@[simp] theorem bareLiftVec_data (spec : WireCodeSpec C) (v : ι → ZMod 2 × ZMod 2) (q : ι) :
    spec.bareLiftVec v (.data q) = v q := by rfl

@[simp] theorem bareLiftVec_copy (spec : WireCodeSpec C) (v : ι → ZMod 2 × ZMod 2) (q : ι)
    (p : NonTrivPauli) (i : Fin (spec.copyLen q p)) :
    spec.bareLiftVec v (.copy q p i) = (symp1 (v q) p.toSymp, 0) := by rfl

@[simp] theorem bareLiftVec_anc (spec : WireCodeSpec C) (v : ι → ZMod 2 × ZMod 2) (s : κ)
    (e : Fin (spec.tree s).numAnc) :
    spec.bareLiftVec v (.anc s e) =
      ((spec.tree s).solveNodeParity (spec.nodeDemand v s) e, 0) := by rfl

/-- Restriction of a wire-code symplectic vector to the `data` register. -/
def restrictData (spec : WireCodeSpec C) :
    (WireQubit spec → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2 × ZMod 2) where
  toFun w q := w (.data q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictData_bareLiftVec (spec : WireCodeSpec C) (v : ι → ZMod 2 × ZMod 2) :
    spec.restrictData (spec.bareLiftVec v) = v := by
  funext q; rfl

theorem symplecticInner_bareLiftVec (spec : WireCodeSpec C) (v₁ v₂ : ι → ZMod 2 × ZMod 2) :
    PauliOp.symplecticInner (spec.bareLiftVec v₁) (spec.bareLiftVec v₂) =
      PauliOp.symplecticInner v₁ v₂ := by
  rw [symplecticInner_wireQubit, PauliOp.symplecticInner_def]
  have hcopy : (∑ q : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q p),
      symp1 (spec.bareLiftVec v₁ (.copy q p i)) (spec.bareLiftVec v₂ (.copy q p i))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      symp1_x_x _ _
  have hanc : (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
      symp1 (spec.bareLiftVec v₁ (.anc s e)) (spec.bareLiftVec v₂ (.anc s e))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ symp1_x_x _ _
  rw [hcopy, hanc, add_zero, add_zero]
  exact Finset.sum_congr rfl fun q _ ↦ symp1_eq (v₁ q) (v₂ q)

/-- Canonical bare logical Pauli operator lift `L ↦ L ⊗ C(L) ⊗ A(L)` on `WireQubit spec`. -/
def bareLiftOp (spec : WireCodeSpec C) (L : PauliOp ι) : PauliOp (WireQubit spec) :=
  ⟨L.phase, fun r ↦ (spec.bareLiftVec L.symplecticVec r).1,
    fun r ↦ (spec.bareLiftVec L.symplecticVec r).2⟩

@[simp] theorem symplecticVec_bareLiftOp (spec : WireCodeSpec C) (L : PauliOp ι) :
    (spec.bareLiftOp L).symplecticVec = spec.bareLiftVec L.symplecticVec := by
  ext r <;> simp [bareLiftOp]

/-- Restriction of a wire-code Pauli operator to the `data` register. -/
def dataPartOp (spec : WireCodeSpec C) (P : PauliOp (WireQubit spec)) : PauliOp ι :=
  ⟨P.phase, fun q ↦ P.xVec (.data q), fun q ↦ P.zVec (.data q)⟩

@[simp] theorem symplecticVec_dataPartOp (spec : WireCodeSpec C) (P : PauliOp (WireQubit spec)) :
    (spec.dataPartOp P).symplecticVec = spec.restrictData P.symplecticVec := by
  ext q <;> simp [dataPartOp, restrictData]

end LiftDefs

section Properties

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : PresentedStabilizerCode ι κ}

/-- Gauge symplectic subspace of `spec.toPresentedSubsystemCode` equals the span of wire checks. -/
theorem gaugeSymplectic_eq_span (spec : WireCodeSpec C) :
    spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic =
      Submodule.span (ZMod 2)
        (Set.range fun g : WireCheck spec ↦ (spec.wireCheckOp g).symplecticVec) := by
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨P, hP, rfl⟩ := SubsystemCode.mem_gaugeSymplectic_iff.mp hv
    rw [PresentedSubsystemCode.gauge_toSubsystemCode] at hP
    refine Subgroup.closure_induction
      (p := fun P _ ↦ P.symplecticVec ∈ Submodule.span (ZMod 2)
        (Set.range fun g : WireCheck spec ↦ (spec.wireCheckOp g).symplecticVec))
      ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨g, rfl⟩
      rw [check_toPresentedSubsystemCode]; exact Submodule.subset_span ⟨g, rfl⟩
    · rw [PauliOp.symplecticVec_one]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [PauliOp.symplecticVec_mul]; exact Submodule.add_mem _ ha hb
    · intro a _ ha; rw [PauliOp.symplecticVec_inv]; exact ha
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    refine SubsystemCode.mem_gaugeSymplectic_iff.mpr ⟨spec.wireCheckOp g, ?_, rfl⟩
    rw [PresentedSubsystemCode.gauge_toSubsystemCode]
    exact Subgroup.subset_closure ⟨g, check_toPresentedSubsystemCode spec g⟩

private lemma sympInner_singleCopy (spec : WireCodeSpec C)
    (w : WireQubit spec → ZMod 2 × ZMod 2) (q : ι) (p : NonTrivPauli)
    (i : Fin (spec.copyLen q p)) :
    PauliOp.symplecticInner w (spec.wireCheckOp (.singleCopy q p i)).symplecticVec =
      (w (.copy q p i)).2 := by
  rw [wireCheckOp_singleCopy, PauliOp.symplecticInner_def,
    Finset.sum_eq_single (WireQubit.copy q p i)]
  · rw [NonTrivPauli.symplecticVec_singleOp]; simp
  · intro r _ hne
    rw [NonTrivPauli.symplecticVec_singleOp]; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sympInner_singleAnc (spec : WireCodeSpec C)
    (w : WireQubit spec → ZMod 2 × ZMod 2) (s : κ) (e : Fin (spec.tree s).numAnc) :
    PauliOp.symplecticInner w (spec.wireCheckOp (.singleAnc s e)).symplecticVec =
      (w (.anc s e)).2 := by
  rw [wireCheckOp_singleAnc, PauliOp.symplecticInner_def,
    Finset.sum_eq_single (WireQubit.anc s e)]
  · rw [NonTrivPauli.symplecticVec_singleOp]; simp
  · intro r _ hne
    rw [NonTrivPauli.symplecticVec_singleOp]; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sympInner_copyCheck_zero (spec : WireCodeSpec C)
    (w : WireQubit spec → ZMod 2 × ZMod 2) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) (hj : j.val = 0) :
    PauliOp.symplecticInner w (spec.copyCheckOp q p j).symplecticVec =
      symp1 (w (.data q)) p.toSymp + (w (.copy q p j)).1 := by
  rw [PauliOp.symplecticInner_def]
  have hne : (WireQubit.data q : WireQubit spec) ≠ WireQubit.copy q p j := by intro h; cases h
  rw [← Finset.sum_subset
      (Finset.subset_univ ({WireQubit.data q, WireQubit.copy q p j} : Finset _))]
  · rw [Finset.sum_pair hne, symplecticVec_copyCheckOp_zero _ _ _ _ hj,
      symplecticVec_copyCheckOp_zero _ _ _ _ hj]
    simp [hne.symm, symp1_eq]
  · intro r _ hr
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
    simp [hr.1, hr.2]

private lemma sympInner_copyCheck_pos (spec : WireCodeSpec C)
    (w : WireQubit spec → ZMod 2 × ZMod 2) (q : ι) (p : NonTrivPauli)
    (j : Fin (spec.copyLen q p)) (hj : j.val ≠ 0) :
    PauliOp.symplecticInner w (spec.copyCheckOp q p j).symplecticVec =
      (w (.copy q p ⟨j.val - 1, by omega⟩)).1 + (w (.copy q p j)).1 := by
  rw [PauliOp.symplecticInner_def]
  let jPrev : Fin (spec.copyLen q p) := ⟨j.val - 1, by omega⟩
  have hne : (WireQubit.copy q p jPrev : WireQubit spec) ≠ WireQubit.copy q p j := by
    intro h
    have hval := congrArg Fin.val (eq_of_heq (WireQubit.copy.inj h).2.2)
    dsimp [jPrev] at hval; omega
  rw [← Finset.sum_subset
      (Finset.subset_univ ({WireQubit.copy q p jPrev, WireQubit.copy q p j} : Finset _))]
  · rw [Finset.sum_pair hne, symplecticVec_copyCheckOp_pos _ _ _ _ hj,
      symplecticVec_copyCheckOp_pos _ _ _ _ hj]
    simp [jPrev]
  · intro r _ hr
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]
    simp [jPrev, hr.1, hr.2]

private lemma sympInner_ancCheck (spec : WireCodeSpec C)
    (w : WireQubit spec → ZMod 2 × ZMod 2) (s : κ) (v : Fin ((spec.tree s).numAnc + 1)) :
    PauliOp.symplecticInner w (spec.ancCheckOp s v).symplecticVec =
      (∑ q : ι,
        if h : C.pauliAt q s = none then 0
        else
          let p := (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)).choose
          let hp := (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)).choose_spec
          if spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)) = v then
            (w (.copy q p (spec.attachIdx s q p hp))).1
          else 0) +
      (spec.tree s).nodeParity (fun e ↦ (w (.anc s e)).1) v := by
  rw [symplecticInner_wireQubit]
  have hdata : (∑ q : ι, symp1 (w (.data q)) ((spec.ancCheckOp s v).symplecticVec (.data q))) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by rw [symplecticVec_ancCheckOp_data, symp1_zero_right]
  have hanc : (∑ s' : κ, ∑ e : Fin (spec.tree s').numAnc,
      symp1 (w (.anc s' e)) ((spec.ancCheckOp s v).symplecticVec (.anc s' e))) =
      (spec.tree s).nodeParity (fun e ↦ (w (.anc s e)).1) v := by
    rw [Finset.sum_eq_single s]
    · rw [CheckTree.nodeParity_eq]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [symplecticVec_ancCheckOp_anc]
      simp only [↓reduceDIte, symp1_eq]
      split_ifs <;> simp
    · intro s' _ hne
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [symplecticVec_ancCheckOp_anc]; simp [hne, symp1_eq]
    · intro h; exact (h (Finset.mem_univ s)).elim
  have hcopy : (∑ q : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q p),
      symp1 (w (.copy q p i)) ((spec.ancCheckOp s v).symplecticVec (.copy q p i))) =
      ∑ q : ι,
        if h : C.pauliAt q s = none then 0
        else
          let p := (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)).choose
          let hp := (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)).choose_spec
          if spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)) = v then
            (w (.copy q p (spec.attachIdx s q p hp))).1
          else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hnone : C.pauliAt q s = none
    · simp only [hnone, ↓reduceDIte]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      rw [symplecticVec_ancCheckOp_copy]
      have hnot : ¬ spec.isPortAt s v q p i := fun h ↦ by
        obtain ⟨hp, _⟩ := (spec.isPortAt_iff ..).mp h; rw [hnone] at hp; cases hp
      simp [hnot, symp1_eq]
    · simp only [hnone, ↓reduceDIte]
      let hex := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hnone)
      let p₀ := hex.choose
      have hp₀ : C.pauliAt q s = some p₀ := hex.choose_spec
      rw [Finset.sum_eq_single p₀]
      · rw [Finset.sum_eq_single (spec.attachIdx s q p₀ hp₀)]
        · rw [symplecticVec_ancCheckOp_copy]
          by_cases hv : spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [hp₀]; rfl)) = v
          · have hport : spec.isPortAt s v q p₀ (spec.attachIdx s q p₀ hp₀) :=
              (spec.isPortAt_iff ..).mpr ⟨hp₀, rfl, hv⟩
            simp [hport, hv, symp1_eq, p₀]
          · have hport : ¬ spec.isPortAt s v q p₀ (spec.attachIdx s q p₀ hp₀) := fun h ↦ by
              obtain ⟨_, _, hv'⟩ := (spec.isPortAt_iff ..).mp h; exact hv hv'
            simp [hport, hv, symp1_eq, p₀]
        · intro i _ hine
          rw [symplecticVec_ancCheckOp_copy]
          have hnot : ¬ spec.isPortAt s v q p₀ i := fun h ↦ by
            obtain ⟨_, hi, _⟩ := (spec.isPortAt_iff ..).mp h; exact hine hi.symm
          simp [hnot, symp1_eq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p _ hpne
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [symplecticVec_ancCheckOp_copy]
        have hnot : ¬ spec.isPortAt s v q p i := fun h ↦ by
          obtain ⟨hp, _⟩ := (spec.isPortAt_iff ..).mp h
          exact hpne (Option.some.inj (hp.symm.trans hp₀))
        simp [hnot, symp1_eq]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdata, zero_add, hcopy, hanc]

/-- Exact characterization of the centralizer symplectic subspace $G_{\mathrm{wire}}^\perp$:
`w ∈ G^\perp` iff `restrictData w ∈ S^\perp` and `w = bareLiftVec (restrictData w)`. -/
theorem mem_centralizerSymplectic_iff (spec : WireCodeSpec C)
    (w : WireQubit spec → ZMod 2 × ZMod 2) :
    w ∈ spec.toPresentedSubsystemCode.toSubsystemCode.centralizerSymplectic ↔
      spec.restrictData w ∈
        PauliOp.symplecticBilin.orthogonal C.toStabilizerCode.symplecticSubspace ∧
      w = spec.bareLiftVec (spec.restrictData w) := by
  have horth_iff :
      w ∈ spec.toPresentedSubsystemCode.toSubsystemCode.centralizerSymplectic ↔
        ∀ g : WireCheck spec, PauliOp.symplecticInner w (spec.wireCheckOp g).symplecticVec = 0 := by
    rw [SubsystemCode.centralizerSymplectic_eq, gaugeSymplectic_eq_span]
    constructor
    · intro hw g
      rw [PauliOp.symplecticInner_comm, ← PauliOp.symplecticBilin_apply]
      exact hw _ (Submodule.subset_span ⟨g, rfl⟩)
    · intro hall u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨g, rfl⟩
        rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_comm]
        exact hall g
      · simp
      · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hdata_orth_iff :
      spec.restrictData w ∈
          PauliOp.symplecticBilin.orthogonal C.toStabilizerCode.symplecticSubspace ↔
        ∀ s : κ, PauliOp.symplecticInner (spec.restrictData w) (C.check s).symplecticVec = 0 := by
    rw [C.symplecticSubspace_eq_span]
    constructor
    · intro hv s
      rw [PauliOp.symplecticInner_comm, ← PauliOp.symplecticBilin_apply]
      exact hv _ (Submodule.subset_span ⟨s, rfl⟩)
    · intro hall u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨s, rfl⟩
        rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_comm]
        exact hall s
      · simp
      · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
  rw [horth_iff, hdata_orth_iff]
  constructor
  · intro hall
    have hcopy_z : ∀ q p i, (w (.copy q p i)).2 = 0 := fun q p i ↦
      (sympInner_singleCopy spec w q p i).symm.trans (hall (.singleCopy q p i))
    have hanc_z : ∀ s e, (w (.anc s e)).2 = 0 := fun s e ↦
      (sympInner_singleAnc spec w s e).symm.trans (hall (.singleAnc s e))
    have hcopy_x : ∀ q p i, (w (.copy q p i)).1 = symp1 (w (.data q)) p.toSymp := by
      intro q p i
      suffices ∀ k : ℕ, ∀ i : Fin (spec.copyLen q p), i.val = k →
          (w (.copy q p i)).1 = symp1 (w (.data q)) p.toSymp from this i.val i rfl
      intro k
      induction k with
      | zero =>
        intro i hi
        have h0 := hall (.copyCheck q p i)
        rw [wireCheckOp_copyCheck, sympInner_copyCheck_zero _ _ _ _ _ hi,
          zmod2_add_eq_zero_iff_p] at h0
        exact h0.symm
      | succ k ih =>
        intro i hi
        have hne : i.val ≠ 0 := by omega
        have hpos := hall (.copyCheck q p i)
        rw [wireCheckOp_copyCheck, sympInner_copyCheck_pos _ _ _ _ _ hne,
          zmod2_add_eq_zero_iff_p] at hpos
        rw [← hpos]
        exact ih ⟨i.val - 1, by omega⟩ (by simp [hi])
    have hanc_parity : ∀ s v,
        (spec.tree s).nodeParity (fun e ↦ (w (.anc s e)).1) v =
          spec.nodeDemand (spec.restrictData w) s v := by
      intro s v
      have ha := hall (.ancCheck s v)
      rw [wireCheckOp_ancCheck, sympInner_ancCheck] at ha
      have hterm :
          (∑ q : ι,
            if h : C.pauliAt q s = none then 0
            else
              let p := (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)).choose
              let hp := (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)).choose_spec
              if spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)) = v then
                (w (.copy q p (spec.attachIdx s q p hp))).1
              else 0) = spec.nodeDemand (spec.restrictData w) s v := by
        rw [nodeDemand_eq]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hsup : q ∈ (C.check s).support
        · have hne : C.pauliAt q s ≠ none := fun h0 ↦ (C.pauliAt_eq_none_iff.mp h0) hsup
          simp only [hsup, hne, ↓reduceDIte]
          let hex := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
          have hp_vec : (C.check s).symplecticVec q = hex.choose.toSymp :=
            C.pauliAt_eq_some_iff.mp hex.choose_spec
          split_ifs with hv
          · rw [hcopy_x, hp_vec]; rfl
          · rfl
        · have hnone : C.pauliAt q s = none := C.pauliAt_eq_none_iff.mpr hsup
          simp [hsup, hnone]
      rw [hterm, zmod2_add_eq_zero_iff_p] at ha
      exact ha.symm
    refine ⟨fun s ↦ ?_, ?_⟩
    · rw [← spec.sum_nodeDemand]
      have hsum := (spec.tree s).sum_nodeParity_eq_zero (fun e ↦ (w (.anc s e)).1)
      simpa [hanc_parity] using hsum
    · funext r
      cases r with
      | data q => rfl
      | copy q p i =>
        ext
        · exact hcopy_x q p i
        · exact hcopy_z q p i
      | anc s e =>
        have hsol : (fun e' ↦ (w (.anc s e')).1) =
            (spec.tree s).solveNodeParity (spec.nodeDemand (spec.restrictData w) s) :=
          (spec.tree s).eq_solveNodeParity_of_nodeParity_eq _ _ fun e' ↦ hanc_parity s e'.succ
        ext
        · exact congrFun hsol e
        · exact hanc_z s e
  · rintro ⟨horth, hw⟩ g
    rw [hw]
    cases g with
    | singleCopy q p i => rw [sympInner_singleCopy]; rfl
    | singleAnc s e => rw [sympInner_singleAnc]; rfl
    | copyCheck q p j =>
      rw [wireCheckOp_copyCheck]
      by_cases hj : j.val = 0
      · rw [sympInner_copyCheck_zero _ _ _ _ _ hj]; exact zmod2_add_self_p _
      · rw [sympInner_copyCheck_pos _ _ _ _ _ hj]; exact zmod2_add_self_p _
    | ancCheck s v =>
      rw [wireCheckOp_ancCheck, sympInner_ancCheck]
      have hterm :
          (∑ q : ι,
            if h : C.pauliAt q s = none then 0
            else
              let p := (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)).choose
              let hp := (Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr h)).choose_spec
              if spec.portNode s q (C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)) = v then
                (spec.bareLiftVec (spec.restrictData w) (.copy q p (spec.attachIdx s q p hp))).1
              else 0) = spec.nodeDemand (spec.restrictData w) s v := by
        rw [nodeDemand_eq]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hsup : q ∈ (C.check s).support
        · have hne : C.pauliAt q s ≠ none := fun h0 ↦ (C.pauliAt_eq_none_iff.mp h0) hsup
          simp only [hsup, hne, ↓reduceDIte]
          let hex := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
          have hp_vec : (C.check s).symplecticVec q = hex.choose.toSymp :=
            C.pauliAt_eq_some_iff.mp hex.choose_spec
          split_ifs with hv
          · change symp1 (w (.data q)) hex.choose.toSymp = symp1 (w (.data q)) _
            rw [hp_vec]
          · rfl
        · have hnone : C.pauliAt q s = none := C.pauliAt_eq_none_iff.mpr hsup
          simp [hsup, hnone]
      have hsum : ∑ v' : Fin ((spec.tree s).numAnc + 1),
          spec.nodeDemand (spec.restrictData w) s v' = 0 := by
        rw [sum_nodeDemand]; exact horth s
      have hpar : (spec.tree s).nodeParity
          (fun e ↦ (spec.bareLiftVec (spec.restrictData w) (.anc s e)).1) v =
          spec.nodeDemand (spec.restrictData w) s v :=
        (spec.tree s).nodeParity_solveNodeParity_of_sum_eq_zero _ hsum v
      rw [hterm, hpar]
      exact zmod2_add_self_p _

/-- Embedding of an input check `s` on `data` (and `0` on `copy ∪ anc`) lies in
`gaugeSymplectic`. -/
theorem dataEmbed_check_mem_gaugeSymplectic (spec : WireCodeSpec C) (s : κ) :
    (fun r : WireQubit spec ↦ match r with
      | .data q => (C.check s).symplecticVec q
      | _ => 0) ∈ spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic := by
  let ancSum : WireQubit spec → ZMod 2 × ZMod 2 :=
    ∑ v : Fin ((spec.tree s).numAnc + 1), (spec.ancCheckOp s v).symplecticVec
  let copyPrefix : WireQubit spec → ZMod 2 × ZMod 2 :=
    ∑ q : ι, ∑ p : NonTrivPauli,
      if h : C.pauliAt q s = some p then
        ∑ j : Fin (spec.copyLen q p),
          if j.val ≤ (spec.attachIdx s q p h).val then (spec.copyCheckOp q p j).symplecticVec else 0
      else 0
  have hanc_mem : ancSum ∈ spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic := by
    rw [gaugeSymplectic_eq_span]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.subset_span ⟨.ancCheck s v, by simp⟩
  have hcopy_mem : copyPrefix ∈ spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic := by
    rw [gaugeSymplectic_eq_span]
    refine Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun p _ ↦ ?_
    split_ifs with h
    · refine Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs
      · exact Submodule.subset_span ⟨.copyCheck q p j, by simp⟩
      · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  have heq : ancSum + copyPrefix =
      (fun r : WireQubit spec ↦ match r with
        | .data q => (C.check s).symplecticVec q
        | _ => 0) := by
    funext r
    simp only [Pi.add_apply, ancSum, copyPrefix, Finset.sum_apply]
    have hcp :
        (∑ q : ι, ∑ p : NonTrivPauli,
          (if h : C.pauliAt q s = some p then
            ∑ j : Fin (spec.copyLen q p),
              if j.val ≤ (spec.attachIdx s q p h).val then
                (spec.copyCheckOp q p j).symplecticVec else 0
          else 0) r) =
        ∑ q : ι, ∑ p : NonTrivPauli,
          if h : C.pauliAt q s = some p then
            ∑ j : Fin (spec.copyLen q p),
              if j.val ≤ (spec.attachIdx s q p h).val then
                (spec.copyCheckOp q p j).symplecticVec r else 0
          else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with h
      · simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> rfl
      · rfl
    rw [hcp]
    exact spec.ancSum_add_copyPrefix_eq s r
  exact heq ▸ Submodule.add_mem _ hanc_mem hcopy_mem

/-- Every pure-$X$ vector supported on `copy ∪ anc` lies in `gaugeSymplectic`. -/
theorem pureX_nonData_mem_gaugeSymplectic (spec : WireCodeSpec C)
    (w : WireQubit spec → ZMod 2 × ZMod 2)
    (hdata : ∀ q, w (.data q) = 0)
    (hcopy_z : ∀ q p i, (w (.copy q p i)).2 = 0)
    (hanc_z : ∀ s e, (w (.anc s e)).2 = 0) :
    w ∈ spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic := by
  let S : WireQubit spec → ZMod 2 × ZMod 2 :=
    (∑ q : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q p),
      (w (.copy q p i)).1 • (spec.wireCheckOp (.singleCopy q p i)).symplecticVec) +
    (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
      (w (.anc s e)).1 • (spec.wireCheckOp (.singleAnc s e)).symplecticVec)
  have hS_mem : S ∈ spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic := by
    rw [gaugeSymplectic_eq_span]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _
        fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.singleCopy q p i, rfl⟩)
    · exact Submodule.sum_mem _ fun s _ ↦ Submodule.sum_mem _ fun e _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.singleAnc s e, rfl⟩)
  have hEq : S = w := by
    funext r
    simp only [S, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, wireCheckOp_singleCopy,
      wireCheckOp_singleAnc]
    cases r with
    | data q =>
      rw [hdata]
      have h1 : (∑ q' : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q' p),
          (w (.copy q' p i)).1 •
            (NonTrivPauli.singleOp (WireQubit.copy q' p i) .X).symplecticVec (.data q)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [NonTrivPauli.symplecticVec_singleOp]; simp
      have h2 : (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
          (w (.anc s e)).1 •
            (NonTrivPauli.singleOp (WireQubit.anc s e) .X).symplecticVec (.data q)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [NonTrivPauli.symplecticVec_singleOp]; simp
      rw [h1, h2, add_zero]
    | copy q p i =>
      have h2 : (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
          (w (.anc s e)).1 •
            (NonTrivPauli.singleOp (WireQubit.anc s e) .X).symplecticVec (.copy q p i)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [NonTrivPauli.symplecticVec_singleOp]; simp
      have h1 : (∑ q' : ι, ∑ p' : NonTrivPauli, ∑ i' : Fin (spec.copyLen q' p'),
          (w (.copy q' p' i')).1 •
            (NonTrivPauli.singleOp (WireQubit.copy q' p' i') .X).symplecticVec (.copy q p i)) =
          w (.copy q p i) := by
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single i]
            · rw [NonTrivPauli.symplecticVec_singleOp]
              simp only [↓reduceIte, NonTrivPauli.toSymp_X]
              ext
              · simp
              · simp [hcopy_z]
            · intro i' _ hne
              rw [NonTrivPauli.symplecticVec_singleOp]
              have : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p i' :=
                fun h ↦ hne (eq_of_heq (WireQubit.copy.inj h).2.2).symm
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro p' _ hne
            refine Finset.sum_eq_zero fun i' _ ↦ ?_
            rw [NonTrivPauli.symplecticVec_singleOp]
            have : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p' i' :=
              fun h ↦ hne (WireQubit.copy.inj h).2.1.symm
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro q' _ hne
          refine Finset.sum_eq_zero fun p' _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
          rw [NonTrivPauli.symplecticVec_singleOp]
          have : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' i' :=
            fun h ↦ hne (WireQubit.copy.inj h).1.symm
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2, add_zero]
    | anc s e =>
      have h1 : (∑ q' : ι, ∑ p' : NonTrivPauli, ∑ i' : Fin (spec.copyLen q' p'),
          (w (.copy q' p' i')).1 •
            (NonTrivPauli.singleOp (WireQubit.copy q' p' i') .X).symplecticVec (.anc s e)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [NonTrivPauli.symplecticVec_singleOp]; simp
      have h2 : (∑ s' : κ, ∑ e' : Fin (spec.tree s').numAnc,
          (w (.anc s' e')).1 •
            (NonTrivPauli.singleOp (WireQubit.anc s' e') .X).symplecticVec (.anc s e)) =
          w (.anc s e) := by
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single e]
          · rw [NonTrivPauli.symplecticVec_singleOp]
            simp only [↓reduceIte, NonTrivPauli.toSymp_X]
            ext
            · simp
            · simp [hanc_z]
          · intro e' _ hne
            rw [NonTrivPauli.symplecticVec_singleOp]
            have : (WireQubit.anc s e : WireQubit spec) ≠ .anc s e' :=
              fun h ↦ hne (eq_of_heq (WireQubit.anc.inj h).2).symm
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro s' _ hne
          refine Finset.sum_eq_zero fun e' _ ↦ ?_
          rw [NonTrivPauli.symplecticVec_singleOp]
          have : (WireQubit.anc s e : WireQubit spec) ≠ .anc s' e' :=
            fun h ↦ hne (WireQubit.anc.inj h).1.symm
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2, zero_add]
  exact hEq ▸ hS_mem

/-- `bareLiftVec v ∈ G_wire` iff `v ∈ S_in`. -/
theorem bareLiftVec_mem_gaugeSymplectic_iff (spec : WireCodeSpec C)
    (v : ι → ZMod 2 × ZMod 2) :
    spec.bareLiftVec v ∈ spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic ↔
      v ∈ C.toStabilizerCode.symplecticSubspace := by
  constructor
  · intro hmem
    have horth : v ∈ PauliOp.symplecticBilin.orthogonal
        (PauliOp.symplecticBilin.orthogonal C.toStabilizerCode.symplecticSubspace) := by
      intro u hu
      rw [PauliOp.symplecticBilin_apply, ← symplecticInner_bareLiftVec spec u v,
        ← PauliOp.symplecticBilin_apply]
      have hu_cent : spec.bareLiftVec u ∈
          spec.toPresentedSubsystemCode.toSubsystemCode.centralizerSymplectic :=
        (mem_centralizerSymplectic_iff spec _).mpr ⟨by simpa using hu, by simp⟩
      rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_comm,
        ← PauliOp.symplecticBilin_apply]
      exact (SubsystemCode.mem_centralizerSymplectic_iff_orth.mp hu_cent) _ hmem
    rwa [PauliOp.symplecticBilin.orthogonal_orthogonal PauliOp.nondegenerate_symplecticBilin
      PauliOp.isRefl_symplecticBilin] at horth
  · intro hS
    let emb : WireQubit spec → ZMod 2 × ZMod 2 := fun r ↦ match r with
      | .data q => v q
      | _ => 0
    have hemb_mem : emb ∈ spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic := by
      rw [C.symplecticSubspace_eq_span] at hS
      refine Submodule.span_induction
        (p := fun u _ ↦ (fun r : WireQubit spec ↦ match r with
          | .data q => u q
          | _ => 0) ∈ spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic)
        ?_ ?_ ?_ ?_ hS
      · rintro _ ⟨s, rfl⟩; exact spec.dataEmbed_check_mem_gaugeSymplectic s
      · convert Submodule.zero_mem _ using 1; funext r; cases r <;> rfl
      · intro x y _ _ hx hy
        convert Submodule.add_mem _ hx hy using 1
        funext r; cases r <;> simp
      · intro c x _ hx
        convert Submodule.smul_mem _ c hx using 1
        funext r; cases r <;> simp
    have hdiff_mem : (spec.bareLiftVec v + emb) ∈
        spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic := by
      refine spec.pureX_nonData_mem_gaugeSymplectic _ ?_ ?_ ?_
      · intro q; change v q + v q = 0; ext <;> exact zmod2_add_self_p _
      · intro q p i; simp [bareLiftVec, emb]
      · intro s e; simp [bareLiftVec, emb]
    have hsum : (spec.bareLiftVec v + emb) + emb = spec.bareLiftVec v := by
      funext r
      change (spec.bareLiftVec v r + emb r) + emb r = spec.bareLiftVec v r
      rw [add_assoc]
      have h0 : emb r + emb r = 0 := by ext <;> exact zmod2_add_self_p _
      rw [h0, add_zero]
    rw [← hsum]
    exact Submodule.add_mem _ hdiff_mem hemb_mem

/-- **Lemma `lem:bare` (symplectic isomorphism form)**: `bareLiftVec` restricts to an
$\mathbb{F}_2$-linear equivalence between $S_{\mathrm{in}}^\perp$ and $G_{\mathrm{wire}}^\perp$. -/
def centralizerSymplecticEquiv (spec : WireCodeSpec C) :
    PauliOp.symplecticBilin.orthogonal C.toStabilizerCode.symplecticSubspace ≃ₗ[ZMod 2]
      spec.toPresentedSubsystemCode.toSubsystemCode.centralizerSymplectic where
  toFun v := ⟨spec.bareLiftVec v.1,
    (spec.mem_centralizerSymplectic_iff _).mpr ⟨by simp [v.2], by simp⟩⟩
  invFun w := ⟨spec.restrictData w.1, ((spec.mem_centralizerSymplectic_iff w.1).mp w.2).1⟩
  map_add' _ _ := Subtype.ext (map_add spec.bareLiftVec _ _)
  map_smul' c _ := Subtype.ext (map_smul spec.bareLiftVec c _)
  left_inv v := Subtype.ext (spec.restrictData_bareLiftVec v.1)
  right_inv w := Subtype.ext (((spec.mem_centralizerSymplectic_iff w.1).mp w.2).2.symm)

/-- Restriction of `bareLiftVec` to an $\mathbb{F}_2$-linear equivalence between
$S_{\mathrm{in}}$ and $G_{\mathrm{wire}} \cap G_{\mathrm{wire}}^\perp$. -/
def stabilizerSymplecticEquiv (spec : WireCodeSpec C) :
    C.toStabilizerCode.symplecticSubspace ≃ₗ[ZMod 2]
      spec.toPresentedSubsystemCode.toSubsystemCode.stabilizerSymplectic where
  toFun v := ⟨spec.bareLiftVec v.1,
    SubsystemCode.mem_stabilizerSymplectic_iff.mpr
      ⟨(spec.bareLiftVec_mem_gaugeSymplectic_iff v.1).mpr v.2,
       (spec.mem_centralizerSymplectic_iff _).mpr
         ⟨by simpa using C.toStabilizerCode.symplecticSubspace_le_orthogonal v.2, by simp⟩⟩⟩
  invFun w := ⟨spec.restrictData w.1, by
    obtain ⟨hwg, hwc⟩ := SubsystemCode.mem_stabilizerSymplectic_iff.mp w.2
    have hcent := (spec.mem_centralizerSymplectic_iff w.1).mp hwc
    have hmem : spec.bareLiftVec (spec.restrictData w.1) ∈
        spec.toPresentedSubsystemCode.toSubsystemCode.gaugeSymplectic :=
      hcent.2 ▸ hwg
    exact (spec.bareLiftVec_mem_gaugeSymplectic_iff _).mp hmem⟩
  map_add' _ _ := Subtype.ext (map_add spec.bareLiftVec _ _)
  map_smul' c _ := Subtype.ext (map_smul spec.bareLiftVec c _)
  left_inv v := Subtype.ext (spec.restrictData_bareLiftVec v.1)
  right_inv w := Subtype.ext
    (((spec.mem_centralizerSymplectic_iff w.1).mp
      (SubsystemCode.mem_stabilizerSymplectic_iff.mp w.2).2).2.symm)

/-- **Lemma `lem:bare`** (`main.tex`:921–944):
1. A wire-code Pauli operator `B` is a bare logical iff `dataPartOp B` is a nontrivial logical of
   `C.toStabilizerCode` and `B.symplecticVec = bareLiftVec (dataPartOp B).symplecticVec`.
2. `bareLiftOp` maps every nontrivial logical `L` of `C.toStabilizerCode` to a bare logical with
   pure-$X$ `copy` and `anc` components, and preserves commutation relations. -/
theorem bare_logical_structure (spec : WireCodeSpec C) :
    (∀ B : PauliOp (WireQubit spec),
      spec.toPresentedSubsystemCode.toSubsystemCode.IsBareLogical B ↔
        C.toStabilizerCode.IsNontrivialLogical (spec.dataPartOp B) ∧
        B.symplecticVec = spec.bareLiftVec (spec.dataPartOp B).symplecticVec) ∧
    (∀ L : PauliOp ι,
      C.toStabilizerCode.IsNontrivialLogical L →
        spec.toPresentedSubsystemCode.toSubsystemCode.IsBareLogical (spec.bareLiftOp L) ∧
        (∀ q p i, ((spec.bareLiftOp L).symplecticVec (.copy q p i)).2 = 0) ∧
        (∀ s e, ((spec.bareLiftOp L).symplecticVec (.anc s e)).2 = 0)) ∧
    (∀ L₁ L₂ : PauliOp ι,
      Commute (spec.bareLiftOp L₁) (spec.bareLiftOp L₂) ↔ Commute L₁ L₂) := by
  refine ⟨fun B ↦ ?_, fun L hL ↦ ?_, fun L₁ L₂ ↦ ?_⟩
  · rw [SubsystemCode.isBareLogical_iff, StabilizerCode.isNontrivialLogical_def,
      StabilizerCode.mem_centralizer_iff_mem_orthogonal, symplecticVec_dataPartOp,
      mem_centralizerSymplectic_iff]
    constructor
    · rintro ⟨⟨horth, heq⟩, hnotg⟩
      refine ⟨⟨horth, fun hS ↦ hnotg ?_⟩, heq⟩
      rw [heq]
      exact (spec.bareLiftVec_mem_gaugeSymplectic_iff _).mpr hS
    · rintro ⟨⟨horth, hnotS⟩, heq⟩
      refine ⟨⟨horth, heq⟩, fun hg ↦ hnotS ?_⟩
      rw [heq] at hg
      exact (spec.bareLiftVec_mem_gaugeSymplectic_iff _).mp hg
  · rw [StabilizerCode.isNontrivialLogical_def] at hL
    rw [SubsystemCode.isBareLogical_iff, symplecticVec_bareLiftOp]
    have horth := StabilizerCode.mem_centralizer_iff_mem_orthogonal.mp hL.1
    refine ⟨⟨(spec.mem_centralizerSymplectic_iff _).mpr ⟨by simpa using horth, by simp⟩,
      fun hg ↦ hL.2 ((spec.bareLiftVec_mem_gaugeSymplectic_iff _).mp hg)⟩,
      fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.commute_iff_symplecticInner_eq_zero,
      symplecticVec_bareLiftOp, symplecticVec_bareLiftOp, symplecticInner_bareLiftVec]

/-- **Corollary `cor:k`** (`main.tex`:946–952): the wire code encodes the exact same number of
logical qubits as the input stabilizer code, $k_{\mathrm{wire}} = k_{\mathrm{in}}$. -/
theorem numLogicalQubits_wireCode (spec : WireCodeSpec C) :
    spec.toPresentedSubsystemCode.toSubsystemCode.numLogicalQubits =
      C.toStabilizerCode.numLogicalQubits := by
  have h1 := spec.toPresentedSubsystemCode.toSubsystemCode.two_mul_numLogicalQubits
  have h2 := (SubsystemCode.ofStabilizerCode C.toStabilizerCode).two_mul_numLogicalQubits
  rw [SubsystemCode.numLogicalQubits_ofStabilizerCode] at h2
  have hcent_eq :
      (SubsystemCode.ofStabilizerCode C.toStabilizerCode).centralizerSymplectic =
        PauliOp.symplecticBilin.orthogonal C.toStabilizerCode.symplecticSubspace := by
    rw [SubsystemCode.centralizerSymplectic_eq, SubsystemCode.gaugeSymplectic_ofStabilizerCode]
  have hcent :
      Module.finrank (ZMod 2)
        spec.toPresentedSubsystemCode.toSubsystemCode.centralizerSymplectic =
      Module.finrank (ZMod 2)
        (SubsystemCode.ofStabilizerCode C.toStabilizerCode).centralizerSymplectic := by
    rw [hcent_eq]
    exact spec.centralizerSymplecticEquiv.symm.finrank_eq
  have hstab :
      Module.finrank (ZMod 2)
        spec.toPresentedSubsystemCode.toSubsystemCode.stabilizerSymplectic =
      Module.finrank (ZMod 2)
        (SubsystemCode.ofStabilizerCode C.toStabilizerCode).stabilizerSymplectic := by
    have hst_eq :
        (SubsystemCode.ofStabilizerCode C.toStabilizerCode).stabilizerSymplectic =
          C.toStabilizerCode.symplecticSubspace := by
      rw [SubsystemCode.stabilizerSymplectic_eq, SubsystemCode.gaugeSymplectic_ofStabilizerCode,
        SubsystemCode.centralizerSymplectic_eq, SubsystemCode.gaugeSymplectic_ofStabilizerCode,
        inf_eq_left.mpr C.toStabilizerCode.symplecticSubspace_le_orthogonal]
    rw [hst_eq]
    exact spec.stabilizerSymplecticEquiv.symm.finrank_eq
  omega

/-! ### Proof of Lemma `lem:d` (dressed distance lower bound) -/

end Properties

end WireCodeSpec

end Papers.arxiv_2410_10194
