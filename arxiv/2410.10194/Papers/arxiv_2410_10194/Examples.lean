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

public import Papers.arxiv_2410_10194.ScalingCorollaries
public import Papers.arxiv_2410_10194.UpperBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 1.4 Examples and Non-Degenerate Joint-Hypothesis Witnesses

This module formalizes the three concrete stabilizer-code examples from Section 1.4 of Baspin and
Williamson (*Wire Codes*, `arXiv:2410.10194`, `main.tex`:246–300) and uses them to instantiate
every headline theorem in this formalization unconditionally under standard Lean axioms (providing
concrete non-degenerate joint-hypothesis witnesses):

1. **Three-qubit repetition code** (`rep3Code`, `main.tex`:251–262): `[[3, 1, 1]]` stabilizer code
   with checks $ZZI, IZZ$, max weight $\omega = 2$, and max degree $\delta = 2$.
2. **Five-qubit code** (`fiveQubitCode`, `main.tex`:264–277): `[[5, 1, 3]]` stabilizer code with
   checks $XZZXI, IXZZX, XIXZZ, ZXIXZ$, max weight $\omega = 4$, and max degree $\delta = 4$.
3. **Shor's nine-qubit code** (`shor9Code`, `main.tex`:279–300): `[[9, 1, 3]]` stabilizer code with
   checks $XXXXXXIII, IIIXXXXXX$ and the six intra-block $ZZ$ checks, max weight $\omega = 6$, and
   max degree $\delta = 4$.
4. **Joint-hypothesis witnesses** (`witness_weight_reduction_fiveQubit`,
   `witness_weight_reduction_shor9`, `witness_wire_code_2d_fiveQubit`,
   `witness_wire_code_high_dim_fiveQubit`, `witness_expander_wire_code_fiveQubit`,
   `witness_bpt_and_multiblock_fiveQubit`, `witness_upper_bound_fiveQubit`): concrete
   non-degenerate instantiations of every main theorem across `WeightReduction`, `LatticeWireCodes`,
   `ScalingCorollaries`, and `UpperBound`.

## Main definitions

* `Papers.arxiv_2410_10194.rep3Code`: `[[3, 1, 1]]` repetition stabilizer code.
* `Papers.arxiv_2410_10194.fiveQubitCode`: `[[5, 1, 3]]` Laflamme–Miquel–Paz–Zurek code.
* `Papers.arxiv_2410_10194.shor9Code`: `[[9, 1, 3]]` Shor code.

## Main results

* `Papers.arxiv_2410_10194.rep3Code_params`, `Papers.arxiv_2410_10194.fiveQubitCode_params`,
  `Papers.arxiv_2410_10194.shor9Code_params`: exact `[[n, k, d]]`, weight, and degree theorems.
* Non-degenerate joint-hypothesis witnesses for all headline wire-code and upper-bound theorems.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 1.4
(lines 246–300).
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

/-! ### 1. General helpers for linearly independent involution check sets -/

/-- Helper: every `a : ZMod 2` is `0` or `1`. -/
private lemma ex_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Helper: `q ∈ P.support` iff `P.xVec q ≠ 0 ∨ P.zVec q ≠ 0` (kernel-reducible for explicit
`PauliOp.mk` terms). -/
private lemma mem_support_iff_xz {ι : Type*} [Fintype ι] (P : PauliOp ι) (q : ι) :
    q ∈ P.support ↔ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 := by
  rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, PauliOp.symplecticVec_apply]
  constructor
  · intro h; by_contra hall; push Not at hall; exact h (Prod.ext hall.1 hall.2)
  · rintro (hx | hz) h
    · exact hx (congrArg Prod.fst h)
    · exact hz (congrArg Prod.snd h)

/-- Helper: verify `(C.check s).weight ≤ ω` from an explicit support finset `S`. -/
private lemma check_weight_le_of_support_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {C : PresentedStabilizerCode ι κ} {s : κ} {S : Finset ι} {ω : ℕ}
    (hsup : ∀ q : ι, ((C.check s).xVec q ≠ 0 ∨ (C.check s).zVec q ≠ 0) ↔ q ∈ S)
    (hcard : S.card ≤ ω) : (C.check s).weight ≤ ω := by
  have heq : (C.check s).support = S := by
    ext q; rw [mem_support_iff_xz]; exact hsup q
  rw [PauliOp.weight_def, heq]
  exact hcard

/-- Helper: `List.finRange n` foldl sum equals `Finset.univ` sum over `Fin n`. -/
private lemma sum_fin_eq_foldl {n : ℕ} (f : Fin n → ZMod 2) :
    (∑ i : Fin n, f i) = (List.finRange n).foldl (fun acc i ↦ acc + f i) 0 := by
  have hfold : ∀ (L : List (Fin n)) (init : ZMod 2),
      L.foldl (fun acc i ↦ acc + f i) init = init + (L.map f).sum := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro init; simp
    | append_singleton L a ih =>
      intro init
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, add_assoc]
  rw [hfold, zero_add, Fin.sum_univ_def]

/-- Helper: kernel-reducible criterion for `PauliOp.symplecticInner` to vanish on `Fin n`. -/
private lemma symplecticInner_fin_eq_zero {n : ℕ} (P Q : PauliOp (Fin n))
    (h : (List.finRange n).foldl
      (fun acc q ↦ acc + (P.xVec q * Q.zVec q + P.zVec q * Q.xVec q)) (0 : ZMod 2) = 0) :
    PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 := by
  rw [PauliOp.symplecticInner_def]
  simp only [PauliOp.symplecticVec_apply]
  rwa [sum_fin_eq_foldl]

/-- Helper: if `x` and `z` have disjoint supports (`∀ q, z q * x q = 0`), then `⟨0, x, z⟩` is an
involution in `PauliOp ι`. -/
private lemma pauli_mul_self_of_disjoint {ι : Type*} [Fintype ι] (x z : ι → ZMod 2)
    (hdisj : ∀ q : ι, z q * x q = 0) :
    (⟨0, x, z⟩ : PauliOp ι) * ⟨0, x, z⟩ = 1 := by
  ext q
  · simp only [PauliOp.phase_mul, hdisj, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
      mul_zero, add_zero, PauliOp.phase_one]
  · simp only [PauliOp.xVec_mul, Pi.add_apply, PauliOp.xVec_one, Pi.zero_apply]
    rcases ex_zmod2_cases (x q) with h | h <;> (rw [h]; decide)
  · simp only [PauliOp.zVec_mul, Pi.add_apply, PauliOp.zVec_one, Pi.zero_apply]
    rcases ex_zmod2_cases (z q) with h | h <;> (rw [h]; decide)

/-- Helper: ordered finite product `∏_{i < m} (g i)^(c i).val` in `PauliOp ι` for a family of
pairwise-commuting involutions `g : Fin m → PauliOp ι`. -/
private def finCheckProd {ι : Type*} [Fintype ι] {m : ℕ} (g : Fin m → PauliOp ι)
    (c : Fin m → ZMod 2) : PauliOp ι :=
  (List.finRange m).foldl (fun acc i ↦ acc * if c i = 1 then g i else 1) 1

private lemma finCheckProd_comm {ι : Type*} [Fintype ι] {m : ℕ} (g : Fin m → PauliOp ι)
    (hcomm : ∀ i j, Commute (g i) (g j)) (i : Fin m) :
    ∀ (L : List (Fin m)) (c : Fin m → ZMod 2),
      Commute (L.foldl (fun acc j ↦ acc * if c j = 1 then g j else 1) 1) (g i) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _; exact Commute.one_left _
  | append_singleton L a ih =>
    intro c
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine (ih c).mul_left ?_
    split_ifs
    · exact hcomm a i
    · exact Commute.one_left _

private lemma finCheckProd_mul_aux {ι : Type*} [Fintype ι] {m : ℕ} (g : Fin m → PauliOp ι)
    (hcomm : ∀ i j, Commute (g i) (g j)) (hinv : ∀ i, g i * g i = 1) :
    ∀ (L : List (Fin m)) (c₁ c₂ : Fin m → ZMod 2),
      (L.foldl (fun acc j ↦ acc * if c₁ j = 1 then g j else 1) 1) *
      (L.foldl (fun acc j ↦ acc * if c₂ j = 1 then g j else 1) 1) =
      L.foldl (fun acc j ↦ acc * if (c₁ + c₂) j = 1 then g j else 1) 1 := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ _; simp
  | append_singleton L a ih =>
    intro c₁ c₂
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    set P₁ := L.foldl (fun acc j ↦ acc * if c₁ j = 1 then g j else 1) 1
    set P₂ := L.foldl (fun acc j ↦ acc * if c₂ j = 1 then g j else 1) 1
    set X₁ := if c₁ a = 1 then g a else 1
    set X₂ := if c₂ a = 1 then g a else 1
    have hX₁P₂ : Commute X₁ P₂ := by
      dsimp only [X₁]
      split_ifs
      · exact (finCheckProd_comm g hcomm a L c₂).symm
      · exact Commute.one_left _
    have hmul : (P₁ * X₁) * (P₂ * X₂) = (P₁ * P₂) * (X₁ * X₂) := by
      rw [mul_assoc P₁, ← mul_assoc X₁, hX₁P₂.eq, mul_assoc P₂, ← mul_assoc P₁]
    rw [hmul, ih c₁ c₂]
    congr 1
    dsimp only [X₁, X₂]
    rcases ex_zmod2_cases (c₁ a) with h1 | h1 <;> rcases ex_zmod2_cases (c₂ a) with h2 | h2 <;>
      simp only [Pi.add_apply, h1, h2]
    · simp
    · simp
    · simp
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp [h11, h01, hinv a]

private lemma finCheckProd_zero {ι : Type*} [Fintype ι] {m : ℕ} (g : Fin m → PauliOp ι) :
    finCheckProd g 0 = 1 := by
  unfold finCheckProd
  have h : ∀ L : List (Fin m),
      L.foldl (fun acc j ↦ acc * if (0 : Fin m → ZMod 2) j = 1 then g j else 1) 1 = 1 := by
    intro L
    induction L using List.reverseRecOn with
    | nil => rfl
    | append_singleton L a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp
  exact h _

private lemma finCheckProd_single {ι : Type*} [Fintype ι] {m : ℕ} (g : Fin m → PauliOp ι)
    (i : Fin m) :
    finCheckProd g (Pi.single (M := fun _ : Fin m ↦ ZMod 2) i (1 : ZMod 2)) = g i := by
  unfold finCheckProd
  let δi : Fin m → ZMod 2 := Pi.single (M := fun _ : Fin m ↦ ZMod 2) i (1 : ZMod 2)
  change (List.finRange m).foldl (fun acc j ↦ acc * if δi j = 1 then g j else 1) 1 = g i
  have h : ∀ (L : List (Fin m)), L.Nodup →
      L.foldl (fun acc j ↦ acc * if δi j = 1 then g j else 1) 1 =
        if i ∈ L then g i else 1 := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton L a ih =>
      intro hnd
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have haL : a ∉ L := fun h ↦
        (List.nodup_append.mp hnd).2.2 a h a (List.mem_singleton_self a) rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hndL]
      by_cases ha : a = i
      · subst ha
        have h1 : δi a = 1 := by simp [δi]
        simp [haL, h1]
      · have hne : δi a ≠ 1 := by
          have : δi a = 0 := Pi.single_eq_of_ne ha _
          rw [this]; decide
        simp [hne, Ne.symm ha]
  simpa using h (List.finRange m) (List.nodup_finRange m)

private lemma symplecticVec_finCheckProd {ι : Type*} [Fintype ι] {m : ℕ} (g : Fin m → PauliOp ι)
    (c : Fin m → ZMod 2) :
    (finCheckProd g c).symplecticVec = ∑ i : Fin m, c i • (g i).symplecticVec := by
  unfold finCheckProd
  have h : ∀ (L : List (Fin m)),
      (L.foldl (fun acc j ↦ acc * if c j = 1 then g j else 1) 1).symplecticVec =
        (L.map fun j ↦ c j • (g j).symplecticVec).sum := by
    intro L
    induction L using List.reverseRecOn with
    | nil => simp
    | append_singleton L a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, PauliOp.symplecticVec_mul, ih,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      congr 1
      rcases ex_zmod2_cases (c a) with ha | ha <;> simp [ha]
  rw [h, Fin.sum_univ_def]

/-- If `g : Fin m → PauliOp ι` are pairwise-commuting involutions whose binary symplectic vectors
are linearly independent over `ZMod 2`, then `-I` does not lie in `Subgroup.closure (Set.range g)`.
-/
private lemma negOne_notMem_of_linIndep {ι : Type*} [Fintype ι] {m : ℕ} (g : Fin m → PauliOp ι)
    (hcomm : ∀ i j, Commute (g i) (g j)) (hinv : ∀ i, g i * g i = 1)
    (hind : ∀ c : Fin m → ZMod 2, (∑ i : Fin m, c i • (g i).symplecticVec) = 0 → c = 0) :
    PauliOp.negOne ∉ Subgroup.closure (Set.range g) := by
  have hmem : ∀ P ∈ Subgroup.closure (Set.range g), ∃ c : Fin m → ZMod 2, P = finCheckProd g c := by
    intro P hP
    refine Subgroup.closure_induction
      (p := fun P _ ↦ ∃ c : Fin m → ZMod 2, P = finCheckProd g c) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single (M := fun _ : Fin m ↦ ZMod 2) i (1 : ZMod 2), (finCheckProd_single g i).symm⟩
    · exact ⟨0, (finCheckProd_zero g).symm⟩
    · rintro P Q _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, (finCheckProd_mul_aux g hcomm hinv (List.finRange m) c₁ c₂)⟩
    · rintro P _ ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      have hsq : finCheckProd g c * finCheckProd g c = 1 := by
        unfold finCheckProd
        rw [finCheckProd_mul_aux g hcomm hinv]
        have hcc : c + c = 0 := funext fun i ↦ by
          rcases ex_zmod2_cases (c i) with h | h
          · simp only [Pi.add_apply, h, Pi.zero_apply]; decide
          · simp only [Pi.add_apply, h, Pi.zero_apply]; decide
        rw [hcc]
        exact finCheckProd_zero g
      exact inv_eq_of_mul_eq_one_right hsq
  intro hneg
  obtain ⟨c, hc⟩ := hmem PauliOp.negOne hneg
  have hsymp : (∑ i : Fin m, c i • (g i).symplecticVec) = 0 := by
    rw [← symplecticVec_finCheckProd, ← hc, PauliOp.symplecticVec_negOne]
  have hc0 : c = 0 := hind c hsymp
  rw [hc0, finCheckProd_zero] at hc
  exact PauliOp.negOne_ne_one hc

/-- If the checks of `C : PresentedStabilizerCode ι (Fin m)` have linearly independent binary
symplectic vectors over `ZMod 2`, then `numLogicalQubits = |ι| - m`. -/
private lemma numLogicalQubits_of_linIndep {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (C : PresentedStabilizerCode ι (Fin m))
    (hind : ∀ c : Fin m → ZMod 2, (∑ i : Fin m, c i • (C.check i).symplecticVec) = 0 → c = 0) :
    C.toStabilizerCode.numLogicalQubits = Fintype.card ι - m := by
  have hli : LinearIndependent (ZMod 2) (fun i : Fin m ↦ (C.check i).symplecticVec) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    exact congrFun (hind c hc) i
  have hrk : Module.finrank (ZMod 2) C.toStabilizerCode.symplecticSubspace = m := by
    rw [C.symplecticSubspace_eq_span, finrank_span_eq_card hli, Fintype.card_fin]
  rw [StabilizerCode.numLogicalQubits_def, hrk]

/-- Helper: `L` is in `C.toStabilizerCode.centralizer` iff it commutes with every check `C.check s`.
-/
private lemma mem_centralizer_iff_comm_checks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {C : PresentedStabilizerCode ι κ} {L : PauliOp ι} :
    L ∈ C.toStabilizerCode.centralizer ↔
      ∀ s : κ, PauliOp.symplecticInner (C.check s).symplecticVec L.symplecticVec = 0 := by
  rw [StabilizerCode.mem_centralizer_iff_symplecticInner, C.symplecticSubspace_eq_span]
  constructor
  · intro h s
    exact h _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro h v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨s, rfl⟩; exact h s
    · simp [PauliOp.symplecticInner_def]
    · intro x y _ _ hx hy
      rw [← PauliOp.symplecticBilin_apply, map_add, LinearMap.add_apply,
        PauliOp.symplecticBilin_apply, PauliOp.symplecticBilin_apply, hx, hy, add_zero]
    · intro a x _ hx
      rw [← PauliOp.symplecticBilin_apply, map_smul, LinearMap.smul_apply,
        PauliOp.symplecticBilin_apply, hx, smul_zero]

/-- Helper: `v ∈ C.toStabilizerCode.symplecticSubspace` iff `v` is a `ZMod 2`-linear combination of
check symplectic vectors. -/
private lemma mem_symplecticSubspace_iff_exists_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {C : PresentedStabilizerCode ι κ} {v : ι → ZMod 2 × ZMod 2} :
    v ∈ C.toStabilizerCode.symplecticSubspace ↔
      ∃ c : κ → ZMod 2, (∑ s : κ, c s • (C.check s).symplecticVec) = v := by
  rw [C.symplecticSubspace_eq_span, Submodule.mem_span_range_iff_exists_fun]

/-- Helper: expand `∑ i : Fin 9, f i`. -/
private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ i : Fin 9, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_assoc]
  rfl

/-! ### 2. Three-qubit repetition code `[[3, 1, 1]]` (`main.tex`:251–262) -/

/-- Stabilizer checks `ZZI` and `IZZ` of the three-qubit repetition code. -/
private def rep3Check (s : Fin 2) : PauliOp (Fin 3) :=
  match s with
  | ⟨0, _⟩ => ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 0 ∨ q.val = 1 then 1 else 0⟩
  | ⟨1, _⟩ => ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 1 ∨ q.val = 2 then 1 else 0⟩

private lemma rep3Check_linIndep (c : Fin 2 → ZMod 2)
    (hc : (∑ s : Fin 2, c s • (rep3Check s).symplecticVec) = 0) : c = 0 := by
  have h0 := congrArg Prod.snd (congrFun hc 0)
  have h2 := congrArg Prod.snd (congrFun hc 2)
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Prod.snd_add,
    Prod.smul_snd, rep3Check, PauliOp.symplecticVec_apply, smul_eq_mul, Prod.snd_zero] at h0 h2
  norm_num at h0 h2
  funext s
  fin_cases s
  · exact h0
  · exact h2

/-- **Section 1.4.1** (`main.tex`:251–262): the `[[3, 1, 1]]` three-qubit repetition code with
stabilizer checks $ZZI$ and $IZZ$. -/
def rep3Code : PresentedStabilizerCode (Fin 3) (Fin 2) where
  check := rep3Check
  comm_check s₁ s₂ := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero]
    refine symplecticInner_fin_eq_zero _ _ ?_
    fin_cases s₁ <;> fin_cases s₂ <;> decide
  negOne_notMem := negOne_notMem_of_linIndep rep3Check
    (fun s₁ s₂ ↦ by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero]
      refine symplecticInner_fin_eq_zero _ _ ?_
      fin_cases s₁ <;> fin_cases s₂ <;> decide)
    (fun s ↦ by
      fin_cases s <;> exact pauli_mul_self_of_disjoint _ _ (fun q ↦ by fin_cases q <;> decide))
    rep3Check_linIndep

/-- Exact code parameters `[[3, 1, 1]]`, max weight `2`, max degree `2` for `rep3Code`. -/
theorem rep3Code_params :
    Fintype.card (Fin 3) = 3 ∧
    rep3Code.toStabilizerCode.numLogicalQubits = 1 ∧
    rep3Code.toStabilizerCode.minDist = 1 ∧
    rep3Code.HasMaxWeight 2 ∧
    rep3Code.HasMaxDegree 2 := by
  have hk : rep3Code.toStabilizerCode.numLogicalQubits = 1 := by
    have := numLogicalQubits_of_linIndep rep3Code rep3Check_linIndep
    simpa using this
  have hd : rep3Code.toStabilizerCode.minDist = 1 := by
    refine le_antisymm ?_ (rep3Code.toStabilizerCode.minDist_pos (by omega))
    let L : PauliOp (Fin 3) := ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 0 then 1 else 0⟩
    have hL : rep3Code.toStabilizerCode.IsNontrivialLogical L := by
      rw [StabilizerCode.isNontrivialLogical_def]
      refine ⟨mem_centralizer_iff_comm_checks.mpr fun s ↦ ?_, ?_⟩
      · refine symplecticInner_fin_eq_zero _ _ ?_
        fin_cases s <;> decide
      · rw [mem_symplecticSubspace_iff_exists_sum]
        rintro ⟨c, hc⟩
        have h0 := congrArg Prod.snd (congrFun hc 0)
        have h1 := congrArg Prod.snd (congrFun hc 1)
        have h2 := congrArg Prod.snd (congrFun hc 2)
        simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd,
          rep3Code, rep3Check, L, PauliOp.symplecticVec_apply, smul_eq_mul] at h0 h1 h2
        norm_num at h0 h1 h2
        rw [h0, h2, add_zero] at h1
        exact absurd h1 (by decide)
    have hwt : L.weight = 1 := by
      rw [PauliOp.weight_def]
      have hsup : L.support = {0} := by
        ext q; rw [mem_support_iff_xz]; fin_cases q <;> decide
      rw [hsup]; rfl
    exact (rep3Code.toStabilizerCode.minDist_le_weight hL).trans_eq hwt
  have hω : rep3Code.HasMaxWeight 2 := by
    rw [PresentedStabilizerCode.hasMaxWeight_iff]
    intro s
    fin_cases s
    · exact check_weight_le_of_support_eq (S := {0, 1}) (fun q ↦ by fin_cases q <;> decide)
        (by decide)
    · exact check_weight_le_of_support_eq (S := {1, 2}) (fun q ↦ by fin_cases q <;> decide)
        (by decide)
  have hδ : rep3Code.HasMaxDegree 2 := by
    rw [PresentedStabilizerCode.hasMaxDegree_iff]
    intro q
    rw [PresentedStabilizerCode.qubitDegree_eq]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  exact ⟨rfl, hk, hd, hω, hδ⟩

/-! ### 3. Five-qubit code `[[5, 1, 3]]` (`main.tex`:264–277) -/

/-- Stabilizer checks $XZZXI, IXZZX, XIXZZ, ZXIXZ$ of the five-qubit code. -/
private def fiveQubitCheck (s : Fin 4) : PauliOp (Fin 5) :=
  match s with
  | ⟨0, _⟩ => ⟨0, fun q ↦ if q.val = 0 ∨ q.val = 3 then 1 else 0,
                  fun q ↦ if q.val = 1 ∨ q.val = 2 then 1 else 0⟩
  | ⟨1, _⟩ => ⟨0, fun q ↦ if q.val = 1 ∨ q.val = 4 then 1 else 0,
                  fun q ↦ if q.val = 2 ∨ q.val = 3 then 1 else 0⟩
  | ⟨2, _⟩ => ⟨0, fun q ↦ if q.val = 0 ∨ q.val = 2 then 1 else 0,
                  fun q ↦ if q.val = 3 ∨ q.val = 4 then 1 else 0⟩
  | ⟨3, _⟩ => ⟨0, fun q ↦ if q.val = 1 ∨ q.val = 3 then 1 else 0,
                  fun q ↦ if q.val = 0 ∨ q.val = 4 then 1 else 0⟩

private lemma fiveQubitCheck_linIndep (c : Fin 4 → ZMod 2)
    (hc : (∑ s : Fin 4, c s • (fiveQubitCheck s).symplecticVec) = 0) : c = 0 := by
  have hz1 := congrArg Prod.snd (congrFun hc 1)
  have hx4 := congrArg Prod.fst (congrFun hc 4)
  have hx2 := congrArg Prod.fst (congrFun hc 2)
  have hz0 := congrArg Prod.snd (congrFun hc 0)
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, fiveQubitCheck, PauliOp.symplecticVec_apply,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hz1 hx4 hx2 hz0
  norm_num at hz1 hx4 hx2 hz0
  funext s
  fin_cases s
  · exact hz1
  · exact hx4
  · exact hx2
  · exact hz0

/-- **Section 1.4.2** (`main.tex`:264–277): the `[[5, 1, 3]]` five-qubit stabilizer code with checks
$XZZXI, IXZZX, XIXZZ, ZXIXZ$. -/
def fiveQubitCode : PresentedStabilizerCode (Fin 5) (Fin 4) where
  check := fiveQubitCheck
  comm_check s₁ s₂ := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero]
    refine symplecticInner_fin_eq_zero _ _ ?_
    fin_cases s₁ <;> fin_cases s₂ <;> decide
  negOne_notMem := negOne_notMem_of_linIndep fiveQubitCheck
    (fun s₁ s₂ ↦ by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero]
      refine symplecticInner_fin_eq_zero _ _ ?_
      fin_cases s₁ <;> fin_cases s₂ <;> decide)
    (fun s ↦ by
      fin_cases s <;> exact pauli_mul_self_of_disjoint _ _ (fun q ↦ by fin_cases q <;> decide))
    fiveQubitCheck_linIndep

/-- Kernel-decidable algebraic verification that the `[[5, 1, 3]]` parity-check equations have no
nonzero solution supported on any two qubits `{i, j}`. -/
private lemma fiveQubit_weight_le_two_eq_zero (i j : Fin 5) (xi zi xj zj : ZMod 2)
    (h0 : (if (0 : Fin 5) = i then zi else if (0 : Fin 5) = j then zj else 0) +
          (if (1 : Fin 5) = i then xi else if (1 : Fin 5) = j then xj else 0) +
          (if (2 : Fin 5) = i then xi else if (2 : Fin 5) = j then xj else 0) +
          (if (3 : Fin 5) = i then zi else if (3 : Fin 5) = j then zj else 0) = 0)
    (h1 : (if (1 : Fin 5) = i then zi else if (1 : Fin 5) = j then zj else 0) +
          (if (2 : Fin 5) = i then xi else if (2 : Fin 5) = j then xj else 0) +
          (if (3 : Fin 5) = i then xi else if (3 : Fin 5) = j then xj else 0) +
          (if (4 : Fin 5) = i then zi else if (4 : Fin 5) = j then zj else 0) = 0)
    (h2 : (if (2 : Fin 5) = i then zi else if (2 : Fin 5) = j then zj else 0) +
          (if (3 : Fin 5) = i then xi else if (3 : Fin 5) = j then xj else 0) +
          (if (4 : Fin 5) = i then xi else if (4 : Fin 5) = j then xj else 0) +
          (if (0 : Fin 5) = i then zi else if (0 : Fin 5) = j then zj else 0) = 0)
    (h3 : (if (3 : Fin 5) = i then zi else if (3 : Fin 5) = j then zj else 0) +
          (if (4 : Fin 5) = i then xi else if (4 : Fin 5) = j then xj else 0) +
          (if (0 : Fin 5) = i then xi else if (0 : Fin 5) = j then xj else 0) +
          (if (1 : Fin 5) = i then zi else if (1 : Fin 5) = j then zj else 0) = 0) :
    (∀ q : Fin 5, (if q = i then xi else if q = j then xj else 0) = 0 ∧
      (if q = i then zi else if q = j then zj else 0) = 0) := by
  revert i j xi zi xj zj h0 h1 h2 h3
  decide

/-- Exact code parameters `[[5, 1, 3]]`, max weight `4`, max degree `4`, and nonempty checks for
`fiveQubitCode`. -/
theorem fiveQubitCode_params :
    Fintype.card (Fin 5) = 5 ∧
    fiveQubitCode.toStabilizerCode.numLogicalQubits = 1 ∧
    fiveQubitCode.toStabilizerCode.minDist = 3 ∧
    fiveQubitCode.HasMaxWeight 4 ∧
    fiveQubitCode.HasMaxDegree 4 ∧
    (∀ s : Fin 4, (fiveQubitCode.check s).support.Nonempty) := by
  have hk : fiveQubitCode.toStabilizerCode.numLogicalQubits = 1 := by
    have := numLogicalQubits_of_linIndep fiveQubitCode fiveQubitCheck_linIndep
    simpa using this
  have hd : fiveQubitCode.toStabilizerCode.minDist = 3 := by
    refine le_antisymm ?_ ?_
    · -- Weight-3 nontrivial logical `I Y Y I X` (`x = (0,1,1,0,1)`, `z = (0,1,1,0,0)`).
      let L : PauliOp (Fin 5) :=
        ⟨0, fun q ↦ if q.val = 1 ∨ q.val = 2 ∨ q.val = 4 then 1 else 0,
            fun q ↦ if q.val = 1 ∨ q.val = 2 then 1 else 0⟩
      have hL : fiveQubitCode.toStabilizerCode.IsNontrivialLogical L := by
        rw [StabilizerCode.isNontrivialLogical_def]
        refine ⟨mem_centralizer_iff_comm_checks.mpr fun s ↦ ?_, ?_⟩
        · refine symplecticInner_fin_eq_zero _ _ ?_
          fin_cases s <;> decide
        · rw [mem_symplecticSubspace_iff_exists_sum]
          rintro ⟨c, hc⟩
          have hz1 := congrArg Prod.snd (congrFun hc 1)
          have hz0 := congrArg Prod.snd (congrFun hc 0)
          have hx3 := congrArg Prod.fst (congrFun hc 3)
          simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, fiveQubitCode, fiveQubitCheck, L,
            PauliOp.symplecticVec_apply, smul_eq_mul] at hz1 hz0 hx3
          norm_num at hz1 hz0 hx3
          rw [hz1, hz0, add_zero] at hx3
          exact absurd hx3 (by decide)
      have hwt : L.weight = 3 := by
        rw [PauliOp.weight_def]
        have hsup : L.support = {1, 2, 4} := by
          ext q; rw [mem_support_iff_xz]; fin_cases q <;> decide
        rw [hsup]; decide
      exact (fiveQubitCode.toStabilizerCode.minDist_le_weight hL).trans_eq hwt
    · -- No centralizer operator of weight `≤ 2` is nontrivial (in fact, all are `0`).
      rw [fiveQubitCode.toStabilizerCode.le_minDist_iff (by omega)]
      intro L hL
      rw [StabilizerCode.isNontrivialLogical_def] at hL
      by_contra hlt
      have hle2 : L.support.card ≤ 2 := by rw [← PauliOp.weight_def]; omega
      have hcov : ∃ i j : Fin 5, L.support ⊆ {i, j} := by
        rcases Finset.eq_empty_or_nonempty L.support with hemp | ⟨i, hi⟩
        · exact ⟨0, 0, by rw [hemp]; exact Finset.empty_subset _⟩
        · rcases Finset.eq_empty_or_nonempty (L.support.erase i) with hemp2 | ⟨j, hj⟩
          · refine ⟨i, i, fun q hq ↦ ?_⟩
            by_cases hqi : q = i
            · simp [hqi]
            · exfalso
              exact Finset.notMem_empty q (hemp2 ▸ Finset.mem_erase.mpr ⟨hqi, hq⟩)
          · refine ⟨i, j, fun q hq ↦ ?_⟩
            by_cases hqi : q = i
            · simp [hqi]
            · by_cases hqj : q = j
              · simp [hqj]
              · exfalso
                have h3 : ({i, j, q} : Finset (Fin 5)) ⊆ L.support := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact hi
                  · exact (Finset.mem_erase.mp hj).2
                  · exact hq
                have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                have hcard3 : ({i, j, q} : Finset (Fin 5)).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_singleton]
                  · simp [Ne.symm hqj]
                  · simp [hji.symm, Ne.symm hqi]
                have := Finset.card_le_card h3
                omega
      obtain ⟨i, j, hsub⟩ := hcov
      have hx_eq : ∀ q : Fin 5,
          L.xVec q = if q = i then L.xVec i else if q = j then L.xVec j else 0 := by
        intro q
        by_cases hqi : q = i
        · simp [hqi]
        · by_cases hqj : q = j
          · simp only [hqi, ↓reduceIte]; simp [hqj]
          · simp only [hqi, hqj, ↓reduceIte]
            have hnot : q ∉ L.support := fun hq ↦ by
              have := hsub hq; simp [hqi, hqj] at this
            by_contra hx
            exact hnot ((mem_support_iff_xz L q).mpr (Or.inl hx))
      have hz_eq : ∀ q : Fin 5,
          L.zVec q = if q = i then L.zVec i else if q = j then L.zVec j else 0 := by
        intro q
        by_cases hqi : q = i
        · simp [hqi]
        · by_cases hqj : q = j
          · simp only [hqi, ↓reduceIte]; simp [hqj]
          · simp only [hqi, hqj, ↓reduceIte]
            have hnot : q ∉ L.support := fun hq ↦ by
              have := hsub hq; simp [hqi, hqj] at this
            by_contra hz
            exact hnot ((mem_support_iff_xz L q).mpr (Or.inr hz))
      have hcomm := mem_centralizer_iff_comm_checks.mp hL.1
      have heq0 := hcomm 0
      have heq1 := hcomm 1
      have heq2 := hcomm 2
      have heq3 := hcomm 3
      simp only [PauliOp.symplecticInner_def, Fin.sum_univ_five, fiveQubitCode, fiveQubitCheck,
        PauliOp.symplecticVec_apply] at heq0 heq1 heq2 heq3
      norm_num at heq0 heq1 heq2 heq3
      have h0' : L.zVec 0 + L.xVec 1 + L.xVec 2 + L.zVec 3 = 0 := heq0
      have h1' : L.zVec 1 + L.xVec 2 + L.xVec 3 + L.zVec 4 = 0 := heq1
      have h2' : L.zVec 2 + L.xVec 3 + L.xVec 4 + L.zVec 0 = 0 := by rw [← heq2]; ring
      have h3' : L.zVec 3 + L.xVec 4 + L.xVec 0 + L.zVec 1 = 0 := by rw [← heq3]; ring
      rw [hz_eq 0, hx_eq 1, hx_eq 2, hz_eq 3] at h0'
      rw [hz_eq 1, hx_eq 2, hx_eq 3, hz_eq 4] at h1'
      rw [hz_eq 2, hx_eq 3, hx_eq 4, hz_eq 0] at h2'
      rw [hz_eq 3, hx_eq 4, hx_eq 0, hz_eq 1] at h3'
      have hall := fiveQubit_weight_le_two_eq_zero i j (L.xVec i) (L.zVec i) (L.xVec j) (L.zVec j)
        h0' h1' h2' h3'
      have hzero : L.symplecticVec = 0 := by
        ext q
        · rw [PauliOp.symplecticVec_apply, hx_eq q]; exact (hall q).1
        · rw [PauliOp.symplecticVec_apply, hz_eq q]; exact (hall q).2
      exact hL.2 (hzero ▸ fiveQubitCode.toStabilizerCode.symplecticSubspace.zero_mem)
  have hω : fiveQubitCode.HasMaxWeight 4 := by
    rw [PresentedStabilizerCode.hasMaxWeight_iff]
    intro s
    fin_cases s
    · exact check_weight_le_of_support_eq (S := {0, 1, 2, 3}) (fun q ↦ by fin_cases q <;> decide)
        (by decide)
    · exact check_weight_le_of_support_eq (S := {1, 2, 3, 4}) (fun q ↦ by fin_cases q <;> decide)
        (by decide)
    · exact check_weight_le_of_support_eq (S := {0, 2, 3, 4}) (fun q ↦ by fin_cases q <;> decide)
        (by decide)
    · exact check_weight_le_of_support_eq (S := {0, 1, 3, 4}) (fun q ↦ by fin_cases q <;> decide)
        (by decide)
  have hδ : fiveQubitCode.HasMaxDegree 4 := by
    rw [PresentedStabilizerCode.hasMaxDegree_iff]
    intro q
    rw [PresentedStabilizerCode.qubitDegree_eq]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hne : ∀ s : Fin 4, (fiveQubitCode.check s).support.Nonempty := fun s ↦ by
    fin_cases s
    · exact ⟨0, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨1, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨0, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨0, (mem_support_iff_xz _ _).mpr (by decide)⟩
  exact ⟨rfl, hk, hd, hω, hδ, hne⟩

/-! ### 4. Shor's nine-qubit code `[[9, 1, 3]]` (`main.tex`:279–300) -/

/-- The eight stabilizer checks of Shor's nine-qubit code (`main.tex`:282–293). -/
private def shor9Check (s : Fin 8) : PauliOp (Fin 9) :=
  match s with
  | ⟨0, _⟩ => ⟨0, fun q ↦ if q.val < 6 then 1 else 0, fun _ ↦ 0⟩
  | ⟨1, _⟩ => ⟨0, fun q ↦ if 3 ≤ q.val then 1 else 0, fun _ ↦ 0⟩
  | ⟨2, _⟩ => ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 0 ∨ q.val = 1 then 1 else 0⟩
  | ⟨3, _⟩ => ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 1 ∨ q.val = 2 then 1 else 0⟩
  | ⟨4, _⟩ => ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 3 ∨ q.val = 4 then 1 else 0⟩
  | ⟨5, _⟩ => ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 4 ∨ q.val = 5 then 1 else 0⟩
  | ⟨6, _⟩ => ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 6 ∨ q.val = 7 then 1 else 0⟩
  | ⟨7, _⟩ => ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 7 ∨ q.val = 8 then 1 else 0⟩

private lemma shor9Check_linIndep (c : Fin 8 → ZMod 2)
    (hc : (∑ s : Fin 8, c s • (shor9Check s).symplecticVec) = 0) : c = 0 := by
  have hx0 := congrArg Prod.fst (congrFun hc 0)
  have hx8 := congrArg Prod.fst (congrFun hc 8)
  have hz0 := congrArg Prod.snd (congrFun hc 0)
  have hz2 := congrArg Prod.snd (congrFun hc 2)
  have hz3 := congrArg Prod.snd (congrFun hc 3)
  have hz5 := congrArg Prod.snd (congrFun hc 5)
  have hz6 := congrArg Prod.snd (congrFun hc 6)
  have hz8 := congrArg Prod.snd (congrFun hc 8)
  simp only [Fin.sum_univ_eight, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, shor9Check, PauliOp.symplecticVec_apply,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hx0 hx8 hz0 hz2 hz3 hz5 hz6 hz8
  norm_num at hx0 hx8 hz0 hz2 hz3 hz5 hz6 hz8
  funext s
  fin_cases s
  · exact hx0
  · exact hx8
  · exact hz0
  · exact hz2
  · exact hz3
  · exact hz5
  · exact hz6
  · exact hz8

/-- **Section 1.4.3** (`main.tex`:279–300): Shor's `[[9, 1, 3]]` nine-qubit stabilizer code. -/
def shor9Code : PresentedStabilizerCode (Fin 9) (Fin 8) where
  check := shor9Check
  comm_check s₁ s₂ := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero]
    refine symplecticInner_fin_eq_zero _ _ ?_
    fin_cases s₁ <;> fin_cases s₂ <;> decide
  negOne_notMem := negOne_notMem_of_linIndep shor9Check
    (fun s₁ s₂ ↦ by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero]
      refine symplecticInner_fin_eq_zero _ _ ?_
      fin_cases s₁ <;> fin_cases s₂ <;> decide)
    (fun s ↦ by
      fin_cases s <;> exact pauli_mul_self_of_disjoint _ _ (fun q ↦ by fin_cases q <;> decide))
    shor9Check_linIndep

/-- Exact code parameters `[[9, 1, 3]]`, max weight `6`, max degree `4`, and nonempty checks for
`shor9Code`. -/
theorem shor9Code_params :
    Fintype.card (Fin 9) = 9 ∧
    shor9Code.toStabilizerCode.numLogicalQubits = 1 ∧
    shor9Code.toStabilizerCode.minDist = 3 ∧
    shor9Code.HasMaxWeight 6 ∧
    shor9Code.HasMaxDegree 4 ∧
    (∀ s : Fin 8, (shor9Code.check s).support.Nonempty) := by
  have hk : shor9Code.toStabilizerCode.numLogicalQubits = 1 := by
    have := numLogicalQubits_of_linIndep shor9Code shor9Check_linIndep
    simpa using this
  have hd : shor9Code.toStabilizerCode.minDist = 3 := by
    refine le_antisymm ?_ ?_
    · -- Weight-3 nontrivial logical `Z I I Z I I Z I I`.
      let L : PauliOp (Fin 9) :=
        ⟨0, fun _ ↦ 0, fun q ↦ if q.val = 0 ∨ q.val = 3 ∨ q.val = 6 then 1 else 0⟩
      have hL : shor9Code.toStabilizerCode.IsNontrivialLogical L := by
        rw [StabilizerCode.isNontrivialLogical_def]
        refine ⟨mem_centralizer_iff_comm_checks.mpr fun s ↦ ?_, ?_⟩
        · refine symplecticInner_fin_eq_zero _ _ ?_
          fin_cases s <;> decide
        · rw [mem_symplecticSubspace_iff_exists_sum]
          rintro ⟨c, hc⟩
          have hz0 := congrArg Prod.snd (congrFun hc 0)
          have hz1 := congrArg Prod.snd (congrFun hc 1)
          have hz2 := congrArg Prod.snd (congrFun hc 2)
          simp only [Fin.sum_univ_eight, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd,
            shor9Code, shor9Check, L, PauliOp.symplecticVec_apply, smul_eq_mul] at hz0 hz1 hz2
          norm_num at hz0 hz1 hz2
          rw [hz0, hz2, add_zero] at hz1
          exact absurd hz1 (by decide)
      have hwt : L.weight = 3 := by
        rw [PauliOp.weight_def]
        have hsup : L.support = {0, 3, 6} := by
          ext q; rw [mem_support_iff_xz]; fin_cases q <;> decide
        rw [hsup]; decide
      exact (shor9Code.toStabilizerCode.minDist_le_weight hL).trans_eq hwt
    · -- Conceptual block proof that every weight `≤ 2` centralizer operator is a stabilizer.
      rw [shor9Code.toStabilizerCode.le_minDist_iff (by omega)]
      intro L hL
      rw [StabilizerCode.isNontrivialLogical_def] at hL
      by_contra hlt
      have hle2 : L.support.card ≤ 2 := by rw [← PauliOp.weight_def]; omega
      have hcomm := mem_centralizer_iff_comm_checks.mp hL.1
      have h2 := hcomm 2; have h3 := hcomm 3; have h4 := hcomm 4
      have h5 := hcomm 5; have h6 := hcomm 6; have h7 := hcomm 7
      have h0 := hcomm 0; have h1 := hcomm 1
      simp only [PauliOp.symplecticInner_def, sum_fin_nine, shor9Code, shor9Check,
        PauliOp.symplecticVec_apply] at h0 h1 h2 h3 h4 h5 h6 h7
      norm_num at h0 h1 h2 h3 h4 h5 h6 h7
      have eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      have hx01 : L.xVec 0 = L.xVec 1 := eq_of_add_eq_zero _ _ h2
      have hx12 : L.xVec 1 = L.xVec 2 := eq_of_add_eq_zero _ _ h3
      have hx34 : L.xVec 3 = L.xVec 4 := eq_of_add_eq_zero _ _ h4
      have hx45 : L.xVec 4 = L.xVec 5 := eq_of_add_eq_zero _ _ h5
      have hx67 : L.xVec 6 = L.xVec 7 := eq_of_add_eq_zero _ _ h6
      have hx78 : L.xVec 7 = L.xVec 8 := eq_of_add_eq_zero _ _ h7
      have hx_block_zero : ∀ (a b c : Fin 9), a ≠ b → a ≠ c → b ≠ c →
          L.xVec a = L.xVec b → L.xVec b = L.xVec c → L.xVec a = 0 := by
        intro a b c hab hac hbc h1 h2
        rcases ex_zmod2_cases (L.xVec a) with ha0 | ha1
        · exact ha0
        · exfalso
          have hsub : ({a, b, c} : Finset (Fin 9)) ⊆ L.support := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rw [mem_support_iff_xz]
            rcases hq with rfl | rfl | rfl
            · exact Or.inl (by rw [ha1]; decide)
            · exact Or.inl (by rw [← h1, ha1]; decide)
            · exact Or.inl (by rw [← h2, ← h1, ha1]; decide)
          have hcard3 : ({a, b, c} : Finset (Fin 9)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hbc]
            · simp [hab, hac]
          have := Finset.card_le_card hsub
          omega
      have hx0 : L.xVec 0 = 0 :=
        hx_block_zero 0 1 2 (by decide) (by decide) (by decide) hx01 hx12
      have hx3 : L.xVec 3 = 0 :=
        hx_block_zero 3 4 5 (by decide) (by decide) (by decide) hx34 hx45
      have hx6 : L.xVec 6 = 0 :=
        hx_block_zero 6 7 8 (by decide) (by decide) (by decide) hx67 hx78
      have hx_all : ∀ q : Fin 9, L.xVec q = 0 := by
        intro q
        fin_cases q
        · exact hx0
        · exact hx01.symm.trans hx0
        · exact hx12.symm.trans (hx01.symm.trans hx0)
        · exact hx3
        · exact hx34.symm.trans hx3
        · exact hx45.symm.trans (hx34.symm.trans hx3)
        · exact hx6
        · exact hx67.symm.trans hx6
        · exact hx78.symm.trans (hx67.symm.trans hx6)
      -- Block `Z`-parities `p0 = p1 = p2` must all be `0` since `weight ≤ 2`.
      set p0 : ZMod 2 := L.zVec 0 + L.zVec 1 + L.zVec 2
      set p1 : ZMod 2 := L.zVec 3 + L.zVec 4 + L.zVec 5
      set p2 : ZMod 2 := L.zVec 6 + L.zVec 7 + L.zVec 8
      have hp01 : p0 = p1 := eq_of_add_eq_zero p0 p1 (by dsimp [p0, p1]; rw [← h0]; ring)
      have hp12 : p1 = p2 := eq_of_add_eq_zero p1 p2 (by dsimp [p1, p2]; rw [← h1]; ring)
      have hp0_zero : p0 = 0 := by
        rcases ex_zmod2_cases p0 with hp | hp
        · exact hp
        · exfalso
          have hex : ∀ (a b c : Fin 9), L.zVec a + L.zVec b + L.zVec c = 1 →
              ∃ q ∈ ({a, b, c} : Finset (Fin 9)), q ∈ L.support := by
            intro a b c hsum
            by_contra hall
            push Not at hall
            have hza : L.zVec a = 0 := by
              by_contra hz
              exact hall a (by simp) ((mem_support_iff_xz L a).mpr (Or.inr hz))
            have hzb : L.zVec b = 0 := by
              by_contra hz
              exact hall b (by simp) ((mem_support_iff_xz L b).mpr (Or.inr hz))
            have hzc : L.zVec c = 0 := by
              by_contra hz
              exact hall c (by simp) ((mem_support_iff_xz L c).mpr (Or.inr hz))
            simp [hza, hzb, hzc] at hsum
          obtain ⟨q₀, hq₀m, hq₀s⟩ := hex 0 1 2 hp
          obtain ⟨q₁, hq₁m, hq₁s⟩ := hex 3 4 5 (hp01.symm.trans hp)
          obtain ⟨q₂, hq₂m, hq₂s⟩ := hex 6 7 8 (hp12.symm.trans (hp01.symm.trans hp))
          have h01 : q₀ ≠ q₁ := by
            intro h; subst h
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq₀m hq₁m
            rcases hq₀m with rfl | rfl | rfl <;> simp at hq₁m
          have h02 : q₀ ≠ q₂ := by
            intro h; subst h
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq₀m hq₂m
            rcases hq₀m with rfl | rfl | rfl <;> simp at hq₂m
          have h12 : q₁ ≠ q₂ := by
            intro h; subst h
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁m hq₂m
            rcases hq₁m with rfl | rfl | rfl <;> simp at hq₂m
          have hsub : ({q₀, q₁, q₂} : Finset (Fin 9)) ⊆ L.support := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl <;> assumption
          have hcard3 : ({q₀, q₁, q₂} : Finset (Fin 9)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [h12]
            · simp [h01, h02]
          have := Finset.card_le_card hsub
          omega
      have hp1_zero : p1 = 0 := hp01.symm.trans hp0_zero
      have hp2_zero : p2 = 0 := hp12.symm.trans hp1_zero
      -- Express `L.symplecticVec` explicitly as a linear combination of the 6 `ZZ` checks!
      have hmem : L.symplecticVec ∈ shor9Code.toStabilizerCode.symplecticSubspace := by
        rw [mem_symplecticSubspace_iff_exists_sum]
        let c : Fin 8 → ZMod 2 := fun s ↦
          match s with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => 0
          | ⟨2, _⟩ => L.zVec 0
          | ⟨3, _⟩ => L.zVec 2
          | ⟨4, _⟩ => L.zVec 3
          | ⟨5, _⟩ => L.zVec 5
          | ⟨6, _⟩ => L.zVec 6
          | ⟨7, _⟩ => L.zVec 8
        refine ⟨c, ?_⟩
        have hz1_eq : L.zVec 0 + L.zVec 2 = L.zVec 1 := by
          have : ∀ a b c : ZMod 2, a + b + c = 0 → a + c = b := by decide
          exact this _ _ _ hp0_zero
        have hz4_eq : L.zVec 3 + L.zVec 5 = L.zVec 4 := by
          have : ∀ a b c : ZMod 2, a + b + c = 0 → a + c = b := by decide
          exact this _ _ _ hp1_zero
        have hz7_eq : L.zVec 6 + L.zVec 8 = L.zVec 7 := by
          have : ∀ a b c : ZMod 2, a + b + c = 0 → a + c = b := by decide
          exact this _ _ _ hp2_zero
        ext q
        · fin_cases q <;>
            simp [Fin.sum_univ_eight, shor9Code, shor9Check, c, hx_all]
        · fin_cases q <;>
            simp [Fin.sum_univ_eight, shor9Code, shor9Check, c, hz1_eq, hz4_eq, hz7_eq]
      exact hL.2 hmem
  have hω : shor9Code.HasMaxWeight 6 := by
    rw [PresentedStabilizerCode.hasMaxWeight_iff]
    intro s
    fin_cases s
    · exact check_weight_le_of_support_eq (S := {0, 1, 2, 3, 4, 5})
        (fun q ↦ by fin_cases q <;> decide) (by decide)
    · exact check_weight_le_of_support_eq (S := {3, 4, 5, 6, 7, 8})
        (fun q ↦ by fin_cases q <;> decide) (by decide)
    · exact check_weight_le_of_support_eq (S := {0, 1})
        (fun q ↦ by fin_cases q <;> decide) (by decide)
    · exact check_weight_le_of_support_eq (S := {1, 2})
        (fun q ↦ by fin_cases q <;> decide) (by decide)
    · exact check_weight_le_of_support_eq (S := {3, 4})
        (fun q ↦ by fin_cases q <;> decide) (by decide)
    · exact check_weight_le_of_support_eq (S := {4, 5})
        (fun q ↦ by fin_cases q <;> decide) (by decide)
    · exact check_weight_le_of_support_eq (S := {6, 7})
        (fun q ↦ by fin_cases q <;> decide) (by decide)
    · exact check_weight_le_of_support_eq (S := {7, 8})
        (fun q ↦ by fin_cases q <;> decide) (by decide)
  have hδ : shor9Code.HasMaxDegree 4 := by
    rw [PresentedStabilizerCode.hasMaxDegree_iff]
    intro q
    rw [PresentedStabilizerCode.qubitDegree_eq]
    have hiff : ∀ s : Fin 8,
        q ∈ (shor9Code.check s).support ↔
          (shor9Code.check s).xVec q ≠ 0 ∨ (shor9Code.check s).zVec q ≠ 0 :=
      fun s ↦ mem_support_iff_xz _ _
    simp_rw [hiff]
    fin_cases q <;> decide
  have hne : ∀ s : Fin 8, (shor9Code.check s).support.Nonempty := fun s ↦ by
    fin_cases s
    · exact ⟨0, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨3, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨0, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨1, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨3, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨4, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨6, (mem_support_iff_xz _ _).mpr (by decide)⟩
    · exact ⟨7, (mem_support_iff_xz _ _).mpr (by decide)⟩
  exact ⟨rfl, hk, hd, hω, hδ, hne⟩

/-! ### 5. Unconditional non-degenerate joint-hypothesis witnesses for all headline theorems -/

/-- Non-degenerate witness instantiating `wire_code_weight_reduction` (`thm:WeightReduction`) on
the `[[5, 1, 3]]` code: produces a weight-3, degree-3 subsystem code with `n_wire ≤ 45`, `k = 1`,
and `1 ≤ d_wire`. -/
theorem witness_weight_reduction_fiveQubit :
    let spec := weightReductionSpec fiveQubitCode
    let W := spec.toPresentedSubsystemCode
    Fintype.card (WireQubit spec) ≤ 45 ∧
    W.toSubsystemCode.numLogicalQubits = 1 ∧
    1 ≤ W.toSubsystemCode.minDist ∧
    W.HasMaxWeight 3 ∧
    W.HasMaxMultiQubitDegree 3 := by
  obtain ⟨_, hk, hd, hω, hδ, _⟩ := fiveQubitCode_params
  have h := wire_code_weight_reduction fiveQubitCode hω (by decide) hδ
  refine ⟨by simpa using h.1, hk ▸ h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  have h3 : 3 ≤ 4 *
      (weightReductionSpec fiveQubitCode).toPresentedSubsystemCode.toSubsystemCode.minDist :=
    hd ▸ h.2.2.1
  omega

/-- Non-degenerate witness instantiating `wire_code_weight_reduction` (`thm:WeightReduction`) on
Shor's `[[9, 1, 3]]` code: produces a weight-3, degree-3 subsystem code with `n_wire ≤ 81`, `k = 1`,
and `1 ≤ d_wire`. -/
theorem witness_weight_reduction_shor9 :
    let spec := weightReductionSpec shor9Code
    let W := spec.toPresentedSubsystemCode
    Fintype.card (WireQubit spec) ≤ 81 ∧
    W.toSubsystemCode.numLogicalQubits = 1 ∧
    1 ≤ W.toSubsystemCode.minDist ∧
    W.HasMaxWeight 3 ∧
    W.HasMaxMultiQubitDegree 3 := by
  obtain ⟨_, hk, hd, hω, hδ, _⟩ := shor9Code_params
  have h := wire_code_weight_reduction shor9Code hω (by decide) hδ
  refine ⟨by simpa using h.1, hk ▸ h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  have h3 : 3 ≤ 6 *
      (weightReductionSpec shor9Code).toPresentedSubsystemCode.toSubsystemCode.minDist :=
    hd ▸ h.2.2.1
  omega

/-- Non-degenerate witness instantiating `wire_code_2d` (`thm:2d-wire-codes`) on `fiveQubitCode`. -/
theorem witness_wire_code_2d_fiveQubit :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ') (loc : ι' → GridVertex 1 25 4),
      Cwire.toSubsystemCode.numLogicalQubits = 1 ∧
      1 ≤ Cwire.toSubsystemCode.minDist ∧
      Cwire.IsLocalOnGraph (gridGraph 1 25 4) loc 15 ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  obtain ⟨_, hk, hd, hω, hδ, _⟩ := fiveQubitCode_params
  obtain ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, _, _, hkw, hdw, hloc, hwt, hdeg⟩ :=
    wire_code_2d fiveQubitCode hω (by decide) hδ
  refine ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, hk ▸ hkw, by omega, hloc, hwt, hdeg⟩

/-- Non-degenerate witness instantiating `wire_code_high_dim` (`thm:wire-codes`, $D = 3, m = 3$) on
`fiveQubitCode`. -/
theorem witness_wire_code_high_dim_fiveQubit :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ')
      (loc : ι' → GridVertex 2 3 (thompsonConst 3 * 3)),
      Cwire.toSubsystemCode.numLogicalQubits = 1 ∧
      1 ≤ Cwire.toSubsystemCode.minDist ∧
      Cwire.IsLocalOnGraph (gridGraph 2 3 (thompsonConst 3 * 3)) loc 128 ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  obtain ⟨_, hk, hd, hω, hδ, _⟩ := fiveQubitCode_params
  obtain ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, _, _, hkw, hdw, hloc, hwt, hdeg⟩ :=
    wire_code_high_dim fiveQubitCode (D := 3) (m := 3) (by decide) (by decide)
      (by decide) (by decide) hω (by decide) hδ
  refine ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, hk ▸ hkw, by omega, hloc, hwt, hdeg⟩

/-- Non-degenerate witness instantiating `expander_wire_code_of_routable`
(`thm:expander-wire-codes`) on `(⊤ : SimpleGraph (Fin 9))` with `fiveQubitCode`. -/
theorem witness_expander_wire_code_fiveQubit :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ') (loc : ι' → Fin 9),
      Cwire.toSubsystemCode.numLogicalQubits = 1 ∧
      1 ≤ Cwire.toSubsystemCode.minDist ∧
      Cwire.IsLocalOnGraph (⊤ : SimpleGraph (Fin 9)) loc 162 ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  obtain ⟨_, hk, hd, hω, hδ, _⟩ := fiveQubitCode_params
  have hΔ : ∀ v : Fin 9,
      (Finset.univ.filter fun u : Fin 9 ↦
        (⊤ : SimpleGraph (Fin 9)).Adj v u).card ≤ 8 := fun v ↦ by
    have hsub : (Finset.univ.filter fun u : Fin 9 ↦ (⊤ : SimpleGraph (Fin 9)).Adj v u) ⊆
        Finset.univ.erase v := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.symm, Finset.mem_univ u⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, _, hkw, hdw, hloc, hwt, hdeg⟩ :=
    expander_wire_code_of_routable hΔ (isCongestionRoutable_top (V := Fin 9) Finset.univ)
      fiveQubitCode (by simp) hω (by decide) hδ
  refine ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, hk ▸ hkw, by omega, hloc, hwt, hdeg⟩

/-- Non-degenerate witness instantiating `wire_code_multiblock_bpt_saturation` (and thus
`cor:SubsystemBPTSaturation`) on `fiveQubitCode` ($D = 3$, $B = 2$). -/
theorem witness_bpt_and_multiblock_fiveQubit :
    ∃ (W H n_blk : ℕ) (ι' κ' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Ctot : PresentedSubsystemCode ι' κ') (loc : ι' → GridVertex 2 W H),
      Fintype.card ι' = 2 * n_blk ∧
      Ctot.toSubsystemCode.numLogicalQubits = 2 ∧
      1 ≤ Ctot.toSubsystemCode.minDist ∧
      Ctot.IsLocalOnGraph (gridGraph 2 W H) loc (wireDimDensityConst 3 4 4) ∧
      Ctot.HasMaxWeight 3 ∧
      Ctot.HasMaxMultiQubitDegree 3 := by
  obtain ⟨_, hk, hd, hω, hδ, hne⟩ := fiveQubitCode_params
  obtain ⟨W, H, n_blk, ι', κ', hFi, hDi, hFk, Ctot, loc, hcard, hkt, hdt, _, _, hloc, hwt, hdeg⟩ :=
    wire_code_multiblock_bpt_saturation fiveQubitCode (D := 3) (B := 2) (r_k := 1 / 5)
      (r_d := 3 / 5) (by decide) (by decide) (by decide) hω (by decide) hδ (by decide) hne
      (by norm_num) (by norm_num) (by simp [hk]) (by simp [hd])
  refine ⟨W, H, n_blk, ι', κ', hFi, hDi, hFk, Ctot, loc,
    hcard, by omega, by omega, hloc, hwt, hdeg⟩

/-- Non-degenerate witness instantiating `subsystem_code_expander_subgraph_bound`
(`cor:bound-subsystem`, `UpperBound.lean`) on the complete graph over the wire code of
`fiveQubitCode` (`k = 1`, `d ≥ 1`, `n ≥ 5`). -/
theorem witness_upper_bound_fiveQubit :
    let spec := weightReductionSpec fiveQubitCode
    let V := WireQubit spec
    ∃ H : Finset (Finset V),
      (H : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ H, (1 : ℝ) / 3 ≤ U.card) ∧
      (1 : ℝ) / 2 ≤ ∑ U ∈ H, (U.card : ℝ) ∧
      (∀ U ∈ H, IsInducedExpander (⊤ : SimpleGraph V) U
        ((1 : ℝ) / (4 * partitioningConst * Real.log (Fintype.card V) * Fintype.card V))) := by
  intro spec V
  let W := spec.toPresentedSubsystemCode
  have hw := witness_weight_reduction_fiveQubit
  have hloc : W.IsLocalOnGraph (⊤ : SimpleGraph V) id 1 := by
    rw [PresentedSubsystemCode.isLocalOnGraph_iff]
    refine ⟨fun v ↦ ?_, fun _ q₁ _ q₂ _ ↦ ?_⟩
    · have hf : (Finset.univ.filter fun q : V ↦ id q = v) = {v} := by
        ext q; simp
      rw [hf, Finset.card_singleton]
    · by_cases h : q₁ = q₂
      · exact Or.inl h
      · exact Or.inr h
  have hn5 : 5 ≤ Fintype.card V := by
    have hinj : Function.Injective (WireQubit.data (spec := spec)) :=
      fun _ _ h ↦ WireQubit.data.inj h
    simpa using Fintype.card_le_of_injective _ hinj
  have h := subsystem_code_expander_subgraph_bound (⊤ : SimpleGraph V) W hloc (by omega)
  obtain ⟨H, hdisj, hsz, hsum, hexp⟩ := h
  have hk1 : W.toSubsystemCode.numLogicalQubits = 1 := hw.2.1
  have hd1 : (1 : ℝ) ≤ (W.toSubsystemCode.minDist : ℝ) := by exact_mod_cast hw.2.2.1
  refine ⟨H, hdisj, fun U hU ↦ ?_, ?_, ?_⟩
  · have := hsz U hU; linarith
  · simpa [hk1] using hsum
  · simpa [hk1] using hexp

end Papers.arxiv_2410_10194

end
