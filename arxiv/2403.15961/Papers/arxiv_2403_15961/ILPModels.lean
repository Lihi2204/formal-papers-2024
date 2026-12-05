module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Faber, Adalat Jabrayilov, Petra
   Mutzel, "SAT Encoding of Partial Ordering Models for Graph Coloring Problems",
   arXiv:2403.15961, https://arxiv.org/abs/2403.15961. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15961.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Linear Programming Models for GCP and BCP

This module formalizes all six integer linear programming (ILP) models from Sections 2.1 and 3.2
of Faber, Jabrayilov, and Mutzel (`arXiv:2403.15961`, `main.tex`,
lines 345–507 and 740–806):

* Assignment models: `ASS-I` (`AssILPFeasible`, `AssILPFullFeasible`) for GCP and `ASS-I-B`
  (`AssBCPILPFeasible`) for BCP.
* Partial-ordering models: `POP-I` (`PopILPFeasible`, `PopILPFullFeasible`) for GCP and `POP-I-B`
  (`PopBCPILPFeasible`) for BCP.
* Hybrid partial-ordering models: `POPH-I` (`PopHILPFeasible`) for GCP and `POPH-I-B`
  (`PopHBCPILPFeasible`) for BCP.

## Main results

* `assILP_sound_of_noIsolated` and `assILP_complete`: soundness (on graphs without isolated
  vertices) and completeness (with symmetry breaking) of `ASS-I`.
* `assBCPILP_iff_bandwidthColorable`: exact equivalence of `ASS-I-B` with `BandwidthColorable`.
* `popILP_iff_colorable` and `popHILP_iff_colorable`: exact equivalence of `POP-I` and `POPH-I`
  (with symmetry breaking) with `SimpleGraph.Colorable`.
* `popBCPILP_iff_bandwidthColorable` and `popHBCPILP_iff_bandwidthColorable`: exact equivalence of
  the new partial-ordering models `POP-I-B` and `POPH-I-B` with `BandwidthColorable`.
* `assSymBreak_implies_popAsym` and `popAsym_implies_popAsymSimplified`: derivation of the
  partial-ordering symmetry-breaking inequalities (`eq:weakAsym_POP`, `eq:Asymm_POP`,
  `eq:Asymm_POP2`) from (`eq:Asymm_ASS1`)–(`eq:Asymm_ASS2`).
-/

public section

namespace Papers.arxiv_2403_15961

/-! ### Binary Variables and Partial-Ordering Helpers -/

/-- A 0-1 integer variable constraint `z ∈ {0, 1}`. -/
def IsBinary (z : ℤ) : Prop := z = 0 ∨ z = 1

/-- Case elimination for `IsBinary`. -/
theorem IsBinary.zero_or_one {z : ℤ} (h : IsBinary z) : z = 0 ∨ z = 1 := h

/-- `0` is binary. -/
theorem IsBinary.zero : IsBinary 0 := Or.inl rfl

/-- `1` is binary. -/
theorem IsBinary.one : IsBinary 1 := Or.inr rfl

/-- A binary integer that is not `1` must be `0`. -/
theorem IsBinary.eq_zero_of_ne_one {z : ℤ} (h : IsBinary z) (hne : z ≠ 1) : z = 0 :=
  h.resolve_right hne

/-- A binary integer is at least `0`. -/
theorem IsBinary.nonneg {z : ℤ} (h : IsBinary z) : 0 ≤ z := by
  rcases h with rfl | rfl <;> decide

/-- A binary integer is at most `1`. -/
theorem IsBinary.le_one {z : ℤ} (h : IsBinary z) : z ≤ 1 := by
  rcases h with rfl | rfl <;> decide

/-- Boundary extension of partial-ordering variables `y_{v, j}` to all `j : ℤ`:
`y_{v, j} := 1` for `j < 1` and `y_{v, j} := 0` for `j > H` (`main.tex:753`). Here 1-based
color `j ∈ {1, ..., H}` maps to 0-based index `⟨(j - 1).toNat, _⟩ : Fin H`. -/
def popExt {V : Type*} {H : ℕ} (y : V → Fin H → ℤ) (v : V) (j : ℤ) : ℤ :=
  if h1 : j < 1 then 1
  else if h2 : (H : ℤ) < j then 0
  else y v ⟨(j - 1).toNat, by omega⟩

/-- `popExt y v j = 1` for `j < 1`. -/
@[simp]
theorem popExt_of_lt_one {V : Type*} {H : ℕ} (y : V → Fin H → ℤ) (v : V) {j : ℤ} (hj : j < 1) :
    popExt y v j = 1 := by
  simp [popExt, hj]

/-- `popExt y v j = 0` for `j > H`. -/
@[simp]
theorem popExt_of_gt {V : Type*} {H : ℕ} (y : V → Fin H → ℤ) (v : V) {j : ℤ}
    (hj : (H : ℤ) < j) : popExt y v j = 0 := by
  have h1 : ¬ (j < 1) := by omega
  simp [popExt, h1, hj]

/-- `popExt y v (i + 1) = y v i` for `i : Fin H`. -/
@[simp]
theorem popExt_succ_fin {V : Type*} {H : ℕ} (y : V → Fin H → ℤ) (v : V) (i : Fin H) :
    popExt y v ((i.val : ℤ) + 1) = y v i := by
  have hi := i.isLt
  have h1 : ¬ ((i.val : ℤ) + 1 < 1) := by omega
  have h2 : ¬ ((H : ℤ) < (i.val : ℤ) + 1) := by omega
  simp only [popExt, h1, h2, ↓reduceDIte]
  congr 1
  exact Fin.ext (by change ((i.val : ℤ) + 1 - 1).toNat = i.val; omega)

/-- `popExt y v i = y v (i - 1)` for `i : Fin H` with `0 < i.val`. -/
theorem popExt_fin_of_pos {V : Type*} {H : ℕ} (y : V → Fin H → ℤ) (v : V) (i : Fin H)
    (hi : 0 < i.val) : popExt y v (i.val : ℤ) = y v ⟨i.val - 1, by omega⟩ := by
  have hlt := i.isLt
  have h1 : ¬ ((i.val : ℤ) < 1) := by omega
  have h2 : ¬ ((H : ℤ) < (i.val : ℤ)) := by omega
  simp only [popExt, h1, h2, ↓reduceDIte]
  congr 1
  exact Fin.ext (by change ((i.val : ℤ) - 1).toNat = i.val - 1; omega)

/-- `popExt` preserves binarity. -/
theorem popExt_isBinary {V : Type*} {H : ℕ} {y : V → Fin H → ℤ}
    (hy : ∀ v i, IsBinary (y v i)) (v : V) (j : ℤ) : IsBinary (popExt y v j) := by
  unfold popExt
  split_ifs
  · exact IsBinary.one
  · exact IsBinary.zero
  · exact hy v _

/-- The partial-ordering indicator variables `y_{v, i} = 1[i < c(v)]` induced by a coloring
`c : V → Fin H`. -/
def popOfColor {V : Type*} {H : ℕ} (c : V → Fin H) (v : V) (i : Fin H) : ℤ :=
  if i.val < (c v).val then 1 else 0

/-- Evaluation of `popOfColor`. -/
theorem popOfColor_eq_ite {V : Type*} {H : ℕ} (c : V → Fin H) (v : V) (i : Fin H) :
    popOfColor c v i = if i.val < (c v).val then 1 else 0 := by rfl

/-- The assignment indicator variables `x_{v, i} = 1[c(v) = i]` induced by a coloring
`c : V → Fin H`. -/
def assOfColor {V : Type*} {H : ℕ} (c : V → Fin H) (v : V) (i : Fin H) : ℤ :=
  if c v = i then 1 else 0

/-- The 0-based color index decoded from a partial-ordering vector `y v`: the number of indices
`i : Fin H` with `y v i = 1`. Represents 1-based color `popCount y v + 1`. -/
def popCount {V : Type*} {H : ℕ} (y : V → Fin H → ℤ) (v : V) : ℕ :=
  (Finset.univ.filter fun i : Fin H ↦ y v i = 1).card

/-- Partial-ordering domain validity for a single vertex vector `f : Fin H → ℤ`: binary values,
non-increasing (`POP-ILP:b`), and `f H = 0` (`POP-ILP:a`). -/
structure IsPopVec {H : ℕ} (f : Fin H → ℤ) : Prop where
  /-- Every entry is binary (`POP-ILP:f`). -/
  binary : ∀ i : Fin H, IsBinary (f i)
  /-- The last entry vanishes (`POP-ILP:a`: `y_{v, H} = 0`). -/
  last_zero : ∀ hH : 0 < H, f ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ = 0
  /-- Entries are non-increasing (`POP-ILP:b`: `y_{v, i} - y_{v, i+1} ≥ 0`). -/
  antitone : ∀ (i : Fin H) (hi : i.val + 1 < H), f ⟨i.val + 1, hi⟩ ≤ f i

private lemma antitone_fin_of_step {H : ℕ} {f : Fin H → ℤ}
    (hstep : ∀ (i : Fin H) (hi : i.val + 1 < H), f ⟨i.val + 1, hi⟩ ≤ f i)
    {i j : Fin H} (hij : i ≤ j) : f j ≤ f i := by
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  have hab : a ≤ b := hij
  clear hij
  revert hb
  refine Nat.le_induction (m := a) (fun _ ↦ le_rfl) (fun k hak ih hk ↦ ?_) b hab
  have hlt : k < H := by omega
  exact le_trans (hstep ⟨k, hlt⟩ hk) (ih hlt)

/-- Entries of an `IsPopVec` are antitone in the `Fin H` order. -/
theorem IsPopVec.anti {H : ℕ} {f : Fin H → ℤ} (hf : IsPopVec f) {i j : Fin H} (hij : i ≤ j) :
    f j ≤ f i :=
  antitone_fin_of_step hf.antitone hij

/-- For an `IsPopVec` with `0 < H`, the count of ones is strictly less than `H`. -/
theorem IsPopVec.count_lt {H : ℕ} {f : Fin H → ℤ} (hf : IsPopVec f) (hH : 0 < H) :
    (Finset.univ.filter fun i : Fin H ↦ f i = 1).card < H := by
  have hnot : (⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ : Fin H) ∉
      Finset.univ.filter (fun i : Fin H ↦ f i = 1) := by
    simp [hf.last_zero hH]
  have hss : Finset.univ.filter (fun i : Fin H ↦ f i = 1) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun heq ↦ by
      rw [heq] at hnot
      exact hnot (Finset.mem_univ _)
  simpa using Finset.card_lt_card hss

private lemma card_fin_filter_lt {H m : ℕ} (hm : m ≤ H) :
    (Finset.univ.filter fun j : Fin H ↦ j.val < m).card = m := by
  have hbij : (Finset.univ.filter fun j : Fin H ↦ j.val < m).card = (Finset.range m).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro a _ b _ h; exact Fin.ext h
    · intro r hr
      have hlt : r < m := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_of_lt_of_le hlt hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- An `IsPopVec` is a threshold vector: `f i = 1 ↔ i.val < card {j | f j = 1}`. -/
theorem IsPopVec.eq_one_iff {H : ℕ} {f : Fin H → ℤ} (hf : IsPopVec f) (i : Fin H) :
    f i = 1 ↔ i.val < (Finset.univ.filter fun j : Fin H ↦ f j = 1).card := by
  have hiLt := i.isLt
  let S := Finset.univ.filter fun j : Fin H ↦ f j = 1
  have hdown : ∀ {a b : Fin H}, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases hf.binary a with h0 | h1
    · have := hf.anti hab; omega
    · exact h1
  constructor
  · intro hi
    have hsub : (Finset.univ.filter fun j : Fin H ↦ j.val < i.val + 1) ⊆ S := fun j hj ↦
      hdown (Fin.le_def.mpr (Nat.le_of_lt_succ (Finset.mem_filter.mp hj).2)) (by simp [S, hi])
    have hle := Finset.card_le_card hsub
    rw [card_fin_filter_lt (by omega)] at hle
    exact Nat.lt_of_succ_le hle
  · intro hlt
    by_contra hne
    have hi0 : f i = 0 := (hf.binary i).resolve_right hne
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin H ↦ j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      push Not at hge
      have := hdown hge hj
      simp [S, hi0] at this
    have hle := Finset.card_le_card hsub
    rw [card_fin_filter_lt (by omega)] at hle
    exact not_lt_of_ge hle hlt

/-- For an `IsPopVec` `y v` with `0 < H`, `popCount y v < H`. -/
theorem popCount_lt {V : Type*} {H : ℕ} {y : V → Fin H → ℤ} {v : V}
    (hy : IsPopVec (y v)) (hH : 0 < H) : popCount y v < H :=
  hy.count_lt hH

/-- Threshold characterization of `y v i = 1` in terms of `popCount y v`. -/
theorem eq_one_iff_lt_popCount {V : Type*} {H : ℕ} {y : V → Fin H → ℤ} {v : V}
    (hy : IsPopVec (y v)) (i : Fin H) : y v i = 1 ↔ i.val < popCount y v :=
  hy.eq_one_iff i

/-- The sum of entries of an `IsPopVec` equals the count of ones. -/
theorem IsPopVec.sum_eq_card {H : ℕ} {f : Fin H → ℤ} (hf : IsPopVec f) :
    ∑ i : Fin H, f i = ((Finset.univ.filter fun i : Fin H ↦ f i = 1).card : ℤ) := by
  have h1 : ∀ i : Fin H, f i = if f i = 1 then 1 else 0 := fun i ↦ by
    rcases hf.binary i with h | h <;> rw [h] <;> decide
  calc ∑ i : Fin H, f i
      = ∑ i : Fin H, (if f i = 1 then (1 : ℤ) else 0) := Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = ((Finset.univ.filter fun i : Fin H ↦ f i = 1).card : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]

/-- For an `IsPopVec` `y v` with `0 < H`, the extended variable `popExt y v j` equals
`if j < popCount y v + 1 then 1 else 0` for every integer `j : ℤ`. -/
theorem popExt_eq_ite {V : Type*} {H : ℕ} {y : V → Fin H → ℤ} {v : V}
    (hy : IsPopVec (y v)) (hH : 0 < H) (j : ℤ) :
    popExt y v j = if j < (popCount y v : ℤ) + 1 then 1 else 0 := by
  have hlt : popCount y v < H := hy.count_lt hH
  unfold popExt
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rfl
  · have hm : (j - 1).toNat < popCount y v := by omega
    exact (hy.eq_one_iff ⟨(j - 1).toNat, by omega⟩).mpr hm
  · have hm : ¬ (j - 1).toNat < popCount y v := by omega
    have hne : y v ⟨(j - 1).toNat, by omega⟩ ≠ 1 := fun h ↦
      hm ((hy.eq_one_iff ⟨(j - 1).toNat, by omega⟩).mp h)
    exact (hy.binary _).resolve_right hne

/-- The vector `popOfColor c v` is always a valid `IsPopVec`. -/
theorem isPopVec_popOfColor {V : Type*} {H : ℕ} (c : V → Fin H) (v : V) :
    IsPopVec (popOfColor c v) where
  binary i := by unfold popOfColor; split_ifs <;> simp [IsBinary]
  last_zero hH := by
    unfold popOfColor
    have hcv := (c v).isLt
    have hnot : ¬ (H - 1 < (c v).val) := by omega
    simp [hnot]
  antitone i hi := by
    unfold popOfColor
    have hiLt := i.isLt
    change (if i.val + 1 < (c v).val then (1 : ℤ) else 0) ≤ if i.val < (c v).val then 1 else 0
    split_ifs <;> omega

/-- Decoding `popOfColor c` via `popCount` recovers `(c v).val`. -/
theorem popCount_popOfColor {V : Type*} {H : ℕ} (c : V → Fin H) (v : V) :
    popCount (popOfColor c) v = (c v).val := by
  unfold popCount popOfColor
  have hfilt : (Finset.univ.filter fun i : Fin H ↦ (if i.val < (c v).val then (1 : ℤ) else 0) = 1) =
      Finset.univ.filter fun i : Fin H ↦ i.val < (c v).val := by
    ext i; simp
  rw [hfilt]
  exact card_fin_filter_lt (le_of_lt (c v).isLt)

/-- Key algebraic identity for `POPBCP-ILP` (`main.tex:748-757`): for valid partial-ordering
vectors `y u`, `y v` and edge distance `d ≥ 1`, the inequality
`y_{u, i-1} - y_{u, i} + y_{v, i-d} - y_{v, i+d-1} ≤ 1` holds for all `i ∈ Fin H` if and only if
`|c(u) - c(v)| ≥ d`. -/
theorem popBCP_edge_iff {V : Type*} {H : ℕ} {y : V → Fin H → ℤ} {u v : V}
    (hyu : IsPopVec (y u)) (hyv : IsPopVec (y v)) (hH : 0 < H) {d : ℕ} (hd : 1 ≤ d) :
    (∀ i : Fin H,
      popExt y u (i.val : ℤ) - popExt y u ((i.val : ℤ) + 1) +
        popExt y v ((i.val : ℤ) + 1 - d) - popExt y v ((i.val : ℤ) + d) ≤ 1) ↔
    d ≤ Nat.dist (popCount y u) (popCount y v) := by
  have hterm : ∀ i : Fin H,
      (popExt y u (i.val : ℤ) - popExt y u ((i.val : ℤ) + 1) +
        popExt y v ((i.val : ℤ) + 1 - d) - popExt y v ((i.val : ℤ) + d) ≤ 1) ↔
      (popCount y u = i.val → d ≤ Nat.dist (popCount y v) i.val) := by
    intro i
    rw [popExt_eq_ite hyu hH, popExt_eq_ite hyu hH, popExt_eq_ite hyv hH, popExt_eq_ite hyv hH]
    simp only [Nat.dist]
    split_ifs <;> omega
  simp_rw [hterm]
  constructor
  · intro h
    have hlt : popCount y u < H := hyu.count_lt hH
    have hspec := h ⟨popCount y u, hlt⟩ rfl
    simpa [Nat.dist_comm] using hspec
  · intro hdist i heq
    rw [← heq, Nat.dist_comm]
    exact hdist

/-! ### Variable Transformation (`POP-ASS1`, `POP-ASS2`) and Symmetry-Breaking Constraints -/

/-- Exact variable relation (`POP-ASS1` and `POP-ASS2`, `main.tex:464-465`) between assignment
variables `x_{v, i}` and partial-ordering variables `y_{v, i}`. -/
structure PopAssLink {V : Type*} {H : ℕ} (x y : V → Fin H → ℤ) : Prop where
  /-- `x_{v, 1} = 1 - y_{v, 1}` (`POP-ASS1`). -/
  first : ∀ (v : V) (hH : 0 < H), x v ⟨0, hH⟩ = 1 - y v ⟨0, hH⟩
  /-- `x_{v, i} = y_{v, i-1} - y_{v, i}` for `i = 2, ..., H` (`POP-ASS2`). -/
  step : ∀ (v : V) (i : Fin H) (hi : 0 < i.val),
    x v i = y v ⟨i.val - 1, by omega⟩ - y v i

/-- Under `PopAssLink`, `x v i = popExt y v i.val - popExt y v (i.val + 1)` for all `i : Fin H`. -/
theorem PopAssLink.eq_popExt_sub {V : Type*} {H : ℕ} {x y : V → Fin H → ℤ}
    (hlink : PopAssLink x y) (v : V) (i : Fin H) :
    x v i = popExt y v (i.val : ℤ) - popExt y v ((i.val : ℤ) + 1) := by
  by_cases hi : i.val = 0
  · have hH : 0 < H := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi0 : i = ⟨0, hH⟩ := Fin.ext hi
    rw [hi0, hlink.first v hH, popExt_succ_fin]
    have h0 : popExt y v ((⟨0, hH⟩ : Fin H).val : ℤ) = 1 := popExt_of_lt_one y v (by simp)
    rw [h0]
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
    rw [hlink.step v i hpos, popExt_fin_of_pos y v i hpos, popExt_succ_fin]

/-- `assOfColor c` and `popOfColor c` satisfy `PopAssLink`. -/
theorem popAssLink_ofColor {V : Type*} {H : ℕ} (c : V → Fin H) :
    PopAssLink (assOfColor c) (popOfColor c) where
  first v hH := by
    unfold assOfColor popOfColor
    change (if c v = ⟨0, hH⟩ then (1 : ℤ) else 0) = 1 - if 0 < (c v).val then 1 else 0
    split_ifs with h1 h2
    · exfalso
      have : (c v).val = 0 := congrArg Fin.val h1
      omega
    · rfl
    · rfl
    · exfalso; exact h1 (Fin.ext (by change (c v).val = 0; omega))
  step v i hi := by
    unfold assOfColor popOfColor
    have hiLt := i.isLt
    change (if c v = i then (1 : ℤ) else 0) =
      (if i.val - 1 < (c v).val then 1 else 0) - (if i.val < (c v).val then 1 else 0)
    split_ifs with h1 h2 h3
    · exfalso; rw [h1] at h3; omega
    · rfl
    · exfalso; rw [h1] at h2; omega
    · exfalso; rw [h1] at h2; omega
    · rfl
    · exfalso; exact h1 (Fin.ext (by omega))
    · exfalso; omega
    · rfl

/-- Mendez-Diaz & Zabala symmetry-breaking constraints (`eq:Asymm_ASS1` and `eq:Asymm_ASS2`,
`main.tex:367-368`) for assignment variables on `V = Fin n`. -/
structure AssSymBreak {n H : ℕ} (x : Fin n → Fin H → ℤ) : Prop where
  /-- `x_{v, i} = 0` for all `i > v` (`eq:Asymm_ASS1`). -/
  upper : ∀ (v : Fin n) (i : Fin H), v.val < i.val → x v i = 0
  /-- `x_{v, i} ≤ ∑_{u = i - 1}^{v - 1} x_{u, i - 1}` for `v ∈ V \ {1, |V|}`, `i = 2, ..., H`
  (`eq:Asymm_ASS2`). -/
  predecessor : ∀ (v : Fin n), 0 < v.val → v.val + 1 < n →
    ∀ (i : Fin H) (hi : 0 < i.val),
      x v i ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
        x u ⟨i.val - 1, by omega⟩

/-- Weak partial-ordering symmetry-breaking constraint (`eq:weakAsym_POP`, `main.tex:472`):
`y_{v, v} = 0` for all `v ∈ {1, ..., min(|V|, H)}`. -/
def PopWeakAsym {n H : ℕ} (y : Fin n → Fin H → ℤ) : Prop :=
  ∀ (v : Fin n) (hv : v.val < H), y v ⟨v.val, hv⟩ = 0

/-- Constructor for `PopWeakAsym`. -/
theorem PopWeakAsym.of_forall {n H : ℕ} {y : Fin n → Fin H → ℤ}
    (h : ∀ (v : Fin n) (hv : v.val < H), y v ⟨v.val, hv⟩ = 0) : PopWeakAsym y := h

/-- Elimination for `PopWeakAsym`. -/
theorem PopWeakAsym.apply {n H : ℕ} {y : Fin n → Fin H → ℤ} (h : PopWeakAsym y)
    (v : Fin n) (hv : v.val < H) : y v ⟨v.val, hv⟩ = 0 := h v hv

/-- Partial-ordering symmetry-breaking inequality (`eq:Asymm_POP`, `main.tex:474`):
`y_{v, i} ≤ ∑_{u = i-1}^{v-1} (y_{u, i-1} - y_{u, i})` for `v ∈ V \ {1, |V|}`, `i = 2, ..., H`. -/
def PopAsym {n H : ℕ} (y : Fin n → Fin H → ℤ) : Prop :=
  ∀ (v : Fin n), 0 < v.val → v.val + 1 < n →
    ∀ (i : Fin H) (hi : 0 < i.val),
      y v i ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
        (y u ⟨i.val - 1, by omega⟩ - y u i)

/-- Simplified partial-ordering symmetry-breaking inequality (`eq:Asymm_POP2`, `main.tex:650`):
`y_{v, i} ≤ ∑_{u = i-1}^{v-1} y_{u, i-1}` for `v ∈ V \ {1, |V|}`, `i = 2, ..., H`. -/
def PopAsymSimplified {n H : ℕ} (y : Fin n → Fin H → ℤ) : Prop :=
  ∀ (v : Fin n), 0 < v.val → v.val + 1 < n →
    ∀ (i : Fin H) (hi : 0 < i.val),
      y v i ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
        y u ⟨i.val - 1, by omega⟩

/-- Constructor for `PopAsymSimplified`. -/
theorem PopAsymSimplified.of_forall {n H : ℕ} {y : Fin n → Fin H → ℤ}
    (h : ∀ (v : Fin n), 0 < v.val → v.val + 1 < n →
      ∀ (i : Fin H) (hi : 0 < i.val),
        y v i ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
          y u ⟨i.val - 1, by omega⟩) : PopAsymSimplified y := h

/-- Elimination for `PopAsymSimplified`. -/
theorem PopAsymSimplified.apply {n H : ℕ} {y : Fin n → Fin H → ℤ} (h : PopAsymSimplified y)
    (v : Fin n) (hv1 : 0 < v.val) (hv2 : v.val + 1 < n) (i : Fin H) (hi : 0 < i.val) :
    y v i ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
      y u ⟨i.val - 1, by omega⟩ := h v hv1 hv2 i hi

/-- Every canonical coloring produces `assOfColor` satisfying `AssSymBreak`. -/
theorem assSymBreak_of_canonical {n H : ℕ} {c : Fin n → Fin H} (hc : IsCanonicalColoring c) :
    AssSymBreak (assOfColor c) where
  upper v i hvi := by
    have hle := hc.color_le_vertex v
    unfold assOfColor
    split_ifs with heq
    · exfalso; rw [heq] at hle; omega
    · rfl
  predecessor v _ _ i hi := by
    have hiLt := i.isLt
    unfold assOfColor
    by_cases hcv : c v = i
    · simp only [hcv, ↓reduceIte]
      have hlt : (⟨i.val - 1, by omega⟩ : Fin H) < c v := by
        rw [hcv]; exact Fin.lt_def.mpr (by change i.val - 1 < i.val; omega)
      obtain ⟨u, hu_ge, hu_lt, hcu⟩ := hc.exists_earlier_color hlt
      have hu_mem : u ∈ Finset.univ.filter
          (fun w : Fin n ↦ i.val - 1 ≤ w.val ∧ w.val < v.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ge, hu_lt⟩
      have hnonneg : ∀ w ∈ Finset.univ.filter
          (fun w : Fin n ↦ i.val - 1 ≤ w.val ∧ w.val < v.val),
          (0 : ℤ) ≤ if c w = ⟨i.val - 1, by omega⟩ then 1 else 0 := fun _ _ ↦ by
        split_ifs <;> norm_num
      have hle := Finset.single_le_sum hnonneg hu_mem
      simpa [hcu] using hle
    · simp only [hcv, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- Every canonical coloring produces `popOfColor` satisfying `PopWeakAsym`. -/
theorem popWeakAsym_of_canonical {n H : ℕ} {c : Fin n → Fin H} (hc : IsCanonicalColoring c) :
    PopWeakAsym (popOfColor c) := by
  intro v hv
  have hle := hc.color_le_vertex v
  unfold popOfColor
  change (if v.val < (c v).val then (1 : ℤ) else 0) = 0
  split_ifs <;> omega

/-- Every canonical coloring produces `popOfColor` satisfying `PopAsym` (`eq:Asymm_POP`). -/
theorem popAsym_of_canonical {n H : ℕ} {c : Fin n → Fin H} (hc : IsCanonicalColoring c) :
    PopAsym (popOfColor c) := by
  intro v _ _ i hi
  have hiLt := i.isLt
  unfold popOfColor
  by_cases hlt : i.val < (c v).val
  · simp only [hlt, ↓reduceIte]
    obtain ⟨u, hu_ge, hu_lt, hcu⟩ := hc.exists_earlier_color (Fin.lt_def.mpr hlt)
    have hu_mem : u ∈ Finset.univ.filter
        (fun w : Fin n ↦ i.val - 1 ≤ w.val ∧ w.val < v.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega, hu_lt⟩
    have hnonneg : ∀ w ∈ Finset.univ.filter
        (fun w : Fin n ↦ i.val - 1 ≤ w.val ∧ w.val < v.val),
        (0 : ℤ) ≤ (if (⟨i.val - 1, by omega⟩ : Fin H).val < (c w).val then 1 else 0) -
          (if i.val < (c w).val then 1 else 0) := fun _ _ ↦ by
      change (0 : ℤ) ≤ (if i.val - 1 < (c _).val then 1 else 0) -
        (if i.val < (c _).val then 1 else 0)
      split_ifs <;> omega
    have hle := Finset.single_le_sum hnonneg hu_mem
    have hval : (if (⟨i.val - 1, by omega⟩ : Fin H).val < (c u).val then (1 : ℤ) else 0) -
        (if i.val < (c u).val then 1 else 0) = 1 := by
      rw [hcu]; change (if i.val - 1 < i.val then (1 : ℤ) else 0) -
        (if i.val < i.val then 1 else 0) = 1
      split_ifs <;> omega
    linarith
  · simp only [hlt, ↓reduceIte]
    refine Finset.sum_nonneg fun w _ ↦ ?_
    change (0 : ℤ) ≤ (if i.val - 1 < (c w).val then 1 else 0) - (if i.val < (c w).val then 1 else 0)
    split_ifs <;> omega

/-- `PopAsym` (`eq:Asymm_POP`) implies `PopAsymSimplified` (`eq:Asymm_POP2`) for nonnegative
`y` (`main.tex:474, 650`). -/
theorem popAsym_implies_popAsymSimplified {n H : ℕ} {y : Fin n → Fin H → ℤ}
    (hy : ∀ v, IsPopVec (y v)) (hasym : PopAsym y) : PopAsymSimplified y := by
  intro v hv1 hv2 i hi
  calc y v i
      ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
          (y u ⟨i.val - 1, by omega⟩ - y u i) := hasym v hv1 hv2 i hi
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
          y u ⟨i.val - 1, by omega⟩ := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rcases (hy u).binary i with h | h <;> linarith

/-- Under `PopAssLink`, `AssSymBreak` (`eq:Asymm_ASS1`–`eq:Asymm_ASS2`) implies `PopWeakAsym`
(`eq:weakAsym_POP`, `main.tex:472`). -/
theorem assSymBreak_implies_popWeakAsym {n H : ℕ} {x y : Fin n → Fin H → ℤ}
    (hy : ∀ v, IsPopVec (y v)) (hlink : PopAssLink x y) (hsym : AssSymBreak x) :
    PopWeakAsym y := by
  intro v hv
  have hH : 0 < H := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
  have hcount : popCount y v ≤ v.val := by
    by_contra hgt
    push Not at hgt
    have hlt : popCount y v < H := (hy v).count_lt hH
    let c : Fin H := ⟨popCount y v, hlt⟩
    have hxv : x v c = 1 := by
      rw [hlink.eq_popExt_sub v c, popExt_eq_ite (hy v) hH, popExt_eq_ite (hy v) hH]
      change (if (popCount y v : ℤ) < (popCount y v : ℤ) + 1 then (1 : ℤ) else 0) -
        (if (popCount y v : ℤ) + 1 < (popCount y v : ℤ) + 1 then 1 else 0) = 1
      split_ifs <;> omega
    have h0 : x v c = 0 := hsym.upper v c hgt
    omega
  have hne : y v ⟨v.val, hv⟩ ≠ 1 := fun h ↦ by
    have := ((hy v).eq_one_iff ⟨v.val, hv⟩).mp h
    change v.val < popCount y v at this
    omega
  exact ((hy v).binary _).resolve_right hne

/-- Under `PopAssLink`, `AssSymBreak` implies `PopAsym` (`eq:Asymm_POP`, `main.tex:474`). -/
theorem assSymBreak_implies_popAsym {n H : ℕ} {x y : Fin n → Fin H → ℤ}
    (hy : ∀ v, IsPopVec (y v)) (hlink : PopAssLink x y) (hsym : AssSymBreak x) :
    PopAsym y := by
  intro v hv1 hv2 i hi
  have hiLt := i.isLt
  have hH : 0 < H := Nat.lt_of_le_of_lt (Nat.zero_le _) hiLt
  have hweak : PopWeakAsym y := assSymBreak_implies_popWeakAsym hy hlink hsym
  by_cases hyvi : y v i = 1
  · rw [hyvi]
    have hcv_gt : i.val < popCount y v := ((hy v).eq_one_iff i).mp hyvi
    suffices hwalk : ∀ (d : ℕ) (w : Fin n),
        w.val ≤ v.val → popCount y w = i.val + d →
        ∃ u : Fin n, i.val ≤ u.val ∧ u.val ≤ w.val ∧
          (d = 0 ∨ u.val < w.val) ∧ popCount y u = i.val by
      obtain ⟨u, hu_ge, hu_le, hstrict, hcu⟩ :=
        hwalk (popCount y v - i.val) v le_rfl (by omega)
      have hu_lt : u.val < v.val := by
        rcases hstrict with h0 | hlt
        · omega
        · exact hlt
      have hu_mem : u ∈ Finset.univ.filter
          (fun w : Fin n ↦ i.val - 1 ≤ w.val ∧ w.val < v.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega, hu_lt⟩
      have hnonneg : ∀ w ∈ Finset.univ.filter
          (fun w : Fin n ↦ i.val - 1 ≤ w.val ∧ w.val < v.val),
          (0 : ℤ) ≤ y w ⟨i.val - 1, by omega⟩ - y w i := fun w _ ↦ by
        have := (hy w).anti (show (⟨i.val - 1, by omega⟩ : Fin H) ≤ i from
          Fin.le_def.mpr (by change i.val - 1 ≤ i.val; omega))
        linarith
      have hle := Finset.single_le_sum hnonneg hu_mem
      have hy1 : y u ⟨i.val - 1, by omega⟩ = 1 :=
        ((hy u).eq_one_iff ⟨i.val - 1, by omega⟩).mpr (by change i.val - 1 < popCount y u; omega)
      have hy0 : y u i = 0 := by
        have hne : y u i ≠ 1 := fun h ↦ by
          have := ((hy u).eq_one_iff i).mp h; change i.val < popCount y u at this; omega
        exact ((hy u).binary i).resolve_right hne
      linarith
    intro d
    induction d with
    | zero =>
      intro w _ hcw
      have hge : i.val ≤ w.val := by
        by_contra hlt
        push Not at hlt
        have hwH : w.val < H := by omega
        have hw0 : y w ⟨w.val, hwH⟩ = 0 := hweak w hwH
        have hw1 : y w ⟨w.val, hwH⟩ = 1 :=
          ((hy w).eq_one_iff ⟨w.val, hwH⟩).mpr (by change w.val < popCount y w; omega)
        omega
      exact ⟨w, hge, le_rfl, Or.inl rfl, hcw⟩
    | succ d ih =>
      intro w hwv hcw
      have hw_lt_n : w.val + 1 < n := by omega
      have hcw_lt_H : popCount y w < H := (hy w).count_lt hH
      have hw_pos : 0 < w.val := by
        by_contra h0
        have hw0 : w.val = 0 := by omega
        have hy0 : y w ⟨0, hH⟩ = 0 := by
          have := hweak w (by omega)
          simpa [hw0] using this
        have hy1 : y w ⟨0, hH⟩ = 1 :=
          ((hy w).eq_one_iff ⟨0, hH⟩).mpr (by change 0 < popCount y w; omega)
        omega
      let cw : Fin H := ⟨popCount y w, hcw_lt_H⟩
      have hxw : x w cw = 1 := by
        rw [hlink.eq_popExt_sub w cw, popExt_eq_ite (hy w) hH, popExt_eq_ite (hy w) hH]
        change (if (popCount y w : ℤ) < (popCount y w : ℤ) + 1 then (1 : ℤ) else 0) -
          (if (popCount y w : ℤ) + 1 < (popCount y w : ℤ) + 1 then 1 else 0) = 1
        split_ifs <;> omega
      have hpred := hsym.predecessor w hw_pos hw_lt_n cw (by change 0 < popCount y w; omega)
      rw [hxw] at hpred
      have hex : ∃ u ∈ Finset.univ.filter
          (fun u : Fin n ↦ cw.val - 1 ≤ u.val ∧ u.val < w.val),
          0 < x u ⟨cw.val - 1, by omega⟩ := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ u ∈ Finset.univ.filter
            (fun u : Fin n ↦ cw.val - 1 ≤ u.val ∧ u.val < w.val),
            x u ⟨cw.val - 1, by omega⟩ ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨u, hu_mem, hxu_pos⟩ := hex
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
      have hcu : popCount y u = i.val + d := by
        rw [hlink.eq_popExt_sub u ⟨cw.val - 1, by omega⟩,
          popExt_eq_ite (hy u) hH, popExt_eq_ite (hy u) hH] at hxu_pos
        change 0 < (if ((cw.val - 1 : ℕ) : ℤ) < (popCount y u : ℤ) + 1 then (1 : ℤ) else 0) -
          (if ((cw.val - 1 : ℕ) : ℤ) + 1 < (popCount y u : ℤ) + 1 then 1 else 0) at hxu_pos
        have hcw_val : cw.val = i.val + d + 1 := hcw
        split_ifs at hxu_pos <;> omega
      obtain ⟨u', hu'_ge, hu'_le, _, hcu'⟩ := ih u (by omega) hcu
      exact ⟨u', hu'_ge, by omega, Or.inr (by omega), hcu'⟩
  · have hyvi0 : y v i = 0 := ((hy v).binary i).resolve_right hyvi
    rw [hyvi0]
    exact Finset.sum_nonneg fun u _ ↦ by
      have := (hy u).anti (show (⟨i.val - 1, by omega⟩ : Fin H) ≤ i from
        Fin.le_def.mpr (by change i.val - 1 ≤ i.val; omega))
      linarith

/-! ### 1. Assignment ILP Model (`ASS-I`, `main.tex:348-377`) -/

/-- Base assignment ILP constraints (`ASS-ILP:a`–`ASS-ILP:c`, `mz:cp1`, `mz:cp2`,
`main.tex:351-355`). -/
structure AssILPFeasible {V : Type*} (G : SimpleGraph V) (H : ℕ)
    (x : V → Fin H → ℤ) (w : Fin H → ℤ) : Prop where
  /-- Every vertex receives exactly one color (`ASS-ILP:a`). -/
  assign : ∀ v : V, ∑ i : Fin H, x v i = 1
  /-- Adjacent vertices do not share a color, and used colors set `w_i = 1` (`ASS-ILP:b`). -/
  edge : ∀ {u v : V}, G.Adj u v → ∀ i : Fin H, x u i + x v i ≤ w i
  /-- `w_i ≤ ∑_{v ∈ V} x_{v, i}` (`mz:cp1`). -/
  used_le : ∀ [Fintype V] (i : Fin H), w i ≤ ∑ v : V, x v i
  /-- `w_i ≤ w_{i-1}` for `i = 2, ..., H` (`mz:cp2`). -/
  used_antitone : ∀ (i : Fin H) (hi : 0 < i.val), w i ≤ w ⟨i.val - 1, by omega⟩
  /-- `x_{v, i} ∈ {0, 1}` (`ASS-ILP:c`). -/
  x_bin : ∀ v : V, ∀ i : Fin H, IsBinary (x v i)
  /-- `w_i ∈ {0, 1}` (`ASS-ILP:c`). -/
  w_bin : ∀ i : Fin H, IsBinary (w i)

/-- Full assignment ILP model `ASS-I` (`main.tex:375-377`): base constraints plus symmetry-breaking
(`eq:Asymm_ASS1`)–(`eq:Asymm_ASS2`). -/
structure AssILPFullFeasible {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℕ)
    (x : Fin n → Fin H → ℤ) (w : Fin H → ℤ) : Prop where
  /-- Base assignment ILP constraints. -/
  base : AssILPFeasible G H x w
  /-- Symmetry-breaking constraints (`eq:Asymm_ASS1`–`eq:Asymm_ASS2`). -/
  symBreak : AssSymBreak x

/-- Objective value `∑_{i=1}^H w_i` of `ASS-I` (`main.tex:350`). -/
def assILPObj {H : ℕ} (w : Fin H → ℤ) : ℤ := ∑ i : Fin H, w i

/-- Soundness of `ASS-I` on graphs without isolated vertices: every feasible solution with
objective `∑ w_i ≤ k` yields a proper `k`-coloring of `G`. -/
theorem assILP_sound_of_noIsolated {V : Type*} {G : SimpleGraph V} {H k : ℕ}
    (hnoIso : ∀ v : V, ∃ u : V, G.Adj v u)
    {x : V → Fin H → ℤ} {w : Fin H → ℤ}
    (hfeas : AssILPFeasible G H x w) (hobj : assILPObj w ≤ k) : G.Colorable k := by
  have hw_anti : ∀ {i j : Fin H}, i ≤ j → w j ≤ w i :=
    antitone_fin_of_step fun i hi ↦ by
      have := hfeas.used_antitone ⟨i.val + 1, hi⟩ (Nat.succ_pos _)
      simpa using this
  have hw_count : (Finset.univ.filter fun i : Fin H ↦ w i = 1).card ≤ k := by
    have hsum : assILPObj w = ((Finset.univ.filter fun i : Fin H ↦ w i = 1).card : ℤ) := by
      unfold assILPObj
      have h1 : ∀ i : Fin H, w i = if w i = 1 then 1 else 0 := fun i ↦ by
        rcases hfeas.w_bin i with h | h <;> rw [h] <;> decide
      calc ∑ i : Fin H, w i
          = ∑ i : Fin H, (if w i = 1 then (1 : ℤ) else 0) := Finset.sum_congr rfl fun i _ ↦ h1 i
        _ = ((Finset.univ.filter fun i : Fin H ↦ w i = 1).card : ℤ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_one]
    omega
  have hw_lt : ∀ i : Fin H, w i = 1 → i.val < k := by
    intro i hi
    have hiLt := i.isLt
    have hsub : (Finset.univ.filter fun j : Fin H ↦ j.val < i.val + 1) ⊆
        Finset.univ.filter fun j : Fin H ↦ w j = 1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hle := hw_anti (Fin.le_def.mpr (Nat.le_of_lt_succ hj))
      rcases hfeas.w_bin j with h0 | h1 <;> omega
    have hle := Finset.card_le_card hsub
    rw [card_fin_filter_lt (by omega)] at hle
    omega
  have hex_col : ∀ v : V, ∃ i : Fin H, x v i = 1 := by
    intro v
    by_contra hall
    push Not at hall
    have h0 : ∀ i : Fin H, x v i = 0 := fun i ↦ (hfeas.x_bin v i).resolve_right (hall i)
    have hsum : ∑ i : Fin H, x v i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
    linarith [hfeas.assign v]
  classical
  let colOf (v : V) : Fin H := (hex_col v).choose
  have hcolOf : ∀ v : V, x v (colOf v) = 1 := fun v ↦ (hex_col v).choose_spec
  have hcol_lt : ∀ v : V, (colOf v).val < k := by
    intro v
    obtain ⟨u, hadj⟩ := hnoIso v
    have hedge := hfeas.edge hadj (colOf v)
    have hxu : 0 ≤ x u (colOf v) := by rcases hfeas.x_bin u (colOf v) with h | h <;> omega
    have hxv := hcolOf v
    have hwi : w (colOf v) = 1 := by rcases hfeas.w_bin (colOf v) with h | h <;> omega
    exact hw_lt (colOf v) hwi
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨(colOf v).val, hcol_lt v⟩) ?_⟩
  intro u v hadj heq
  have hfeq : colOf u = colOf v := Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
  have hedge := hfeas.edge hadj (colOf u)
  have hwu : w (colOf u) ≤ 1 := by rcases hfeas.w_bin (colOf u) with h | h <;> omega
  rw [hfeq] at hwu
  rw [hcolOf u, hfeq, hcolOf v] at hedge
  linarith

/-- Completeness of `ASS-I`: every `k`-colorable graph on `Fin n` (with `k ≤ H`) admits a feasible
`ASS-I` solution (including symmetry breaking) with objective at most `k`. -/
theorem assILP_complete {n H k : ℕ} {G : SimpleGraph (Fin n)}
    (hkH : k ≤ H) (hc : G.Colorable k) :
    ∃ x w, AssILPFullFeasible G H x w ∧ assILPObj w ≤ k := by
  obtain ⟨C⟩ := hc
  obtain ⟨C', hcan, _⟩ := exists_canonical_coloring C
  let c : Fin n → Fin H := fun v ↦ Fin.castLE hkH (C' v)
  have hcanH : IsCanonicalColoring c := hcan.castLE hkH
  let w : Fin H → ℤ := fun i ↦ if (colorClassFinset c i).Nonempty then 1 else 0
  refine ⟨assOfColor c, w, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, assSymBreak_of_canonical hcanH⟩, ?_⟩
  · intro v
    unfold assOfColor
    simp
  · intro u v hadj i
    unfold assOfColor
    have hne : c u ≠ c v := fun h ↦ C'.valid hadj (Fin.ext (congrArg (Fin.val : Fin H → ℕ) h))
    by_cases hu : c u = i
    · have hv : c v ≠ i := fun h ↦ hne (hu.trans h.symm)
      have hne_i : (colorClassFinset c i).Nonempty := ⟨u, mem_colorClassFinset.mpr hu⟩
      simp [hu, hv, w, hne_i]
    · by_cases hv : c v = i
      · have hne_i : (colorClassFinset c i).Nonempty := ⟨v, mem_colorClassFinset.mpr hv⟩
        simp [hu, hv, w, hne_i]
      · simp only [hu, hv, ↓reduceIte, add_zero, w]
        split_ifs <;> omega
  · intro _ i
    simp only [w]
    split_ifs with hne
    · obtain ⟨v, hv⟩ := hne
      rw [mem_colorClassFinset] at hv
      have hnonneg : ∀ u ∈ (Finset.univ : Finset (Fin n)), (0 : ℤ) ≤ assOfColor c u i :=
        fun _ _ ↦ by unfold assOfColor; split_ifs <;> norm_num
      have hle := Finset.single_le_sum hnonneg (Finset.mem_univ v)
      simpa [assOfColor, hv] using hle
    · exact Finset.sum_nonneg fun _ _ ↦ by unfold assOfColor; split_ifs <;> norm_num
  · intro i hi
    have hiLt := i.isLt
    simp only [w]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      exact h2 (hcanH.contiguous (Fin.lt_def.mpr (by change i.val - 1 < i.val; omega)) h1)
    · norm_num
    · exact le_rfl
  · intro v i; unfold assOfColor; split_ifs <;> simp [IsBinary]
  · intro i; simp only [w]; split_ifs <;> simp [IsBinary]
  · unfold assILPObj
    have hsub : (Finset.univ.filter fun i : Fin H ↦ (colorClassFinset c i).Nonempty) ⊆
        Finset.univ.filter fun i : Fin H ↦ i.val < k := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨v, hv⟩ := hi
      rw [mem_colorClassFinset] at hv
      rw [← hv]
      exact (C' v).isLt
    have hsum : ∑ i : Fin H, w i =
        ((Finset.univ.filter fun i : Fin H ↦ (colorClassFinset c i).Nonempty).card : ℤ) := by
      simp only [w]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    have hle := Finset.card_le_card hsub
    rw [card_fin_filter_lt hkH] at hle
    exact_mod_cast hle

/-- Boundary witness for `ASS-I`: on the 1-vertex edgeless graph (`K_1`), equations (`1a`)–(`1e`)
allow `w_1 = 0` and objective `0` because (`1b`) quantifies only over edges `e ∈ E`. -/
theorem assILP_isolated_vertex_zero_obj :
    ∃ x w, AssILPFullFeasible (⊥ : SimpleGraph (Fin 1)) 1 x w ∧ assILPObj w = 0 := by
  refine ⟨fun _ _ ↦ 1, fun _ ↦ 0, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro _; simp
  · intro _ _ h; exact False.elim h
  · intro _ _; simp
  · intro i hi; have := i.isLt; omega
  · intro _ _; exact Or.inr rfl
  · intro _; exact Or.inl rfl
  · exact ⟨fun v i h ↦ by have := v.isLt; have := i.isLt; omega,
      fun v hv _ ↦ by have := v.isLt; omega⟩
  · simp [assILPObj]

/-! ### 2. Assignment ILP Model for BCP (`ASS-I-B`, `main.tex:383-403`) -/

/-- Feasibility of the assignment ILP model `ASS-I-B` for the bandwidth coloring problem
(`ASS-BW-ILP:a`–`ASS-BW-ILP:d`, `main.tex:387-392`). -/
structure AssBCPILPFeasible {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (H : ℕ)
    (x : V → Fin H → ℤ) (zMax : ℝ) : Prop where
  /-- Every vertex receives exactly one color (`ASS-BW-ILP:a`). -/
  assign : ∀ v : V, ∑ i : Fin H, x v i = 1
  /-- Adjacent vertices cannot receive colors closer than `d(e)` (`ASS-BW-ILP:b`). -/
  edge : ∀ {u v : V}, G.Adj u v →
    ∀ i j : Fin H, Nat.dist i.val j.val < d s(u, v) → x u i + x v j ≤ 1
  /-- `z_max ≥ i · x_{v, i}` for 1-based color `i` (`ASS-BW-ILP:c`). -/
  bound : ∀ (v : V) (i : Fin H), ((i.val + 1 : ℕ) : ℝ) * (x v i : ℝ) ≤ zMax
  /-- `x_{v, i} ∈ {0, 1}` (`ASS-BW-ILP:d`). -/
  x_bin : ∀ v : V, ∀ i : Fin H, IsBinary (x v i)

/-- Exact correctness of `ASS-I-B` (`main.tex:403`): for `k ≤ H`, `(G, d)` has a valid
`k`-bandwidth coloring if and only if `ASS-I-B` has a feasible solution `(x, zMax)` with
`zMax ≤ k`. -/
theorem assBCPILP_iff_bandwidthColorable {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H k : ℕ} (hkH : k ≤ H) :
    (∃ x zMax, AssBCPILPFeasible G d H x zMax ∧ zMax ≤ (k : ℝ)) ↔
      BandwidthColorable G d k := by
  constructor
  · rintro ⟨x, zMax, hfeas, hzk⟩
    have hex : ∀ v : V, ∃ i : Fin H, x v i = 1 := by
      intro v
      by_contra hall
      push Not at hall
      have h0 : ∀ i : Fin H, x v i = 0 := fun i ↦ (hfeas.x_bin v i).resolve_right (hall i)
      have hsum : ∑ i : Fin H, x v i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
      linarith [hfeas.assign v]
    classical
    let colOf (v : V) : Fin H := (hex v).choose
    have hcolOf : ∀ v : V, x v (colOf v) = 1 := fun v ↦ (hex v).choose_spec
    have hlt : ∀ v : V, (colOf v).val < k := by
      intro v
      have hb := hfeas.bound v (colOf v)
      rw [hcolOf v] at hb
      have hle : (((colOf v).val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        simpa using le_trans hb hzk
      have hnat : (colOf v).val + 1 ≤ k := by exact_mod_cast hle
      omega
    refine ⟨⟨fun v ↦ ⟨(colOf v).val, hlt v⟩, ?_⟩⟩
    intro u v hadj
    by_contra hlt_d
    push Not at hlt_d
    have hedge := hfeas.edge hadj (colOf u) (colOf v) hlt_d
    rw [hcolOf u, hcolOf v] at hedge
    linarith
  · rintro ⟨c⟩
    let cH : V → Fin H := fun v ↦ Fin.castLE hkH (c.color v)
    refine ⟨assOfColor cH, (k : ℝ), ⟨?_, ?_, ?_, ?_⟩, le_rfl⟩
    · intro v; unfold assOfColor; simp
    · intro u v hadj i j hdist
      unfold assOfColor
      split_ifs with hu hv
      · exfalso
        have hvalid := c.valid hadj
        have h1 : (c.color u).val = i.val := congrArg Fin.val hu
        have h2 : (c.color v).val = j.val := congrArg Fin.val hv
        rw [h1, h2] at hvalid
        omega
      · norm_num
      · norm_num
      · norm_num
    · intro v i
      unfold assOfColor
      split_ifs with hv
      · have hi_lt : i.val < k := by
          have : i.val = (c.color v).val := (congrArg Fin.val hv).symm
          rw [this]; exact (c.color v).isLt
        have hnat : i.val + 1 ≤ k := hi_lt
        have hreal : ((i.val + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
        simpa using hreal
      · simp
    · intro v i; unfold assOfColor; split_ifs <;> simp [IsBinary]

/-! ### 3. Partial-Ordering and Hybrid ILP Models for GCP (`POP-I`, `POPH-I`, `main.tex:443-506`) -/

/-- Objective value `1 + ∑_{i=1}^H y_{q, i}` of the partial-ordering ILP models (`main.tex:445`). -/
def popILPObj {H : ℕ} (yq : Fin H → ℤ) : ℤ := 1 + ∑ i : Fin H, yq i

/-- Base partial-ordering ILP constraints (`POP-ILP:a`–`POP-ILP:f`, `main.tex:446-451`) with
isolated dummy vertex `q` represented by `yq : Fin H → ℤ`. -/
structure PopILPFeasible {V : Type*} (G : SimpleGraph V) (H : ℕ)
    (y : V → Fin H → ℤ) (yq : Fin H → ℤ) : Prop where
  /-- Every vertex vector satisfies (`POP-ILP:a`), (`POP-ILP:b`), (`POP-ILP:f`). -/
  vertex_valid : ∀ v : V, IsPopVec (y v)
  /-- Dummy vertex vector satisfies (`POP-ILP:a`), (`POP-ILP:b`), (`POP-ILP:f`). -/
  dummy_valid : IsPopVec yq
  /-- Adjacent vertices cannot both receive color 1 (`POP-ILP:c`: `y_{u, 1} + y_{v, 1} ≥ 1`). -/
  edge_first : ∀ {u v : V}, G.Adj u v → ∀ hH : 0 < H, 1 ≤ y u ⟨0, hH⟩ + y v ⟨0, hH⟩
  /-- Adjacent vertices cannot share color `i ≥ 2` (`POP-ILP:d`). -/
  edge_step : ∀ {u v : V}, G.Adj u v → ∀ (i : Fin H) (hi : 0 < i.val),
    y u ⟨i.val - 1, by omega⟩ - y u i + y v ⟨i.val - 1, by omega⟩ - y v i ≤ 1
  /-- Dummy vertex `q` dominates every vertex (`POP-ILP:e`: `y_{q, i} - y_{v, i} ≥ 0`). -/
  dummy_dom : ∀ (v : V) (i : Fin H), i.val + 1 < H → y v i ≤ yq i

/-- Full partial-ordering ILP model `POP-I` (`main.tex:481-485`) with symmetry breaking
(`eq:weakAsym_POP`) and (`eq:Asymm_POP`). -/
structure PopILPFullFeasible {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℕ)
    (y : Fin n → Fin H → ℤ) (yq : Fin H → ℤ) : Prop where
  /-- Base partial-ordering ILP constraints. -/
  base : PopILPFeasible G H y yq
  /-- Weak symmetry breaking (`eq:weakAsym_POP`). -/
  weakAsym : PopWeakAsym y
  /-- Symmetry breaking (`eq:Asymm_POP`). -/
  asym : PopAsym y

/-- Hybrid partial-ordering ILP model `POPH-I` (`main.tex:500-505`). -/
structure PopHILPFeasible {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℕ)
    (x y : Fin n → Fin H → ℤ) (yq : Fin H → ℤ) : Prop where
  /-- Binary assignment variables (`ASS-ILP:c`). -/
  x_bin : ∀ v : Fin n, ∀ i : Fin H, IsBinary (x v i)
  /-- Vertex partial-ordering constraints (`POP-ILP:a`, `b`, `f`). -/
  vertex_valid : ∀ v : Fin n, IsPopVec (y v)
  /-- Dummy vertex partial-ordering constraints (`POP-ILP:a`, `b`, `f`). -/
  dummy_valid : IsPopVec yq
  /-- Dummy vertex domination (`POP-ILP:e`). -/
  dummy_dom : ∀ (v : Fin n) (i : Fin H), i.val + 1 < H → y v i ≤ yq i
  /-- Variable link (`POP-ASS1`–`POP-ASS2`). -/
  link : PopAssLink x y
  /-- Hybrid edge constraints (`POPH-ILP:a`: `x_{u, i} + x_{v, i} ≤ 1`). -/
  edge : ∀ {u v : Fin n}, G.Adj u v → ∀ i : Fin H, x u i + x v i ≤ 1
  /-- Weak symmetry breaking (`eq:weakAsym_POP`). -/
  weakAsym : PopWeakAsym y
  /-- Assignment symmetry breaking (`eq:Asymm_ASS2`). -/
  asym_pred : ∀ (v : Fin n), 0 < v.val → v.val + 1 < n →
    ∀ (i : Fin H) (hi : 0 < i.val),
      x v i ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
        x u ⟨i.val - 1, by omega⟩

private lemma popCount_lt_of_dummy_dom {V : Type*} {H k : ℕ} {y : V → Fin H → ℤ} {yq : Fin H → ℤ}
    (hy : ∀ v, IsPopVec (y v)) (hyq : IsPopVec yq)
    (hdom : ∀ (v : V) (i : Fin H), i.val + 1 < H → y v i ≤ yq i)
    (hH : 0 < H) (hobj : popILPObj yq ≤ k) (v : V) : popCount y v < k := by
  have hle_all : ∀ i : Fin H, y v i ≤ yq i := by
    intro i
    have hiLt := i.isLt
    by_cases hi : i.val + 1 < H
    · exact hdom v i hi
    · have heq : i = ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ := Fin.ext (show i.val = H - 1 by omega)
      rw [heq, (hy v).last_zero hH, hyq.last_zero hH]
  have hsum_le : ∑ i : Fin H, y v i ≤ ∑ i : Fin H, yq i :=
    Finset.sum_le_sum fun i _ ↦ hle_all i
  have hcnt : ∑ i : Fin H, y v i = (popCount y v : ℤ) := (hy v).sum_eq_card
  unfold popILPObj at hobj
  omega

/-- Exact equivalence of `POP-I` (`main.tex:481-485`) with `k`-colorability (for `1 ≤ k ≤ H`). -/
theorem popILP_iff_colorable {n H k : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 1 ≤ k) (hkH : k ≤ H) :
    (∃ y yq, PopILPFullFeasible G H y yq ∧ popILPObj yq ≤ k) ↔ G.Colorable k := by
  have hH : 0 < H := lt_of_lt_of_le hk hkH
  constructor
  · rintro ⟨y, yq, hfeas, hobj⟩
    have hlt : ∀ v : Fin n, popCount y v < k :=
      popCount_lt_of_dummy_dom hfeas.base.vertex_valid hfeas.base.dummy_valid
        hfeas.base.dummy_dom hH hobj
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨popCount y v, hlt v⟩) ?_⟩
    intro u v hadj heq
    have hval : popCount y u = popCount y v := congrArg Fin.val heq
    by_cases h0 : popCount y u = 0
    · have hu0 : y u ⟨0, hH⟩ = 0 :=
        ((hfeas.base.vertex_valid u).binary _).resolve_right fun h ↦ by
          have := ((hfeas.base.vertex_valid u).eq_one_iff ⟨0, hH⟩).mp h
          change 0 < popCount y u at this; omega
      have hv0 : y v ⟨0, hH⟩ = 0 :=
        ((hfeas.base.vertex_valid v).binary _).resolve_right fun h ↦ by
          have := ((hfeas.base.vertex_valid v).eq_one_iff ⟨0, hH⟩).mp h
          change 0 < popCount y v at this; omega
      linarith [hfeas.base.edge_first hadj hH]
    · have hpos : 0 < popCount y u := Nat.pos_of_ne_zero h0
      have hltH : popCount y u < H := lt_of_lt_of_le (hlt u) hkH
      let c : Fin H := ⟨popCount y u, hltH⟩
      have hu1 : y u ⟨c.val - 1, by omega⟩ = 1 :=
        ((hfeas.base.vertex_valid u).eq_one_iff ⟨c.val - 1, by omega⟩).mpr
          (by change popCount y u - 1 < popCount y u; omega)
      have hu0 : y u c = 0 := ((hfeas.base.vertex_valid u).binary c).resolve_right fun h ↦ by
        have := ((hfeas.base.vertex_valid u).eq_one_iff c).mp h
        change popCount y u < popCount y u at this; omega
      have hv1 : y v ⟨c.val - 1, by omega⟩ = 1 :=
        ((hfeas.base.vertex_valid v).eq_one_iff ⟨c.val - 1, by omega⟩).mpr
          (by change popCount y u - 1 < popCount y v; omega)
      have hv0 : y v c = 0 := ((hfeas.base.vertex_valid v).binary c).resolve_right fun h ↦ by
        have := ((hfeas.base.vertex_valid v).eq_one_iff c).mp h
        change popCount y u < popCount y v at this; omega
      linarith [hfeas.base.edge_step hadj c hpos]
  · rintro ⟨C⟩
    obtain ⟨C', hcan, _⟩ := exists_canonical_coloring C
    let c : Fin n → Fin H := fun v ↦ Fin.castLE hkH (C' v)
    have hcanH : IsCanonicalColoring c := hcan.castLE hkH
    let yq : Fin H → ℤ := popOfColor (fun _ : Unit ↦ (⟨k - 1, by omega⟩ : Fin H)) ()
    refine ⟨popOfColor c, yq, ⟨⟨fun v ↦ isPopVec_popOfColor c v,
      isPopVec_popOfColor _ (), ?_, ?_, ?_⟩,
      popWeakAsym_of_canonical hcanH, popAsym_of_canonical hcanH⟩, ?_⟩
    · intro u v hadj _
      have hne : (C' u).val ≠ (C' v).val := Fin.val_ne_of_ne (C'.valid hadj)
      unfold popOfColor
      change 1 ≤ (if 0 < (C' u).val then (1 : ℤ) else 0) + (if 0 < (C' v).val then 1 else 0)
      split_ifs <;> omega
    · intro u v hadj i hi
      have hne : (C' u).val ≠ (C' v).val := Fin.val_ne_of_ne (C'.valid hadj)
      unfold popOfColor
      change (if i.val - 1 < (C' u).val then (1 : ℤ) else 0) -
        (if i.val < (C' u).val then 1 else 0) +
        (if i.val - 1 < (C' v).val then 1 else 0) -
        (if i.val < (C' v).val then 1 else 0) ≤ 1
      split_ifs <;> omega
    · intro v i _
      unfold popOfColor yq
      have hlt : (C' v).val ≤ k - 1 := Nat.le_sub_one_of_lt (C' v).isLt
      change (if i.val < (C' v).val then (1 : ℤ) else 0) ≤ if i.val < k - 1 then 1 else 0
      split_ifs <;> omega
    · unfold popILPObj
      have hsum : ∑ i : Fin H, yq i = ((k - 1 : ℕ) : ℤ) := by
        rw [(isPopVec_popOfColor _ ()).sum_eq_card]
        exact_mod_cast popCount_popOfColor (fun _ : Unit ↦ (⟨k - 1, by omega⟩ : Fin H)) ()
      rw [hsum]
      omega

/-- Exact equivalence of `POPH-I` (`main.tex:500-505`) with `k`-colorability (for `1 ≤ k ≤ H`). -/
theorem popHILP_iff_colorable {n H k : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 1 ≤ k) (hkH : k ≤ H) :
    (∃ x y yq, PopHILPFeasible G H x y yq ∧ popILPObj yq ≤ k) ↔ G.Colorable k := by
  have hH : 0 < H := lt_of_lt_of_le hk hkH
  constructor
  · rintro ⟨x, y, yq, hfeas, hobj⟩
    have hlt : ∀ v : Fin n, popCount y v < k :=
      popCount_lt_of_dummy_dom hfeas.vertex_valid hfeas.dummy_valid hfeas.dummy_dom hH hobj
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨popCount y v, hlt v⟩) ?_⟩
    intro u v hadj heq
    have hval : popCount y u = popCount y v := congrArg Fin.val heq
    have hltH : popCount y u < H := lt_of_lt_of_le (hlt u) hkH
    let c : Fin H := ⟨popCount y u, hltH⟩
    have hxu : x u c = 1 := by
      rw [hfeas.link.eq_popExt_sub u c, popExt_eq_ite (hfeas.vertex_valid u) hH,
        popExt_eq_ite (hfeas.vertex_valid u) hH]
      change (if (popCount y u : ℤ) < (popCount y u : ℤ) + 1 then (1 : ℤ) else 0) -
        (if (popCount y u : ℤ) + 1 < (popCount y u : ℤ) + 1 then 1 else 0) = 1
      split_ifs <;> omega
    have hxv : x v c = 1 := by
      rw [hfeas.link.eq_popExt_sub v c, popExt_eq_ite (hfeas.vertex_valid v) hH,
        popExt_eq_ite (hfeas.vertex_valid v) hH]
      change (if (popCount y u : ℤ) < (popCount y v : ℤ) + 1 then (1 : ℤ) else 0) -
        (if (popCount y u : ℤ) + 1 < (popCount y v : ℤ) + 1 then 1 else 0) = 1
      split_ifs <;> omega
    linarith [hfeas.edge hadj c]
  · rintro ⟨C⟩
    obtain ⟨C', hcan, _⟩ := exists_canonical_coloring C
    let c : Fin n → Fin H := fun v ↦ Fin.castLE hkH (C' v)
    have hcanH : IsCanonicalColoring c := hcan.castLE hkH
    let yq : Fin H → ℤ := popOfColor (fun _ : Unit ↦ (⟨k - 1, by omega⟩ : Fin H)) ()
    refine ⟨assOfColor c, popOfColor c, yq, ⟨?_, fun v ↦ isPopVec_popOfColor c v,
      isPopVec_popOfColor _ (), ?_, popAssLink_ofColor c, ?_,
      popWeakAsym_of_canonical hcanH, (assSymBreak_of_canonical hcanH).predecessor⟩, ?_⟩
    · intro v i; unfold assOfColor; split_ifs <;> simp [IsBinary]
    · intro v i _
      unfold popOfColor yq
      have hlt : (C' v).val ≤ k - 1 := Nat.le_sub_one_of_lt (C' v).isLt
      change (if i.val < (C' v).val then (1 : ℤ) else 0) ≤ if i.val < k - 1 then 1 else 0
      split_ifs <;> omega
    · intro u v hadj i
      unfold assOfColor
      have hne : c u ≠ c v := fun h ↦ C'.valid hadj (Fin.ext (congrArg (Fin.val : Fin H → ℕ) h))
      split_ifs with hu hv
      · exact False.elim (hne (hu.trans hv.symm))
      · norm_num
      · norm_num
      · norm_num
    · unfold popILPObj
      have hsum : ∑ i : Fin H, yq i = ((k - 1 : ℕ) : ℤ) := by
        rw [(isPopVec_popOfColor _ ()).sum_eq_card]
        exact_mod_cast popCount_popOfColor (fun _ : Unit ↦ (⟨k - 1, by omega⟩ : Fin H)) ()
      rw [hsum]
      omega

/-! ### 4. Partial-Ordering and Hybrid ILP Models for BCP (`POP-I-B`, `POPH-I-B`,
`main.tex:740-805`) -/

/-- Feasibility of the new partial-ordering ILP model `POP-I-B` for the bandwidth coloring problem
(`main.tex:757-764`). -/
structure PopBCPILPFeasible {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (H : ℕ)
    (y : V → Fin H → ℤ) (yq : Fin H → ℤ) : Prop where
  /-- Vertex partial-ordering constraints (`POP-ILP:a`, `b`, `f`). -/
  vertex_valid : ∀ v : V, IsPopVec (y v)
  /-- Dummy vertex partial-ordering constraints (`POP-ILP:a`, `b`, `f`). -/
  dummy_valid : IsPopVec yq
  /-- Bandwidth edge constraints (`POPBCP-ILP`, `main.tex:757`):
  `y_{u, i-1} - y_{u, i} + y_{v, i-d(e)} - y_{v, i+d(e)-1} ≤ 1`. -/
  edge : ∀ {u v : V}, G.Adj u v → ∀ i : Fin H,
    popExt y u (i.val : ℤ) - popExt y u ((i.val : ℤ) + 1) +
      popExt y v ((i.val : ℤ) + 1 - d s(u, v)) - popExt y v ((i.val : ℤ) + d s(u, v)) ≤ 1
  /-- Dummy vertex domination (`POP-ILP:e`). -/
  dummy_dom : ∀ (v : V) (i : Fin H), i.val + 1 < H → y v i ≤ yq i

/-- Feasibility of the hybrid partial-ordering ILP model `POPH-I-B` for the bandwidth coloring
problem (`main.tex:796-805`). -/
structure PopHBCPILPFeasible {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (H : ℕ)
    (x y : V → Fin H → ℤ) (yq : Fin H → ℤ) : Prop where
  /-- Binary assignment variables (`ASS-ILP:c`). -/
  x_bin : ∀ v : V, ∀ i : Fin H, IsBinary (x v i)
  /-- Vertex partial-ordering constraints (`POP-ILP:a`, `b`, `f`). -/
  vertex_valid : ∀ v : V, IsPopVec (y v)
  /-- Dummy vertex partial-ordering constraints (`POP-ILP:a`, `b`, `f`). -/
  dummy_valid : IsPopVec yq
  /-- Variable link (`POP-ASS1`–`POP-ASS2`). -/
  link : PopAssLink x y
  /-- Hybrid bandwidth edge constraints (`POPHBCP-ILP`, `main.tex:796`):
  `x_{u, i} + y_{v, i-d(e)} - y_{v, i+d(e)-1} ≤ 1`. -/
  edge : ∀ {u v : V}, G.Adj u v → ∀ i : Fin H,
    x u i + popExt y v ((i.val : ℤ) + 1 - d s(u, v)) -
      popExt y v ((i.val : ℤ) + d s(u, v)) ≤ 1
  /-- Dummy vertex domination (`POP-ILP:e`). -/
  dummy_dom : ∀ (v : V) (i : Fin H), i.val + 1 < H → y v i ≤ yq i

/-- Exact correctness of `POP-I-B` (`main.tex:757-764`): for `1 ≤ k ≤ H` and positive edge
distances, `POP-I-B` has a feasible solution with objective `≤ k` if and only if `(G, d)` is
`k`-bandwidth-colorable. -/
theorem popBCPILP_iff_bandwidthColorable {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H k : ℕ} (hk : 1 ≤ k) (hkH : k ≤ H) (hpos : ∀ {u v : V}, G.Adj u v → 1 ≤ d s(u, v)) :
    (∃ y yq, PopBCPILPFeasible G d H y yq ∧ popILPObj yq ≤ k) ↔
      BandwidthColorable G d k := by
  have hH : 0 < H := lt_of_lt_of_le hk hkH
  constructor
  · rintro ⟨y, yq, hfeas, hobj⟩
    have hlt : ∀ v : V, popCount y v < k :=
      popCount_lt_of_dummy_dom hfeas.vertex_valid hfeas.dummy_valid hfeas.dummy_dom hH hobj
    refine ⟨⟨fun v ↦ ⟨popCount y v, hlt v⟩, ?_⟩⟩
    intro u v hadj
    exact (popBCP_edge_iff (hfeas.vertex_valid u) (hfeas.vertex_valid v) hH (hpos hadj)).mp
      (hfeas.edge hadj)
  · rintro ⟨c⟩
    let cH : V → Fin H := fun v ↦ Fin.castLE hkH (c.color v)
    let yq : Fin H → ℤ := popOfColor (fun _ : Unit ↦ (⟨k - 1, by omega⟩ : Fin H)) ()
    refine ⟨popOfColor cH, yq, ⟨fun v ↦ isPopVec_popOfColor cH v,
      isPopVec_popOfColor _ (), ?_, ?_⟩, ?_⟩
    · intro u v hadj
      rw [popBCP_edge_iff (isPopVec_popOfColor cH u) (isPopVec_popOfColor cH v) hH (hpos hadj)]
      rw [popCount_popOfColor, popCount_popOfColor]
      exact c.valid hadj
    · intro v i _
      unfold popOfColor yq
      have hlt : (c.color v).val ≤ k - 1 := Nat.le_sub_one_of_lt (c.color v).isLt
      change (if i.val < (c.color v).val then (1 : ℤ) else 0) ≤ if i.val < k - 1 then 1 else 0
      split_ifs <;> omega
    · unfold popILPObj
      have hsum : ∑ i : Fin H, yq i = ((k - 1 : ℕ) : ℤ) := by
        rw [(isPopVec_popOfColor _ ()).sum_eq_card]
        exact_mod_cast popCount_popOfColor (fun _ : Unit ↦ (⟨k - 1, by omega⟩ : Fin H)) ()
      rw [hsum]
      omega

/-- Exact correctness of `POPH-I-B` (`main.tex:796-805`): for `1 ≤ k ≤ H` and positive edge
distances, `POPH-I-B` has a feasible solution with objective `≤ k` if and only if `(G, d)` is
`k`-bandwidth-colorable. -/
theorem popHBCPILP_iff_bandwidthColorable {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H k : ℕ} (hk : 1 ≤ k) (hkH : k ≤ H) (hpos : ∀ {u v : V}, G.Adj u v → 1 ≤ d s(u, v)) :
    (∃ x y yq, PopHBCPILPFeasible G d H x y yq ∧ popILPObj yq ≤ k) ↔
      BandwidthColorable G d k := by
  rw [← popBCPILP_iff_bandwidthColorable hk hkH hpos]
  constructor
  · rintro ⟨x, y, yq, hfeas, hobj⟩
    refine ⟨y, yq, ⟨hfeas.vertex_valid, hfeas.dummy_valid, ?_, hfeas.dummy_dom⟩, hobj⟩
    intro u v hadj i
    have h := hfeas.edge hadj i
    rw [hfeas.link.eq_popExt_sub u i] at h
    exact h
  · rintro ⟨y, yq, hfeas, hobj⟩
    have hH : 0 < H := lt_of_lt_of_le hk hkH
    let x : V → Fin H → ℤ := fun v i ↦
      popExt y v (i.val : ℤ) - popExt y v ((i.val : ℤ) + 1)
    refine ⟨x, y, yq, ⟨?_, hfeas.vertex_valid, hfeas.dummy_valid, ?_, ?_, hfeas.dummy_dom⟩, hobj⟩
    · intro v i
      simp only [x, popExt_eq_ite (hfeas.vertex_valid v) hH]
      split_ifs <;> simp [IsBinary] ; omega
    · constructor
      · intro v hH'
        simp only [x]
        have h1 : popExt y v (((⟨0, hH'⟩ : Fin H).val : ℤ) + 1) = y v ⟨0, hH'⟩ :=
          popExt_succ_fin y v ⟨0, hH'⟩
        have h0 : popExt y v ((⟨0, hH'⟩ : Fin H).val : ℤ) = 1 :=
          popExt_of_lt_one y v (by simp)
        rw [h0, h1]
      · intro v i hi
        simp only [x]
        rw [popExt_fin_of_pos y v i hi, popExt_succ_fin]
    · intro u v hadj i
      exact hfeas.edge hadj i

/-- When `d(e) = 1` for all edges, `POP-I-B` coincides identically with base `POP-I` (`POP-ILP`). -/
theorem popBCPILP_one_iff_popILP {V : Type*} {G : SimpleGraph V} {H : ℕ}
    {y : V → Fin H → ℤ} {yq : Fin H → ℤ} (hH : 0 < H) :
    PopBCPILPFeasible G (fun _ ↦ 1) H y yq ↔ PopILPFeasible G H y yq := by
  have h1_eq : ∀ (w : V) (i : Fin H),
      popExt y w ((i.val : ℤ) + 1 - (1 : ℕ)) = popExt y w (i.val : ℤ) := fun w i ↦ by
    congr 1; push_cast; ring
  have h2_eq : ∀ (w : V) (i : Fin H),
      popExt y w ((i.val : ℤ) + (1 : ℕ)) = y w i := fun w i ↦ by
    simp
  constructor
  · intro h
    refine ⟨h.vertex_valid, h.dummy_valid, ?_, ?_, h.dummy_dom⟩
    · intro u v hadj _
      have h0 := h.edge hadj ⟨0, hH⟩
      rw [h1_eq v ⟨0, hH⟩, h2_eq v ⟨0, hH⟩, popExt_succ_fin] at h0
      have hu0 : popExt y u ((⟨0, hH⟩ : Fin H).val : ℤ) = 1 := popExt_of_lt_one y u (by simp)
      have hv0 : popExt y v ((⟨0, hH⟩ : Fin H).val : ℤ) = 1 := popExt_of_lt_one y v (by simp)
      rw [hu0, hv0] at h0
      linarith
    · intro u v hadj i hi
      have hstep := h.edge hadj i
      rw [h1_eq v i, h2_eq v i, popExt_fin_of_pos y u i hi, popExt_fin_of_pos y v i hi,
        popExt_succ_fin] at hstep
      exact hstep
  · intro h
    refine ⟨h.vertex_valid, h.dummy_valid, ?_, h.dummy_dom⟩
    intro u v hadj i
    rw [h1_eq v i, h2_eq v i, popExt_succ_fin]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hH⟩ := Fin.ext hi
      rw [hi0]
      have hu0 : popExt y u ((⟨0, hH⟩ : Fin H).val : ℤ) = 1 := popExt_of_lt_one y u (by simp)
      have hv0 : popExt y v ((⟨0, hH⟩ : Fin H).val : ℤ) = 1 := popExt_of_lt_one y v (by simp)
      rw [hu0, hv0]
      linarith [h.edge_first hadj hH]
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
      rw [popExt_fin_of_pos y u i hpos, popExt_fin_of_pos y v i hpos]
      exact h.edge_step hadj i hpos

end Papers.arxiv_2403_15961
