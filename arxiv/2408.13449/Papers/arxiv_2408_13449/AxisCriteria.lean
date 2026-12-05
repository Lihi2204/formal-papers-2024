module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongxiao Zhao, Qiang Zhang, "A note on test
   elements for monomorphisms of free groups", arXiv:2408.13449 (v5),
   https://arxiv.org/abs/2408.13449. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.CayleyAxis
public import PaperLib.GroupTheory.FreeGroup.FreeFactor
public import PaperLib.GroupTheory.FreeGroup.TakahasiTurner
public import PaperLib.GroupTheory.FreeGroup.WhiteheadGraph
public import PaperLib.GroupTheory.FreeGroup.ZieschangTestWord
public import Papers.arxiv_2408_13449.WhiteheadSection

import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Section 3: Geometric Criteria for Test Elements for Monomorphisms

This module formalizes Section 3 (`\label{sect 3}`) of Dongxiao Zhao and Qiang Zhang,
*A note on test elements for monomorphisms of free groups* (`arXiv:2408.13449v5`), on canonical
`FreeGroup`, `FreeGroupBasis`, `SimpleGraph`, and Cayley-tree axis carriers.

## Main declarations

- `Papers.«arxiv-2408.13449».turner_retract_and_freeFactor_theorem`: Turner's characterization of
  test elements (outside proper retracts) and test elements for monomorphisms (non-simple
  elements) in finite-rank free groups.
- `Papers.«arxiv-2408.13449».whiteheadGraph_le_zpow_of_le_axisInterLength`: cyclic Whitehead graph
  inclusion $Wh_{\mathcal{S}}(w) \le Wh_{\mathcal{S}}(a^k)$ when
  $|X_a \cap X_w| \ge |w|_{\mathcal{S}} + 1$.
- `Papers.«arxiv-2408.13449».not_isSimpleElement_of_le_axisInterLength`: geometric non-simplicity
  criterion for nontrivial elements whose Cayley axis overlaps a length-minimizing non-simple
  element in at least $|w|_{\mathcal{S}} + 1$ edges.
- `Papers.«arxiv-2408.13449».isMonoTestElement_of_le_axisInterLength`,
  `Papers.«arxiv-2408.13449».isMonoTestElement_of_isTestElement_of_le_axisInterLength`: geometric
  criterion for test elements for monomorphisms.
- `Papers.«arxiv-2408.13449».isMonoTestElement_of_contains_commutatorProduct_mul_x0`,
  `Papers.«arxiv-2408.13449».isMonoTestElement_of_contains_powerProduct_two_mul_x0`,
  `Papers.«arxiv-2408.13449».not_isSimpleElement_and_not_isPrimitive_of_contains_sq`: explicit
  subword families of non-simple monomorphism test elements extending Zieschang words and
  strengthening Gupta–Kapovich's criterion.
- `Papers.«arxiv-2408.13449».example_monoTestElement_not_isTestElement_power`,
  `Papers.«arxiv-2408.13449».isTestElement_powerProduct_two_mul_x0_rank_one`,
  `Papers.«arxiv-2408.13449».example_monoTestElement_not_isTestElement_commutator`: concrete
  elements $u_1 = x_1^2 \cdots x_r^2 x_1$ ($r \ge 2$, plus rank-`1` boundary sharpness) and
  $u_2 = [x_1, x_2]\cdots [x_{2n-1}, x_{2n}] x_1$ ($r = 2n \ge 2$) that are test elements for
  monomorphisms but not Shpilrain test elements.
- `Papers.«arxiv-2408.13449».intended_domain_witness_fin_two`,
  `Papers.«arxiv-2408.13449».intended_domain_witness_non_cyclicallyReduced_fin_two`: joint
  intended-domain non-vacuity witnesses in $F_2$ (both cyclically reduced and non-cyclically
  reduced) satisfying all hypotheses of `Theorem 3.3` and `Theorem 3.4`.

## Source correspondence

Corresponds to `26-10-3.tex` (`arXiv:2408.13449v5`), Section 3:
- `Proposition 3.1` (`\label{Turner2}`): `turner_retract_and_freeFactor_theorem`.
- `Proposition 3.2` (`\label{non-cyc-reduced}`): `whiteheadGraph_le_zpow_of_le_axisInterLength`.
- `Theorem 3.3` (`\label{new simple element}`, `\label{sect 3}`):
  `not_isSimpleElement_of_le_axisInterLength`.
- `Theorem 3.4` (`\label{test for Mon}`): `isMonoTestElement_of_le_axisInterLength`,
  `isMonoTestElement_of_isTestElement_of_le_axisInterLength`.
- `Corollary 3.5` (`\label{u1}`): `isMonoTestElement_of_contains_commutatorProduct_mul_x0`.
- `Corollary 3.6` (`\label{stronger version of Kapovich}`):
  `isMonoTestElement_of_contains_powerProduct_two_mul_x0`.
- `Remark 3.7` (Gupta–Kapovich Corollary 2.18):
  `not_isSimpleElement_and_not_isPrimitive_of_contains_sq`.
- `Example 3.8`: `example_monoTestElement_not_isTestElement_power`,
  `isTestElement_powerProduct_two_mul_x0_rank_one`,
  `example_monoTestElement_not_isTestElement_commutator`.
-/

public section

namespace Papers.arxiv_2408_13449

open scoped commutatorElement

/-! ### Proposition 3.1: Turner's Retract and Free-Factor Theorem -/

/-- In a group `G` admitting a finite free basis `b : FreeGroupBasis (Fin r) G`,
(1) an element `w : G` is a test element if and only if `w` belongs to no proper retract of `G`;
and (2) an element `a : G` is a test element for monomorphisms if and only if `a` is non-simple. -/
theorem turner_retract_and_freeFactor_theorem {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) :
    (∀ w : G, Group.IsTestElement w ↔ ∀ R : Subgroup G, R.IsProperRetract → w ∉ R) ∧
      (∀ a : G, Group.IsMonoTestElement a ↔ ¬ Group.IsSimpleElement a) := by
  refine ⟨fun w ↦ ?_, fun a ↦ ?_⟩
  · rw [← b.repr.isTestElement_map_iff, FreeGroup.isTestElement_iff_forall_not_mem_isProperRetract]
    refine ⟨fun h R hR hwR ↦ h (R.map b.repr.toMonoidHom)
        ((MulEquiv.isProperRetract_map_iff b.repr).mpr hR) (Subgroup.mem_map_of_mem _ hwR),
      fun h R' hR' hwR' ↦ ?_⟩
    exact h (R'.map b.repr.symm.toMonoidHom)
      ((MulEquiv.isProperRetract_map_iff b.repr.symm).mpr hR')
      ⟨b.repr w, hwR', b.repr.symm_apply_apply w⟩
  · rw [← b.repr.isMonoTestElement_map_iff, FreeGroup.isMonoTestElement_iff_not_isSimpleElement,
      b.repr.isSimpleElement_map_iff]

/-! ### Proposition 3.2: Whitehead Graph Inclusion from Axis Intersection -/

section AxisOverlapHelpers

private def edgeEndpoints {ι : Type*} (e : FreeGroup ι × ι) : Set (FreeGroup ι) :=
  {e.1, e.1 * FreeGroup.of e.2}

private lemma edgeEndpoints_cayleyLetterEdge {ι : Type*} (g : FreeGroup ι) (l : ι × Bool) :
    edgeEndpoints (FreeGroup.cayleyLetterEdge g l) = {g, g * FreeGroup.mk [l]} := by
  rcases l with ⟨i, b⟩
  cases b
  · simp only [FreeGroup.cayleyLetterEdge_def, edgeEndpoints, FreeGroup.mk_singleton_eq,
      Bool.false_eq_true, ↓reduceIte, inv_mul_cancel_right]
    exact Set.pair_comm _ _
  · simp [FreeGroup.cayleyLetterEdge_def, edgeEndpoints, FreeGroup.mk_singleton_eq]

private lemma pair_getElem_infix_local {α : Type*} (M : List α) (k : ℕ) (hk : k + 1 < M.length) :
    [M[k], M[k + 1]] <:+: M := by
  refine ⟨M.take k, M.drop (k + 2), ?_⟩
  have h1 : M.drop k = M[k] :: M.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
  have h2 : M.drop (k + 1) = M[k + 1] :: M.drop (k + 2) := List.drop_eq_getElem_cons hk
  rw [List.append_assoc, List.cons_append, List.singleton_append, ← h2, ← h1,
    List.take_append_drop]

private lemma exists_index_of_mem_cyclicAdjPairs {α : Type*} {L : List α} {p : α × α}
    (hp : p ∈ FreeGroup.cyclicAdjPairs L) :
    ∃ (r : ℕ) (hr : r < L.length),
      p = (L[r]'hr, L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  cases L with
  | nil => simp at hp
  | cons a l =>
    rw [FreeGroup.cyclicAdjPairs_cons] at hp
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil,
      min_self] at hk
    simp only [List.getElem_zip] at hget
    refine ⟨k, hk, ?_⟩
    rw [← hget]
    refine Prod.ext rfl ?_
    by_cases hlt : k < l.length
    · have hmod : (k + 1) % (l.length + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [List.length_cons, hmod, List.getElem_cons_succ]
      exact List.getElem_append_left hlt
    · have hk_eq : k = l.length := by omega
      subst hk_eq
      simp [Nat.mod_self]

private lemma infix_axisSeg_of_mem_cyclicAdjPairs {ι : Type*} [DecidableEq ι]
    {y : FreeGroup ι} (hy_ne : y ≠ 1) (t₀ : ℤ) {p : (ι × Bool) × (ι × Bool)}
    (hp : p ∈ FreeGroup.cyclicAdjPairs y.toWord) :
    [p.1, p.2] <:+: FreeGroup.axisSeg hy_ne t₀ (y.toWord.length + 1) := by
  have hm : 0 < y.toWord.length := List.length_pos_iff.mpr (mt FreeGroup.toWord_eq_nil_iff.mp hy_ne)
  have hm_pos : (0 : ℤ) < (y.toWord.length : ℤ) := Nat.cast_pos.mpr hm
  obtain ⟨r, hr, hp_eq⟩ := exists_index_of_mem_cyclicAdjPairs hp
  let i : ℕ := (((r : ℤ) - t₀) % (y.toWord.length : ℤ)).toNat
  have hi_nn : 0 ≤ ((r : ℤ) - t₀) % (y.toWord.length : ℤ) := Int.emod_nonneg _ (ne_of_gt hm_pos)
  have hi_lt_z : ((r : ℤ) - t₀) % (y.toWord.length : ℤ) < (y.toWord.length : ℤ) :=
    Int.emod_lt_of_pos _ hm_pos
  have hi_lt : i < y.toWord.length := by
    dsimp only [i]; omega
  have hti_mod : (t₀ + (i : ℤ)) % (y.toWord.length : ℤ) = (r : ℤ) := by
    have hcast : (i : ℤ) = ((r : ℤ) - t₀) % (y.toWord.length : ℤ) := Int.toNat_of_nonneg hi_nn
    rw [hcast, Int.add_emod, Int.emod_emod, ← Int.add_emod, show t₀ + ((r : ℤ) - t₀) = r by ring,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hti1_mod : ((t₀ + ((i + 1 : ℕ) : ℤ)) % (y.toWord.length : ℤ)).toNat =
      (r + 1) % y.toWord.length := by
    have h1 : (t₀ + ((i + 1 : ℕ) : ℤ)) % (y.toWord.length : ℤ) =
        ((r + 1 : ℕ) : ℤ) % (y.toWord.length : ℤ) := by
      have hr_mod : (r : ℤ) % (y.toWord.length : ℤ) = (r : ℤ) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg r) (Nat.cast_lt.mpr hr)
      calc (t₀ + ((i + 1 : ℕ) : ℤ)) % (y.toWord.length : ℤ)
          = ((t₀ + (i : ℤ)) % (y.toWord.length : ℤ) + 1 % (y.toWord.length : ℤ)) %
              (y.toWord.length : ℤ) := by
            rw [show t₀ + ((i + 1 : ℕ) : ℤ) = (t₀ + (i : ℤ)) + 1 by omega, Int.add_emod]
        _ = ((r : ℤ) % (y.toWord.length : ℤ) + 1 % (y.toWord.length : ℤ)) %
              (y.toWord.length : ℤ) := by
            rw [hti_mod, hr_mod]
        _ = ((r + 1 : ℕ) : ℤ) % (y.toWord.length : ℤ) := by
            rw [← Int.add_emod]; norm_cast
    rw [h1, ← Int.natCast_emod, Int.toNat_natCast]
  have hlen_seg : i + 1 < (FreeGroup.axisSeg hy_ne t₀ (y.toWord.length + 1)).length := by
    rw [FreeGroup.axisSeg_def, List.length_ofFn]; omega
  have hfst : (FreeGroup.axisSeg hy_ne t₀ (y.toWord.length + 1))[i]'(by omega) = p.1 := by
    simp only [FreeGroup.axisSeg_def, List.getElem_ofFn, FreeGroup.axisLetter_def, hp_eq]
    congr 1
    rw [hti_mod, Int.toNat_natCast]
  have hsnd : (FreeGroup.axisSeg hy_ne t₀ (y.toWord.length + 1))[i + 1]'hlen_seg = p.2 := by
    simp only [FreeGroup.axisSeg_def, List.getElem_ofFn, FreeGroup.axisLetter_def, hp_eq]
    congr 1
  rw [← hfst, ← hsnd]
  exact pair_getElem_infix_local _ i hlen_seg

private lemma mem_cyclicAdjPairs_of_infix_axisSeg {ι : Type*} [DecidableEq ι]
    {x : FreeGroup ι} (hx_ne : x ≠ 1) (u : ℤ) (d : ℕ) {a c : ι × Bool}
    (hinf : [a, c] <:+: FreeGroup.axisSeg hx_ne u d) :
    (a, c) ∈ FreeGroup.cyclicAdjPairs x.toWord := by
  have hL : 0 < x.toWord.length := List.length_pos_iff.mpr (mt FreeGroup.toWord_eq_nil_iff.mp hx_ne)
  have hL_pos : (0 : ℤ) < (x.toWord.length : ℤ) := Nat.cast_pos.mpr hL
  obtain ⟨pre, suf, heq⟩ := hinf
  have hj1 : pre.length + 1 < (FreeGroup.axisSeg hx_ne u d).length := by
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  have ha_eq : a = FreeGroup.axisLetter hx_ne (u + (pre.length : ℤ)) := by
    have hget : (FreeGroup.axisSeg hx_ne u d)[pre.length]'(by omega) = a := by
      simp only [← heq]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
      simp
    simpa [FreeGroup.axisSeg_def] using hget.symm
  have hc_eq : c = FreeGroup.axisLetter hx_ne (u + ((pre.length + 1 : ℕ) : ℤ)) := by
    have hget : (FreeGroup.axisSeg hx_ne u d)[pre.length + 1]'hj1 = c := by
      simp only [← heq]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
      simp
    simpa [FreeGroup.axisSeg_def] using hget.symm
  let r : ℕ := ((u + (pre.length : ℤ)) % (x.toWord.length : ℤ)).toNat
  have hr_nn : 0 ≤ (u + (pre.length : ℤ)) % (x.toWord.length : ℤ) :=
    Int.emod_nonneg _ (ne_of_gt hL_pos)
  have hr_lt_z : (u + (pre.length : ℤ)) % (x.toWord.length : ℤ) < (x.toWord.length : ℤ) :=
    Int.emod_lt_of_pos _ hL_pos
  have hr_lt : r < x.toWord.length := by dsimp only [r]; omega
  have hr1_mod : ((u + ((pre.length + 1 : ℕ) : ℤ)) % (x.toWord.length : ℤ)).toNat =
      (r + 1) % x.toWord.length := by
    have hrcast : (r : ℤ) = (u + (pre.length : ℤ)) % (x.toWord.length : ℤ) :=
      Int.toNat_of_nonneg hr_nn
    have hr_mod : (r : ℤ) % (x.toWord.length : ℤ) = (r : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg r) (Nat.cast_lt.mpr hr_lt)
    have h1 : (u + ((pre.length + 1 : ℕ) : ℤ)) % (x.toWord.length : ℤ) =
        ((r + 1 : ℕ) : ℤ) % (x.toWord.length : ℤ) := by
      calc (u + ((pre.length + 1 : ℕ) : ℤ)) % (x.toWord.length : ℤ)
          = ((u + (pre.length : ℤ)) % (x.toWord.length : ℤ) + 1 % (x.toWord.length : ℤ)) %
              (x.toWord.length : ℤ) := by
            rw [show u + ((pre.length + 1 : ℕ) : ℤ) = (u + (pre.length : ℤ)) + 1 by omega,
              Int.add_emod]
        _ = ((r : ℤ) % (x.toWord.length : ℤ) + 1 % (x.toWord.length : ℤ)) %
              (x.toWord.length : ℤ) := by
            rw [← hrcast, hr_mod]
        _ = ((r + 1 : ℕ) : ℤ) % (x.toWord.length : ℤ) := by
            rw [← Int.add_emod]; norm_cast
    rw [h1, ← Int.natCast_emod, Int.toNat_natCast]
  have ha_w : a = x.toWord[r]'hr_lt := by
    rw [ha_eq, FreeGroup.axisLetter_def]
  have hc_w : c = x.toWord[(r + 1) % x.toWord.length]'(Nat.mod_lt _ hL) := by
    rw [hc_eq, FreeGroup.axisLetter_def]
    congr 1
  cases hw : x.toWord with
  | nil => simp [hw] at hL
  | cons s₀ rest =>
    rw [FreeGroup.cyclicAdjPairs_cons]
    refine List.mem_iff_getElem.mpr ⟨r, ?_, ?_⟩
    · simp only [List.length_zip, List.length_cons, List.length_append, List.length_nil, min_self]
      simpa [hw] using hr_lt
    · simp only [List.getElem_zip]
      refine Prod.ext ?_ ?_
      · simp only [ha_w, hw]
      · have hc_cons : c = (s₀ :: rest)[(r + 1) % (rest.length + 1)]'(Nat.mod_lt _ (by omega)) := by
          simp only [hc_w, hw, List.length_cons]
        rw [hc_cons]
        by_cases hlt : r < rest.length
        · have hmod : (r + 1) % (rest.length + 1) = r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [List.getElem_append_left hlt]
          simp only [hmod, List.getElem_cons_succ]
        · have hr_eq : r = rest.length := by simp [hw] at hr_lt; omega
          simp [hr_eq, Nat.mod_self]

private lemma invRev_infix_iff {ι : Type*} {s t : List (ι × Bool)} :
    FreeGroup.invRev s <:+: t ↔ s <:+: FreeGroup.invRev t := by
  refine ⟨fun ⟨p, q, h⟩ ↦ ⟨FreeGroup.invRev q, FreeGroup.invRev p, ?_⟩,
    fun ⟨p, q, h⟩ ↦ ⟨FreeGroup.invRev q, FreeGroup.invRev p, ?_⟩⟩
  · have h1 := congrArg FreeGroup.invRev h
    simpa [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] using h1
  · have h1 := congrArg FreeGroup.invRev h
    simpa [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] using h1

end AxisOverlapHelpers

/-- Let `w : G` be cyclically reduced with respect to a free basis `b : FreeGroupBasis ι G`. For
any nontrivial element `a : G`, if the edge cardinality of the intersection of their Cayley axes
satisfies `((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w`, then `b.whiteheadGraph w` is
a subgraph of `b.whiteheadGraph (a ^ k)` for some integer `k : ℤ`. -/
theorem whiteheadGraph_le_zpow_of_le_axisInterLength {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) {w a : G}
    (hw : b.IsCyclicallyReduced w) (ha : a ≠ 1)
    (hinter : ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w) :
    ∃ k : ℤ, b.whiteheadGraph w ≤ b.whiteheadGraph (a ^ k) := by
  classical
  refine ⟨1, ?_⟩
  rw [zpow_one]
  by_cases hw1 : w = 1
  · subst hw1; simp
  · set y : FreeGroup ι := b.repr w
    have hy_ne : y ≠ 1 := by simpa [y] using hw1
    have hy_cyc : FreeGroup.IsCyclicallyReduced y.toWord :=
      b.isCyclicallyReduced_iff_toWord.mp hw
    set z : FreeGroup ι := b.repr a
    have hz_ne : z ≠ 1 := by simpa [z] using ha
    set c : FreeGroup ι := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator z.toWord)
    set x : FreeGroup ι := FreeGroup.mk (FreeGroup.reduceCyclically z.toWord)
    have hx_cyc : FreeGroup.IsCyclicallyReduced x.toWord :=
      FreeGroup.isCyclicallyReduced_mk_reduceCyclically z
    have hx_ne : x ≠ 1 := FreeGroup.mk_reduceCyclically_ne_one_iff.mpr hz_ne
    have hred_z : FreeGroup.IsReduced (FreeGroup.reduceCyclically z.toWord) :=
      (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord).isReduced
    have hx_word : x.toWord = FreeGroup.reduceCyclically z.toWord := by
      dsimp only [x]; rw [FreeGroup.toWord_mk, hred_z.reduce_eq]
    have haxis_z : FreeGroup.axisEdges z = (Prod.map (c * ·) id) '' FreeGroup.rawAxis x :=
      FreeGroup.axisEdges_eq_image_rawAxis_reduceCyclically hz_ne
    have haxis_y : FreeGroup.axisEdges y = FreeGroup.rawAxis y := by
      rw [FreeGroup.axisEdges_of_isCyclicallyReduced hy_cyc, ite_eq_right hy_ne,
        ← FreeGroup.rawAxis_def]
    set m : ℕ := y.toWord.length
    have hm_eq : b.wordLength w = m := by
      rw [b.wordLength_eq_norm, FreeGroup.norm]
    have hcard_shift : ((m + 1 : ℕ) : ℕ∞) ≤
        (FreeGroup.rawAxis x ∩ ((Prod.map (c⁻¹ * ·) id) '' FreeGroup.rawAxis y)).encard := by
      have himg_eq : (Prod.map (c⁻¹ * ·) id) '' (FreeGroup.axisEdges z ∩ FreeGroup.axisEdges y) =
          FreeGroup.rawAxis x ∩ ((Prod.map (c⁻¹ * ·) id) '' FreeGroup.rawAxis y) := by
        rw [Set.image_inter (FreeGroup.leftMul_prodMap_injective c⁻¹), haxis_z, haxis_y,
          FreeGroup.set_image_prodMap_leftMul_comp]
        have hcomp_id : Prod.map (c⁻¹ * c * ·) (id : ι → ι) = id := by
          ext ⟨g, i⟩ <;> simp
        rw [hcomp_id, Set.image_id]
      rw [← himg_eq, (FreeGroup.leftMul_prodMap_injective c⁻¹).encard_image, ← hm_eq]
      simpa [b.axisInterLength_def, b.axisEdges_def, z, y] using hinter
    obtain ⟨t₀, ht₀⟩ := FreeGroup.exists_leftMul_interval_of_le_encard_inter
      hx_cyc hy_cyc hy_ne c⁻¹ (d := m + 1) (by omega) hcard_shift
    have h0_mem : Prod.map (c⁻¹ * ·) id (FreeGroup.axisEdge hy_ne t₀) ∈ FreeGroup.rawAxis x := by
      simpa using ht₀ 0 (by omega)
    have hm_mem : Prod.map (c⁻¹ * ·) id (FreeGroup.axisEdge hy_ne (t₀ + (m : ℤ))) ∈
        FreeGroup.rawAxis x := ht₀ m (by omega)
    rw [← FreeGroup.range_axisEdge_eq_rawAxis hx_ne] at h0_mem hm_mem
    obtain ⟨s₀, hs₀⟩ := h0_mem
    obtain ⟨s_m, hs_m⟩ := hm_mem
    have hu₁_ex : ∃ u₁ : ℤ, c⁻¹ * FreeGroup.axisVertex y t₀ = FreeGroup.axisVertex x u₁ := by
      rw [FreeGroup.axisEdge_def, FreeGroup.axisEdge_def,
        ← FreeGroup.cayleyLetterEdge_leftMul] at hs₀
      have hmem : c⁻¹ * FreeGroup.axisVertex y t₀ ∈
          edgeEndpoints (FreeGroup.cayleyLetterEdge (c⁻¹ * FreeGroup.axisVertex y t₀)
            (FreeGroup.axisLetter hy_ne t₀)) := by
        rw [edgeEndpoints_cayleyLetterEdge]; exact Set.mem_insert _ _
      rw [← hs₀, edgeEndpoints_cayleyLetterEdge, ← FreeGroup.axisVertex_add_one hx_ne s₀] at hmem
      rcases hmem with h | h
      · exact ⟨s₀, h⟩
      · exact ⟨s₀ + 1, h⟩
    have hu₂_ex : ∃ u₂ : ℤ,
        c⁻¹ * FreeGroup.axisVertex y (t₀ + ((m + 1 : ℕ) : ℤ)) = FreeGroup.axisVertex x u₂ := by
      rw [FreeGroup.axisEdge_def, FreeGroup.axisEdge_def,
        ← FreeGroup.cayleyLetterEdge_leftMul] at hs_m
      have hstep_y : c⁻¹ * FreeGroup.axisVertex y (t₀ + ((m + 1 : ℕ) : ℤ)) =
          (c⁻¹ * FreeGroup.axisVertex y (t₀ + (m : ℤ))) *
            FreeGroup.mk [FreeGroup.axisLetter hy_ne (t₀ + (m : ℤ))] := by
        rw [show t₀ + ((m + 1 : ℕ) : ℤ) = (t₀ + (m : ℤ)) + 1 by omega,
          FreeGroup.axisVertex_add_one hy_ne, mul_assoc]
      have hmem : c⁻¹ * FreeGroup.axisVertex y (t₀ + ((m + 1 : ℕ) : ℤ)) ∈
          edgeEndpoints (FreeGroup.cayleyLetterEdge (c⁻¹ * FreeGroup.axisVertex y (t₀ + (m : ℤ)))
            (FreeGroup.axisLetter hy_ne (t₀ + (m : ℤ)))) := by
        rw [edgeEndpoints_cayleyLetterEdge, hstep_y]; exact Set.mem_insert_of_mem _ rfl
      rw [← hs_m, edgeEndpoints_cayleyLetterEdge, ← FreeGroup.axisVertex_add_one hx_ne s_m] at hmem
      rcases hmem with h | h
      · exact ⟨s_m, h⟩
      · exact ⟨s_m + 1, h⟩
    obtain ⟨u₁, hu₁⟩ := hu₁_ex
    obtain ⟨u₂, hu₂⟩ := hu₂_ex
    have hdiff_y : (c⁻¹ * FreeGroup.axisVertex y t₀)⁻¹ *
        (c⁻¹ * FreeGroup.axisVertex y (t₀ + ((m + 1 : ℕ) : ℤ))) =
        FreeGroup.mk (FreeGroup.axisSeg hy_ne t₀ (m + 1)) := by
      rw [FreeGroup.axisVertex_add_nat hy_ne t₀ (m + 1)]
      group
    have hseg_eq : (∃ d' : ℕ, FreeGroup.axisSeg hy_ne t₀ (m + 1) = FreeGroup.axisSeg hx_ne u₁ d') ∨
        (∃ d' : ℕ, FreeGroup.axisSeg hy_ne t₀ (m + 1) =
          FreeGroup.invRev (FreeGroup.axisSeg hx_ne u₂ d')) := by
      by_cases hle : u₁ ≤ u₂
      · refine Or.inl ⟨(u₂ - u₁).toNat, ?_⟩
        have hu₂_eq : u₂ = u₁ + ((u₂ - u₁).toNat : ℤ) := by omega
        have hx_step : FreeGroup.axisVertex x u₂ =
            FreeGroup.axisVertex x u₁ *
              FreeGroup.mk (FreeGroup.axisSeg hx_ne u₁ (u₂ - u₁).toNat) := by
          conv_lhs => rw [hu₂_eq]
          exact FreeGroup.axisVertex_add_nat hx_ne u₁ (u₂ - u₁).toNat
        have hmk_eq : FreeGroup.mk (FreeGroup.axisSeg hy_ne t₀ (m + 1)) =
            FreeGroup.mk (FreeGroup.axisSeg hx_ne u₁ (u₂ - u₁).toNat) := by
          rw [← hdiff_y, hu₁, hu₂, hx_step, inv_mul_cancel_left]
        have htw := congrArg FreeGroup.toWord hmk_eq
        rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk,
          (FreeGroup.isReduced_axisSeg hy_cyc hy_ne t₀ (m + 1)).reduce_eq,
          (FreeGroup.isReduced_axisSeg hx_cyc hx_ne u₁ (u₂ - u₁).toNat).reduce_eq] at htw
      · refine Or.inr ⟨(u₁ - u₂).toNat, ?_⟩
        have hu₁_eq : u₁ = u₂ + ((u₁ - u₂).toNat : ℤ) := by omega
        have hx_step : FreeGroup.axisVertex x u₁ =
            FreeGroup.axisVertex x u₂ *
              FreeGroup.mk (FreeGroup.axisSeg hx_ne u₂ (u₁ - u₂).toNat) := by
          conv_lhs => rw [hu₁_eq]
          exact FreeGroup.axisVertex_add_nat hx_ne u₂ (u₁ - u₂).toNat
        have hmk_eq : FreeGroup.mk (FreeGroup.axisSeg hy_ne t₀ (m + 1)) =
            FreeGroup.mk (FreeGroup.invRev (FreeGroup.axisSeg hx_ne u₂ (u₁ - u₂).toNat)) := by
          rw [← FreeGroup.inv_mk, ← hdiff_y, hu₁, hu₂, hx_step]
          group
        have htw := congrArg FreeGroup.toWord hmk_eq
        rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk,
          (FreeGroup.isReduced_axisSeg hy_cyc hy_ne t₀ (m + 1)).reduce_eq,
          (FreeGroup.IsReduced.invRev
            (FreeGroup.isReduced_axisSeg hx_cyc hx_ne u₂ (u₁ - u₂).toNat)).reduce_eq] at htw
    intro v₁ v₂ hadj
    rw [b.whiteheadGraph_adj_iff,
      FreeGroup.reduceCyclically_eq_self_of_isCyclicallyReduced hy_cyc] at hadj
    rw [b.whiteheadGraph_adj_iff, ← hx_word]
    refine ⟨hadj.1, ?_⟩
    rcases hseg_eq with ⟨d', hseg⟩ | ⟨d', hseg⟩
    · refine hadj.2.imp (fun h1 ↦ ?_) (fun h2 ↦ ?_)
      · have hinf := infix_axisSeg_of_mem_cyclicAdjPairs hy_ne t₀ h1
        rw [hseg] at hinf
        exact mem_cyclicAdjPairs_of_infix_axisSeg hx_ne u₁ d' hinf
      · have hinf := infix_axisSeg_of_mem_cyclicAdjPairs hy_ne t₀ h2
        rw [hseg] at hinf
        exact mem_cyclicAdjPairs_of_infix_axisSeg hx_ne u₁ d' hinf
    · rcases hadj.2 with h1 | h2
      · right
        have hinf := infix_axisSeg_of_mem_cyclicAdjPairs hy_ne t₀ h1
        rw [hseg] at hinf
        have hrev : [v₂, FreeGroup.SignedGen.bar v₁] <:+: FreeGroup.axisSeg hx_ne u₂ d' := by
          simpa [FreeGroup.invRev, FreeGroup.SignedGen.bar_def, FreeGroup.SignedGen.bar_bar] using
            invRev_infix_iff.mpr hinf
        exact mem_cyclicAdjPairs_of_infix_axisSeg hx_ne u₂ d' hrev
      · left
        have hinf := infix_axisSeg_of_mem_cyclicAdjPairs hy_ne t₀ h2
        rw [hseg] at hinf
        have hrev : [v₁, FreeGroup.SignedGen.bar v₂] <:+: FreeGroup.axisSeg hx_ne u₂ d' := by
          simpa [FreeGroup.invRev, FreeGroup.SignedGen.bar_def, FreeGroup.SignedGen.bar_bar] using
            invRev_infix_iff.mpr hinf
        exact mem_cyclicAdjPairs_of_infix_axisSeg hx_ne u₂ d' hrev

/-! ### Theorems 3.3 and 3.4: Geometric Criteria for Non-Simple Elements -/

/-- Let `w : G` be a non-simple element in a group admitting a free basis
`b : FreeGroupBasis (Fin r) G` of rank `2 ≤ r` that minimizes `b.wordLength w`. For any nontrivial
element `a : G`, if `((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w`, then `a` is again
non-simple. -/
theorem not_isSimpleElement_of_le_axisInterLength {G : Type*} [Group G] {r : ℕ}
    (hr : 2 ≤ r) (b : FreeGroupBasis (Fin r) G) {w a : G}
    (hw_nsimp : ¬ Group.IsSimpleElement w) (hw_min : b.MinimizesLength w)
    (ha : a ≠ 1) (hinter : ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w) :
    ¬ Group.IsSimpleElement a := by
  have hw_cyc : b.IsCyclicallyReduced w := isCyclicallyReduced_of_minimizesLength hw_min
  obtain ⟨k, hle⟩ := whiteheadGraph_le_zpow_of_le_axisInterLength b hw_cyc ha hinter
  have hno_w : ¬ (b.whiteheadGraph w).HasDisconnectingVertex :=
    not_hasDisconnectingVertex_whiteheadGraph_of_minimizesLength b hw_nsimp hw_min
  have hno_ak : ¬ (b.whiteheadGraph (a ^ k)).HasDisconnectingVertex :=
    not_hasDisconnectingVertex_whiteheadGraph_of_le b hle hno_w
  intro ha_simp
  exact hno_ak
    (hasDisconnectingVertex_whiteheadGraph_of_isSimpleElement hr b (isSimpleElement_zpow ha_simp k))

/-- Let `w : G` be a test element for monomorphisms in a group admitting a free basis
`b : FreeGroupBasis (Fin r) G` of rank `2 ≤ r` that minimizes `b.wordLength w`. For any nontrivial
element `a : G`, if `((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w`, then `a` is again a
test element for monomorphisms. -/
theorem isMonoTestElement_of_le_axisInterLength {G : Type*} [Group G] {r : ℕ}
    (hr : 2 ≤ r) (b : FreeGroupBasis (Fin r) G) {w a : G}
    (hw_mono : Group.IsMonoTestElement w) (hw_min : b.MinimizesLength w)
    (ha : a ≠ 1) (hinter : ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w) :
    Group.IsMonoTestElement a := by
  have hturn := (turner_retract_and_freeFactor_theorem b).2
  have hw_nsimp : ¬ Group.IsSimpleElement w := (hturn w).mp hw_mono
  exact (hturn a).mpr (not_isSimpleElement_of_le_axisInterLength hr b hw_nsimp hw_min ha hinter)

/-- Specialization of `isMonoTestElement_of_le_axisInterLength` when `w : G` is a Shpilrain test
element. -/
theorem isMonoTestElement_of_isTestElement_of_le_axisInterLength {G : Type*} [Group G] {r : ℕ}
    (hr : 2 ≤ r) (b : FreeGroupBasis (Fin r) G) {w a : G}
    (hw_test : Group.IsTestElement w) (hw_min : b.MinimizesLength w)
    (ha : a ≠ 1) (hinter : ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w) :
    Group.IsMonoTestElement a :=
  isMonoTestElement_of_le_axisInterLength hr b hw_test.isMonoTestElement hw_min ha hinter

/-! ### Corollaries 3.5, 3.6, Remark 3.7, and Example 3.8 -/

section SubwordAndPrefixHelpers

private lemma toWord_mul_basis_of_head?_eq {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]
    (b : FreeGroupBasis ι G) {w : G} (hw_cyc : b.IsCyclicallyReduced w)
    {i₀ : ι} (hw_head : (b.repr w).toWord.head? = some (i₀, true)) :
    (b.repr (w * b i₀)).toWord = (b.repr w).toWord ++ [(i₀, true)] := by
  rw [b.isCyclicallyReduced_iff_toWord, FreeGroup.isCyclicallyReduced_iff_head_getLast] at hw_cyc
  have hred_append : FreeGroup.IsReduced ((b.repr w).toWord ++ [(i₀, true)]) := by
    refine FreeGroup.isReduced_append_of_boundary hw_cyc.1 FreeGroup.IsReduced.singleton ?_
    intro a c ha hc heq
    simp only [List.head?_singleton, Option.some.injEq] at hc
    subst hc
    exact hw_cyc.2 (i₀, true) a hw_head ha (by rw [heq, FreeGroup.SignedGen.bar_bar])
  conv_lhs =>
    rw [map_mul, b.repr_apply_coe, ← FreeGroup.mk_toWord (x := b.repr w),
      show FreeGroup.of i₀ = FreeGroup.mk [(i₀, true)] from rfl,
      FreeGroup.mul_mk, FreeGroup.toWord_mk, hred_append.reduce_eq]

private lemma wordLength_mul_basis_eq_of_head?_eq {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]
    (b : FreeGroupBasis ι G) {w : G} (hw_cyc : b.IsCyclicallyReduced w)
    {i₀ : ι} (hw_head : (b.repr w).toWord.head? = some (i₀, true)) :
    b.wordLength (w * b i₀) = b.wordLength w + 1 := by
  rw [b.wordLength_eq_norm, b.wordLength_eq_norm, FreeGroup.norm, FreeGroup.norm,
    toWord_mul_basis_of_head?_eq b hw_cyc hw_head, List.length_append, List.length_singleton]

private lemma isCyclicallyReduced_mul_basis_of_head?_eq {G : Type*} [Group G] {ι : Type*}
    [DecidableEq ι] (b : FreeGroupBasis ι G) {w : G} (hw_cyc : b.IsCyclicallyReduced w)
    {i₀ : ι} (hw_head : (b.repr w).toWord.head? = some (i₀, true)) :
    b.IsCyclicallyReduced (w * b i₀) := by
  have htoWord := toWord_mul_basis_of_head?_eq b hw_cyc hw_head
  rw [b.isCyclicallyReduced_iff_toWord, FreeGroup.isCyclicallyReduced_iff_head_getLast] at hw_cyc ⊢
  have hred_append : FreeGroup.IsReduced ((b.repr w).toWord ++ [(i₀, true)]) := by
    refine FreeGroup.isReduced_append_of_boundary hw_cyc.1 FreeGroup.IsReduced.singleton ?_
    intro a c ha hc heq
    simp only [List.head?_singleton, Option.some.injEq] at hc
    subst hc
    exact hw_cyc.2 (i₀, true) a hw_head ha (by rw [heq, FreeGroup.SignedGen.bar_bar])
  rw [htoWord]
  refine ⟨hred_append, fun a c ha hc heq ↦ ?_⟩
  rw [List.head?_append_of_ne_nil _ (by intro h; rw [h] at hw_head; simp at hw_head),
    hw_head, Option.some.injEq] at ha
  rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
    Option.some.injEq] at hc
  subst ha hc
  simp [FreeGroup.SignedGen.bar_mk] at heq

private lemma le_axisInterLength_of_mul_first_prefix {G : Type*} [Group G] {ι : Type*}
    [DecidableEq ι] (b : FreeGroupBasis ι G) {w rest a_rot : G}
    (hw_cyc : b.IsCyclicallyReduced w) {i₀ : ι}
    (hw_head : (b.repr w).toWord.head? = some (i₀, true))
    (ha_eq : a_rot = w * b i₀ * rest)
    (ha_len : b.wordLength a_rot = b.wordLength w + 1 + b.wordLength rest)
    (ha_cyc : b.IsCyclicallyReduced a_rot) :
    ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a_rot w := by
  have hy_cyc : FreeGroup.IsCyclicallyReduced (b.repr w).toWord :=
    b.isCyclicallyReduced_iff_toWord.mp hw_cyc
  have hy_ne : b.repr w ≠ 1 := by
    intro h1; rw [h1, FreeGroup.toWord_one] at hw_head; simp at hw_head
  have hx_cyc : FreeGroup.IsCyclicallyReduced (b.repr a_rot).toWord :=
    b.isCyclicallyReduced_iff_toWord.mp ha_cyc
  have hx_ne : b.repr a_rot ≠ 1 := by
    intro h1
    have hl : b.wordLength a_rot = 0 := by
      rw [b.wordLength_eq_norm, h1, FreeGroup.norm_one]
    omega
  have hw_x0_len : b.wordLength (w * b i₀) = b.wordLength w + 1 :=
    wordLength_mul_basis_eq_of_head?_eq b hw_cyc hw_head
  have hpref : b.IsWordPrefix (w * b i₀) a_rot := by
    rw [b.isWordPrefix_iff_wordLength_add_eq]
    have hcancel : (w * b i₀)⁻¹ * a_rot = rest := by rw [ha_eq]; group
    rw [hcancel, hw_x0_len]
    omega
  obtain ⟨suf, hx_word⟩ := b.isWordPrefix_iff_toWord_prefix.mp hpref
  rw [toWord_mul_basis_of_head?_eq b hw_cyc hw_head] at hx_word
  set m : ℕ := (b.repr w).toWord.length
  have hm_eq : b.wordLength w = m := by rw [b.wordLength_eq_norm, FreeGroup.norm]
  have hy2_word : ((b.repr w) ^ (2 : ℕ)).toWord = (b.repr w).toWord ++ (b.repr w).toWord := by
    have hrep := hy_cyc.flatten_replicate 2
    rw [FreeGroup.toWord_pow, hrep.isReduced.reduce_eq]
    simp [List.replicate_succ]
  have hpre_eq : (b.repr a_rot).toWord.take (m + 1) =
      ((b.repr w) ^ (2 : ℕ)).toWord.take (m + 1) := by
    cases hww : (b.repr w).toWord with
    | nil => rw [hww] at hw_head; simp at hw_head
    | cons s₀ wtail =>
      rw [hww, List.head?_cons, Option.some.injEq] at hw_head
      subst hw_head
      let P : List (ι × Bool) := ((i₀, true) :: wtail) ++ [(i₀, true)]
      have hP_len : m + 1 = P.length := by simp [P, m, hww]
      have ha_P : (b.repr a_rot).toWord = P ++ suf := by simpa [P, hww] using hx_word.symm
      have hy2_P : ((b.repr w) ^ (2 : ℕ)).toWord = P ++ wtail := by
        simp [P, hy2_word, hww, List.append_assoc]
      rw [hP_len, ha_P, hy2_P, List.take_left, List.take_left]
  have hx_len_ge : m + 1 ≤ (b.repr a_rot).toWord.length := by
    have h1 := congrArg List.length hx_word
    simp only [List.length_append, List.length_singleton] at h1
    omega
  have hy2_len_ge : m + 1 ≤ ((b.repr w) ^ (2 : ℕ)).toWord.length := by
    rw [hy2_word, List.length_append]
    have hm_pos : 1 ≤ m := List.length_pos_iff.mpr (mt FreeGroup.toWord_eq_nil_iff.mp hy_ne)
    omega
  let f : Fin (m + 1) → FreeGroup ι × ι := fun j ↦
    FreeGroup.cayleyLetterEdge
      (FreeGroup.mk ((b.repr a_rot).toWord.take j.1))
      ((b.repr a_rot).toWord[j.1]'(lt_of_lt_of_le j.2 hx_len_ge))
  have hf_mem : ∀ j : Fin (m + 1),
      f j ∈ FreeGroup.axisEdges (b.repr a_rot) ∩ FreeGroup.axisEdges (b.repr w) := by
    intro j
    have hmem_x : f j ∈ FreeGroup.geodesicEdges (b.repr a_rot) :=
      (FreeGroup.mem_geodesicEdges_iff_exists_idx _ _).mpr
        ⟨j.1, lt_of_lt_of_le j.2 hx_len_ge, rfl⟩
    have htake_j : (b.repr a_rot).toWord.take j.1 = ((b.repr w) ^ (2 : ℕ)).toWord.take j.1 := by
      have h := congrArg (List.take j.1) hpre_eq
      rwa [List.take_take, List.take_take, Nat.min_eq_left (le_of_lt j.2)] at h
    have hget_j : (b.repr a_rot).toWord[j.1]'(lt_of_lt_of_le j.2 hx_len_ge) =
        ((b.repr w) ^ (2 : ℕ)).toWord[j.1]'(lt_of_lt_of_le j.2 hy2_len_ge) := by
      have h1 : ((b.repr a_rot).toWord.take (m + 1))[j.1]'(by simp; omega) =
          (((b.repr w) ^ (2 : ℕ)).toWord.take (m + 1))[j.1]'(by simp; omega) := by
        simp only [hpre_eq]
      simpa [List.getElem_take] using h1
    have hmem_y2 : f j ∈ FreeGroup.geodesicEdges ((b.repr w) ^ (2 : ℕ)) := by
      refine (FreeGroup.mem_geodesicEdges_iff_exists_idx _ _).mpr
        ⟨j.1, lt_of_lt_of_le j.2 hy2_len_ge, ?_⟩
      dsimp only [f]
      rw [htake_j, hget_j]
    refine ⟨?_, ?_⟩
    · rw [FreeGroup.axisEdges_of_isCyclicallyReduced hx_cyc, ite_eq_right hx_ne,
        ← FreeGroup.rawAxis_def]
      exact FreeGroup.geodesicEdges_subset_rawAxis _ hmem_x
    · rw [FreeGroup.axisEdges_of_isCyclicallyReduced hy_cyc, ite_eq_right hy_ne,
        ← FreeGroup.rawAxis_def,
        ← FreeGroup.rawAxis_zpow hy_cyc (k := ((2 : ℕ) : ℤ)) (by decide), zpow_natCast]
      exact FreeGroup.geodesicEdges_subset_rawAxis _ hmem_y2
  have hf_eq_axisEdge : ∀ j : Fin (m + 1), f j = FreeGroup.axisEdge hx_ne (j.1 : ℤ) := by
    intro j
    have hj_lt : (j.1 : ℤ) < ((b.repr a_rot).toWord.length : ℤ) :=
      Nat.cast_lt.mpr (lt_of_lt_of_le j.2 hx_len_ge)
    have hdiv : (j.1 : ℤ) / ((b.repr a_rot).toWord.length : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hj_lt
    have hmod : ((j.1 : ℤ) % ((b.repr a_rot).toWord.length : ℤ)).toNat = j.1 := by
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hj_lt, Int.toNat_natCast]
    rw [FreeGroup.axisEdge_def, FreeGroup.axisVertex_def, FreeGroup.axisLetter_def]
    simp only [hdiv, zpow_zero, one_mul, hmod, f]
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    rw [hf_eq_axisEdge, hf_eq_axisEdge] at h
    exact Fin.ext (Int.ofNat.inj (FreeGroup.axisEdge_injective hx_cyc hx_ne h))
  rw [hm_eq, b.axisInterLength_def, b.axisEdges_def, b.axisEdges_def]
  have hsub : f '' Set.univ ⊆
      FreeGroup.axisEdges (b.repr a_rot) ∩ FreeGroup.axisEdges (b.repr w) := by
    rintro _ ⟨j, _, rfl⟩; exact hf_mem j
  calc ((m + 1 : ℕ) : ℕ∞)
      = (Set.univ : Set (Fin (m + 1))).encard := by simp
    _ = (f '' Set.univ).encard := (hf_inj.encard_image Set.univ).symm
    _ ≤ (FreeGroup.axisEdges (b.repr a_rot) ∩ FreeGroup.axisEdges (b.repr w)).encard :=
        Set.encard_le_encard hsub

private lemma exists_conj_le_axisInterLength_of_hasSubword_mul_first {G : Type*} [Group G]
    {r : ℕ} (hr : 1 ≤ r) (b : FreeGroupBasis (Fin r) G) {w a : G}
    (hw_cyc : b.IsCyclicallyReduced w) (ha_cyc : b.IsCyclicallyReduced a)
    (hw_head : (b.repr w).toWord.head? = some ((⟨0, hr⟩ : Fin r), true))
    (hsub : b.HasSubword (w * b ⟨0, hr⟩) a) :
    ∃ a_rot : G, IsConj a a_rot ∧ ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a_rot w := by
  obtain ⟨a', a'', ha_eq, ha_len⟩ := b.hasSubword_iff_exists_mul.mp hsub
  let a_rot : G := w * b ⟨0, hr⟩ * (a'' * a')
  have ha_conj : a = a' * a_rot * a'⁻¹ := by
    dsimp only [a_rot]; rw [ha_eq]; group
  have hconj : IsConj a a_rot :=
    isConj_iff.mpr ⟨a'⁻¹, by rw [ha_conj]; group⟩
  have hw_x0 : b.wordLength (w * b ⟨0, hr⟩) = b.wordLength w + 1 :=
    wordLength_mul_basis_eq_of_head?_eq b hw_cyc hw_head
  have hge1 : b.wordLength a ≤ b.wordLength a_rot := by
    rw [b.isCyclicallyReduced_iff_wordLength_eq_cyclicLength.mp ha_cyc, ha_conj,
      b.cyclicLength_conj]
    exact b.cyclicLength_le_wordLength a_rot
  have hge2 : b.wordLength (a'' * a') ≤ b.wordLength a'' + b.wordLength a' :=
    b.wordLength_mul_le a'' a'
  have hle1 : b.wordLength a_rot ≤ b.wordLength w + 1 + b.wordLength (a'' * a') := by
    calc b.wordLength a_rot
        = b.wordLength ((w * b ⟨0, hr⟩) * (a'' * a')) := rfl
      _ ≤ b.wordLength (w * b ⟨0, hr⟩) + b.wordLength (a'' * a') := b.wordLength_mul_le _ _
      _ = b.wordLength w + 1 + b.wordLength (a'' * a') := by rw [hw_x0]
  have ha_rot_len : b.wordLength a_rot = b.wordLength w + 1 + b.wordLength (a'' * a') := by
    omega
  have ha_rot_cyc : b.IsCyclicallyReduced a_rot := by
    rw [b.isCyclicallyReduced_iff_wordLength_eq_cyclicLength]
    have hc_eq : b.cyclicLength a_rot = b.wordLength a := by
      rw [← b.cyclicLength_conj a' a_rot, ← ha_conj,
        ← b.isCyclicallyReduced_iff_wordLength_eq_cyclicLength.mp ha_cyc]
    omega
  exact ⟨a_rot, hconj,
    le_axisInterLength_of_mul_first_prefix b hw_cyc hw_head rfl ha_rot_len ha_rot_cyc⟩

private def powerTwoWord (k : ℕ) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun i ↦ [(i, true), (i, true)]

private lemma isReduced_powerTwoWord (k : ℕ) :
    FreeGroup.IsReduced (powerTwoWord k) := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro i hi _
  have htrue : ∀ p ∈ powerTwoWord k, p.2 = true := by
    intro p hp
    rw [powerTwoWord, List.mem_flatMap] at hp
    rcases hp with ⟨j, _, hj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  have h1 := htrue _ (List.getElem_mem (n := i) (by omega))
  have h2 := htrue _ (List.getElem_mem (n := i + 1) hi)
  exact h1.trans h2.symm

private lemma mk_flatMap_pair_true {k : ℕ} (L : List (Fin k)) :
    FreeGroup.mk (L.flatMap fun i ↦ [(i, true), (i, true)]) =
      (L.map fun i ↦ (FreeGroup.of i) ^ (2 : ℕ)).prod := by
  induction L with
  | nil => rw [List.flatMap_nil, List.map_nil, List.prod_nil, ← FreeGroup.one_eq_mk]
  | cons i is ih =>
    rw [List.flatMap_cons, List.map_cons, List.prod_cons, ← FreeGroup.mul_mk, ih, pow_two]
    rfl

private lemma mk_powerTwoWord (k : ℕ) :
    FreeGroup.mk (powerTwoWord k) = FreeGroup.powerProduct k 2 := by
  rw [FreeGroup.powerProduct_def]
  exact mk_flatMap_pair_true (List.finRange k)

private lemma powerProduct_two_toWord_head? (m : ℕ) :
    (FreeGroup.powerProduct (m + 1) 2).toWord.head? = some ((0 : Fin (m + 1)), true) := by
  rw [← mk_powerTwoWord, FreeGroup.toWord_mk, (isReduced_powerTwoWord (m + 1)).reduce_eq,
    powerTwoWord, List.finRange_succ]
  rfl

private def commBlockLocal (n : ℕ) (j : Fin n) : List (Fin (2 * n) × Bool) :=
  [(⟨2 * j.1, by omega⟩, true), (⟨2 * j.1 + 1, by omega⟩, true),
   (⟨2 * j.1, by omega⟩, false), (⟨2 * j.1 + 1, by omega⟩, false)]

private def commWordLocal (n : ℕ) : List (Fin (2 * n) × Bool) :=
  (List.finRange n).flatMap (commBlockLocal n)

private lemma isReduced_commWordLocal_aux (n : ℕ) :
    ∀ (L : List (Fin n)), List.IsChain (fun a b : Fin n ↦ a.1 < b.1) L →
      FreeGroup.IsReduced (L.flatMap (commBlockLocal n))
  | [], _ => FreeGroup.IsReduced.nil
  | j :: js, hl => by
      have hjs : FreeGroup.IsReduced (js.flatMap (commBlockLocal n)) :=
        isReduced_commWordLocal_aux n js (List.isChain_cons.mp hl).2
      have hblk : FreeGroup.IsReduced (commBlockLocal n j) := by
        dsimp only [commBlockLocal]
        refine (FreeGroup.isReduced_cons_cons_iff _ _ _).mpr
          ⟨by simp [FreeGroup.SignedGen.bar_mk],
            (FreeGroup.isReduced_cons_cons_iff _ _ _).mpr
              ⟨by simp [FreeGroup.SignedGen.bar_mk],
                (FreeGroup.isReduced_cons_cons_iff _ _ _).mpr
                  ⟨by simp [FreeGroup.SignedGen.bar_mk],
                    FreeGroup.IsReduced.singleton⟩⟩⟩
      rw [List.flatMap_cons]
      refine FreeGroup.isReduced_append_of_boundary hblk hjs fun a b ha hb ↦ ?_
      dsimp only [commBlockLocal] at ha
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      cases js with
      | nil => simp at hb
      | cons j' _ =>
        rw [List.flatMap_cons] at hb; dsimp only [commBlockLocal] at hb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
        subst hb
        have hlt : j.1 < j'.1 := (List.isChain_cons_cons.mp hl).1
        intro hbar
        have h1 := congrArg (fun p ↦ p.1.1) hbar
        simp at h1; omega

private lemma mk_flatMap_commBlock {n : ℕ} (L : List (Fin n)) :
    FreeGroup.mk (L.flatMap (commBlockLocal n)) =
      (L.map fun j ↦
        ⁅FreeGroup.of (⟨2 * j.1, by omega⟩ : Fin (2 * n)),
          FreeGroup.of (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n))⁆).prod := by
  induction L with
  | nil => rw [List.flatMap_nil, List.map_nil, List.prod_nil, ← FreeGroup.one_eq_mk]
  | cons j js ih =>
    rw [List.flatMap_cons, List.map_cons, List.prod_cons, ← FreeGroup.mul_mk, ih,
      commutatorElement_def]
    congr 1

private lemma mk_commWordLocal (n : ℕ) :
    FreeGroup.mk (commWordLocal n) = FreeGroup.commutatorProduct n := by
  rw [FreeGroup.commutatorProduct_def]
  exact mk_flatMap_commBlock (List.finRange n)

private lemma commutatorProduct_toWord_head? (m : ℕ) :
    (FreeGroup.commutatorProduct (m + 1)).toWord.head? =
      some ((0 : Fin (2 * (m + 1))), true) := by
  have hred : FreeGroup.IsReduced (commWordLocal (m + 1)) :=
    isReduced_commWordLocal_aux (m + 1) (List.finRange (m + 1))
      (List.isChain_iff_getElem.mpr fun _ _ ↦ by simp)
  rw [← mk_commWordLocal, FreeGroup.toWord_mk, hred.reduce_eq, commWordLocal,
    List.finRange_succ, List.flatMap_cons, commBlockLocal]
  rfl

private lemma wordLength_le_mul_basis_add_one {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (w : G) (i : ι) :
    b.wordLength w ≤ b.wordLength (w * b i) + 1 := by
  calc b.wordLength w
      = b.wordLength ((w * b i) * (b i)⁻¹) := by group
    _ ≤ b.wordLength (w * b i) + b.wordLength (b i)⁻¹ := b.wordLength_mul_le _ _
    _ = b.wordLength (w * b i) + 1 := by simp

private lemma not_isTestElement_of_end_mem_zpowers {G : Type*} [Group G] {r : ℕ}
    (hr : 2 ≤ r) (b : FreeGroupBasis (Fin r) G) {u : G} (φ : G →* G)
    (hfix : φ u = u) (hzpow : ∀ j : Fin r, φ (b j) ∈ Subgroup.zpowers u) :
    ¬ Group.IsTestElement u := by
  intro htest
  have hsurj : Function.Surjective φ := ((Group.isTestElement_iff.mp htest) φ hfix).surjective
  have hrange : φ.range ≤ Subgroup.zpowers u := by
    rintro y ⟨x, rfl⟩
    have hx_mem : x ∈ Subgroup.closure (Set.range b) := by
      rw [b.closure_range]; trivial
    induction hx_mem using Subgroup.closure_induction with
    | mem _ h => rcases h with ⟨j, rfl⟩; exact hzpow j
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
    | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  obtain ⟨x₀, hx₀⟩ := hsurj (b ⟨0, by omega⟩)
  obtain ⟨x₁, hx₁⟩ := hsurj (b ⟨1, by omega⟩)
  obtain ⟨m₀, hm₀⟩ := Subgroup.mem_zpowers_iff.mp (hrange ⟨x₀, hx₀⟩)
  obtain ⟨m₁, hm₁⟩ := Subgroup.mem_zpowers_iff.mp (hrange ⟨x₁, hx₁⟩)
  have hcomm : b ⟨0, by omega⟩ * b ⟨1, by omega⟩ = b ⟨1, by omega⟩ * b ⟨0, by omega⟩ := by
    rw [← hm₀, ← hm₁, ← zpow_add, ← zpow_add, add_comm]
  have hword := congrArg (fun g ↦ (b.repr g).toWord) hcomm
  simp only [map_mul, b.repr_apply_coe] at hword
  have hred01 : FreeGroup.IsReduced
      ([((⟨0, by omega⟩ : Fin r), true), ((⟨1, by omega⟩ : Fin r), true)]) :=
    (FreeGroup.isReduced_cons_cons_iff _ _ _).mpr ⟨by simp [FreeGroup.SignedGen.bar_mk],
      FreeGroup.IsReduced.singleton⟩
  have hred10 : FreeGroup.IsReduced
      ([((⟨1, by omega⟩ : Fin r), true), ((⟨0, by omega⟩ : Fin r), true)]) :=
    (FreeGroup.isReduced_cons_cons_iff _ _ _).mpr ⟨by simp [FreeGroup.SignedGen.bar_mk],
      FreeGroup.IsReduced.singleton⟩
  have hw01 : (FreeGroup.of (⟨0, by omega⟩ : Fin r) *
      FreeGroup.of (⟨1, by omega⟩ : Fin r)).toWord =
      [(⟨0, by omega⟩, true), (⟨1, by omega⟩, true)] := by
    rw [show FreeGroup.of (⟨0, by omega⟩ : Fin r) * FreeGroup.of (⟨1, by omega⟩ : Fin r) =
      FreeGroup.mk [(⟨0, by omega⟩, true), (⟨1, by omega⟩, true)] from rfl,
      FreeGroup.toWord_mk, hred01.reduce_eq]
  have hw10 : (FreeGroup.of (⟨1, by omega⟩ : Fin r) *
      FreeGroup.of (⟨0, by omega⟩ : Fin r)).toWord =
      [(⟨1, by omega⟩, true), (⟨0, by omega⟩, true)] := by
    rw [show FreeGroup.of (⟨1, by omega⟩ : Fin r) * FreeGroup.of (⟨0, by omega⟩ : Fin r) =
      FreeGroup.mk [(⟨1, by omega⟩, true), (⟨0, by omega⟩, true)] from rfl,
      FreeGroup.toWord_mk, hred10.reduce_eq]
  rw [hw01, hw10] at hword
  simp only [List.cons.injEq, Prod.mk.injEq, Fin.mk.injEq] at hword
  omega

end SubwordAndPrefixHelpers

/-- Let `b : FreeGroupBasis (Fin (2 * n)) G` be a free basis of even rank `2 * n` (`1 ≤ n`). Any
cyclically reduced element `a : G` containing the subword
`b.commutatorProduct * b ⟨0, _⟩` ($[b_0, b_1]\cdots [b_{2n-2}, b_{2n-1}] b_0$) is non-simple and a
test element for monomorphisms. -/
theorem isMonoTestElement_of_contains_commutatorProduct_mul_x0 {G : Type*} [Group G] {n : ℕ}
    (hn : 1 ≤ n) (b : FreeGroupBasis (Fin (2 * n)) G) {a : G}
    (ha_cyc : b.IsCyclicallyReduced a)
    (hsub : b.HasSubword (b.commutatorProduct * b ⟨0, by omega⟩) a) :
    ¬ Group.IsSimpleElement a ∧ Group.IsMonoTestElement a := by
  have hr : 2 ≤ 2 * n := by omega
  let w : G := b.commutatorProduct
  have hw_min : b.MinimizesLength w := minimizesLength_commutatorProduct b
  have hw_cyc : b.IsCyclicallyReduced w := isCyclicallyReduced_of_minimizesLength hw_min
  have hw_test : Group.IsTestElement w := isTestElement_commutatorProduct b
  have hw_head : (b.repr w).toWord.head? = some ((⟨0, by omega⟩ : Fin (2 * n)), true) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hrepr : b.repr w = FreeGroup.commutatorProduct (m + 1) := by
      simp [w, FreeGroupBasis.commutatorProduct_def]
    rw [hrepr, commutatorProduct_toWord_head? m]
    rfl
  have ha_ne : a ≠ 1 := by
    intro h1
    rw [h1] at hsub
    obtain ⟨a₁, a₂, _, hlen⟩ := b.hasSubword_iff_exists_mul.mp hsub
    rw [b.wordLength_one] at hlen
    have hw_len : b.wordLength w = 4 * n := b.wordLength_commutatorProduct
    have hle_w : b.wordLength w ≤ b.wordLength (w * b ⟨0, by omega⟩) + 1 :=
      wordLength_le_mul_basis_add_one b w ⟨0, by omega⟩
    have hzero : b.wordLength (w * b ⟨0, by omega⟩) = 0 := by
      change b.wordLength (b.commutatorProduct * b ⟨0, by omega⟩) = 0; omega
    omega
  obtain ⟨a_rot, hconj, hinter⟩ :=
    exists_conj_le_axisInterLength_of_hasSubword_mul_first (by omega) b hw_cyc ha_cyc hw_head hsub
  have ha_rot_ne : a_rot ≠ 1 := fun h1 ↦ ha_ne (by simpa [h1] using hconj)
  have ha_rot_mono : Group.IsMonoTestElement a_rot :=
    isMonoTestElement_of_le_axisInterLength hr b hw_test.isMonoTestElement hw_min ha_rot_ne hinter
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have ha_mono : Group.IsMonoTestElement a :=
    (Group.isMonoTestElement_conj_iff c a).mp (hc.symm ▸ ha_rot_mono)
  exact ⟨((turner_retract_and_freeFactor_theorem b).2 a).mp ha_mono, ha_mono⟩

/-- Let `b : FreeGroupBasis (Fin n) G` be a free basis of rank `n` (`1 ≤ n`). Any cyclically
reduced element `a : G` containing the subword `b.powerProduct 2 * b ⟨0, _⟩`
($b_0^2 b_1^2 \cdots b_{n-1}^2 b_0$) is non-simple and a test element for monomorphisms. -/
theorem isMonoTestElement_of_contains_powerProduct_two_mul_x0 {G : Type*} [Group G] {n : ℕ}
    (hn : 1 ≤ n) (b : FreeGroupBasis (Fin n) G) {a : G}
    (ha_cyc : b.IsCyclicallyReduced a)
    (hsub : b.HasSubword (b.powerProduct 2 * b ⟨0, by omega⟩) a) :
    ¬ Group.IsSimpleElement a ∧ Group.IsMonoTestElement a := by
  let w : G := b.powerProduct 2
  have ha_ne : a ≠ 1 := by
    intro h1
    rw [h1] at hsub
    obtain ⟨a₁, a₂, _, hlen⟩ := b.hasSubword_iff_exists_mul.mp hsub
    rw [b.wordLength_one] at hlen
    have hw_len : b.wordLength w = n * 2 := b.wordLength_powerProduct 2
    have hle_w : b.wordLength w ≤ b.wordLength (w * b ⟨0, by omega⟩) + 1 :=
      wordLength_le_mul_basis_add_one b w ⟨0, by omega⟩
    have hzero : b.wordLength (w * b ⟨0, by omega⟩) = 0 := by
      change b.wordLength (b.powerProduct 2 * b ⟨0, by omega⟩) = 0; omega
    omega
  by_cases hn2 : 2 ≤ n
  · have hw_min : b.MinimizesLength w := minimizesLength_powerProduct_two b
    have hw_cyc : b.IsCyclicallyReduced w := isCyclicallyReduced_of_minimizesLength hw_min
    have hw_test : Group.IsTestElement w := isTestElement_powerProduct b (by omega)
    have hw_head : (b.repr w).toWord.head? = some ((⟨0, by omega⟩ : Fin n), true) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hrepr : b.repr w = FreeGroup.powerProduct (m + 1) 2 := by
        simp [w, FreeGroupBasis.powerProduct_def]
      rw [hrepr, powerProduct_two_toWord_head? m]
      rfl
    obtain ⟨a_rot, hconj, hinter⟩ :=
      exists_conj_le_axisInterLength_of_hasSubword_mul_first (by omega) b hw_cyc ha_cyc hw_head hsub
    have ha_rot_ne : a_rot ≠ 1 := fun h1 ↦ ha_ne (by simpa [h1] using hconj)
    have ha_rot_mono : Group.IsMonoTestElement a_rot :=
      isMonoTestElement_of_le_axisInterLength hn2 b hw_test.isMonoTestElement hw_min ha_rot_ne
        hinter
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    have ha_mono : Group.IsMonoTestElement a :=
      (Group.isMonoTestElement_conj_iff c a).mp (hc.symm ▸ ha_rot_mono)
    exact ⟨((turner_retract_and_freeFactor_theorem b).2 a).mp ha_mono, ha_mono⟩
  · have hn1 : n = 1 := by omega
    subst hn1
    have ha_nsimp : ¬ Group.IsSimpleElement a := by
      intro ha_simp
      obtain ⟨H, hH_prop, haH⟩ := Group.isSimpleElement_iff.mp ha_simp
      obtain ⟨hH_ff, hH_ne⟩ := Subgroup.isProperFreeFactor_iff.mp hH_prop
      obtain ⟨ι', b', S', rfl⟩ := Subgroup.isFreeFactor_iff.mp hH_ff
      let e : Fin 1 ≃ ι' := Equiv.ofFreeGroupEquiv (b.repr.symm.trans b'.repr)
      have hsub_single : ∀ i j : ι', i = j := fun i j ↦
        e.symm.injective (Subsingleton.elim _ _)
      have hS'_empty : S' = ∅ := by
        ext i
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hi
        apply hH_ne
        have hS'_univ : S' = Set.univ := Set.eq_univ_of_forall fun j ↦ hsub_single j i ▸ hi
        rw [hS'_univ, Set.image_univ]
        exact b'.closure_range
      rw [hS'_empty, Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at haH
      exact ha_ne haH
    exact ⟨ha_nsimp, ((turner_retract_and_freeFactor_theorem b).2 a).mpr ha_nsimp⟩

/-- Any cyclically reduced element `a : G` relative to `b : FreeGroupBasis (Fin n) G` (`1 ≤ n`)
containing the Gupta–Kapovich subword $b_0^2 b_1^2 \cdots b_{n-1}^2 b_0^2$ contains
$b_0^2 b_1^2 \cdots b_{n-1}^2 b_0$ as a subword, hence is non-simple (and not primitive when
`2 ≤ n`). -/
theorem not_isSimpleElement_and_not_isPrimitive_of_contains_sq
    {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n) (b : FreeGroupBasis (Fin n) G) {a : G}
    (ha_cyc : b.IsCyclicallyReduced a)
    (hsub : b.HasSubword (b.powerProduct 2 * (b ⟨0, by omega⟩) ^ (2 : ℕ)) a) :
    ¬ Group.IsSimpleElement a ∧ (2 ≤ n → ¬ Group.IsPrimitive a) := by
  have htrue_p : ∀ p ∈ powerTwoWord n, p.2 = true := by
    intro p hp
    rw [powerTwoWord, List.mem_flatMap] at hp
    rcases hp with ⟨j, _, hj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  have hred_ext : ∀ (tl : List (Fin n × Bool)), (∀ p ∈ tl, p.2 = true) →
      FreeGroup.IsReduced (powerTwoWord n ++ tl) := by
    intro tl htl
    rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
    intro i hi _
    have hmem1 : (powerTwoWord n ++ tl)[i] ∈ powerTwoWord n ++ tl := List.getElem_mem (by omega)
    have hmem2 : (powerTwoWord n ++ tl)[i + 1] ∈ powerTwoWord n ++ tl := List.getElem_mem hi
    have h1 : (powerTwoWord n ++ tl)[i].2 = true := by
      rcases List.mem_append.mp hmem1 with h | h
      · exact htrue_p _ h
      · exact htl _ h
    have h2 : (powerTwoWord n ++ tl)[i + 1].2 = true := by
      rcases List.mem_append.mp hmem2 with h | h
      · exact htrue_p _ h
      · exact htl _ h
    exact h1.trans h2.symm
  have hw1 : (b.repr (b.powerProduct 2 * b ⟨0, by omega⟩)).toWord =
      powerTwoWord n ++ [(⟨0, by omega⟩, true)] := by
    have hred1 : FreeGroup.IsReduced (powerTwoWord n ++ [((⟨0, by omega⟩ : Fin n), true)]) :=
      hred_ext _ (by simp)
    rw [map_mul, b.repr_apply_coe, FreeGroupBasis.powerProduct_def, b.repr.apply_symm_apply,
      ← mk_powerTwoWord, show FreeGroup.of (⟨0, by omega⟩ : Fin n) =
        FreeGroup.mk [(⟨0, by omega⟩, true)] from rfl,
      FreeGroup.mul_mk, FreeGroup.toWord_mk, hred1.reduce_eq]
  have hw2 : (b.repr (b.powerProduct 2 * (b ⟨0, by omega⟩) ^ (2 : ℕ))).toWord =
      powerTwoWord n ++ [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true)] := by
    have hred2 : FreeGroup.IsReduced
        (powerTwoWord n ++ [((⟨0, by omega⟩ : Fin n), true), (⟨0, by omega⟩, true)]) :=
      hred_ext _ (by simp)
    rw [map_mul, map_pow, pow_two, b.repr_apply_coe, FreeGroupBasis.powerProduct_def,
      b.repr.apply_symm_apply, ← mk_powerTwoWord, show FreeGroup.of (⟨0, by omega⟩ : Fin n) =
        FreeGroup.mk [(⟨0, by omega⟩, true)] from rfl,
      FreeGroup.mul_mk, FreeGroup.mul_mk, List.singleton_append, FreeGroup.toWord_mk,
      hred2.reduce_eq]
  have hsub1 : b.HasSubword (b.powerProduct 2 * b ⟨0, by omega⟩) a := by
    rw [b.hasSubword_iff_toWord_infix] at hsub ⊢
    rw [hw1]
    have hinf12 : powerTwoWord n ++ [((⟨0, by omega⟩ : Fin n), true)] <:+:
        (b.repr (b.powerProduct 2 * (b ⟨0, by omega⟩) ^ (2 : ℕ))).toWord := by
      rw [hw2]
      exact ⟨[], [(⟨0, by omega⟩, true)], by simp [List.append_assoc]⟩
    exact hinf12.trans hsub
  have hnsimp := (isMonoTestElement_of_contains_powerProduct_two_mul_x0 hn b ha_cyc hsub1).1
  refine ⟨hnsimp, fun hn2 hprim ↦ ?_⟩
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact hnsimp (b.isSimpleElement_of_isPrimitive hprim)

/-- For a free basis `b : FreeGroupBasis (Fin r) G` of rank `2 ≤ r`, the element
$u_1 = b_0^2 b_1^2 \cdots b_{r-1}^2 b_0$ is a test element for monomorphisms, but is not a
Shpilrain test element. -/
theorem example_monoTestElement_not_isTestElement_power {G : Type*} [Group G] {r : ℕ}
    (hr : 2 ≤ r) (b : FreeGroupBasis (Fin r) G) :
    Group.IsMonoTestElement (b.powerProduct 2 * b ⟨0, by omega⟩) ∧
      ¬ Group.IsTestElement (b.powerProduct 2 * b ⟨0, by omega⟩) := by
  classical
  let u₁ : G := b.powerProduct 2 * b ⟨0, by omega⟩
  have hw_cyc : b.IsCyclicallyReduced (b.powerProduct 2) :=
    isCyclicallyReduced_of_minimizesLength (minimizesLength_powerProduct_two b)
  have hw_head : (b.repr (b.powerProduct 2)).toWord.head? =
      some ((⟨0, by omega⟩ : Fin r), true) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hrepr : b.repr (b.powerProduct 2) = FreeGroup.powerProduct (m + 1) 2 := by
      simp [FreeGroupBasis.powerProduct_def]
    rw [hrepr, powerProduct_two_toWord_head? m]
    rfl
  have hu₁_cyc : b.IsCyclicallyReduced u₁ :=
    isCyclicallyReduced_mul_basis_of_head?_eq b hw_cyc hw_head
  have hu₁_sub : b.HasSubword u₁ u₁ :=
    b.hasSubword_iff_toWord_infix.mpr (List.infix_refl _)
  refine ⟨(isMonoTestElement_of_contains_powerProduct_two_mul_x0 (by omega)
    b hu₁_cyc hu₁_sub).2, ?_⟩
  let f : Fin r → G := fun j ↦ if j.1 = 0 then u₁⁻¹ else if j.1 = 1 then u₁ ^ (2 : ℕ) else 1
  let φ₁ : G →* G := (FreeGroup.lift f).comp b.repr.toMonoidHom
  have hφ₁_gen : ∀ j : Fin r, φ₁ (b j) = f j := fun j ↦ by simp [φ₁]
  have hφ₁_fix : φ₁ u₁ = u₁ := by
    dsimp only [u₁]
    rw [map_mul, hφ₁_gen ⟨0, by omega⟩]
    have hprod : φ₁ (b.powerProduct 2) = u₁ ^ (2 : ℕ) := by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      have hrepr : b.powerProduct 2 =
          ((List.finRange (m + 2)).map fun j ↦ (b j) ^ (2 : ℕ)).prod := by
        rw [FreeGroupBasis.powerProduct_def, FreeGroup.powerProduct_def, map_list_prod]
        simp [List.map_map, Function.comp_def]
      rw [hrepr, map_list_prod, List.finRange_succ, List.finRange_succ]
      simp only [List.map_cons, List.prod_cons]
      have htail : (List.map (⇑φ₁) (List.map (fun j ↦ b j ^ (2 : ℕ))
          (List.map Fin.succ (List.map Fin.succ (List.finRange m))))).prod = 1 := by
        refine List.prod_eq_one ?_
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨z, hz, rfl⟩
        rw [List.mem_map] at hz
        rcases hz with ⟨j, hj, rfl⟩
        rw [List.mem_map] at hj
        rcases hj with ⟨k, hk, rfl⟩
        rw [List.mem_map] at hk
        rcases hk with ⟨t, _, rfl⟩
        rw [map_pow, hφ₁_gen]
        dsimp only [f]
        have h0 : t.succ.succ.1 ≠ 0 := by simp
        have h1 : t.succ.succ.1 ≠ 1 := by simp
        simp only [h0, h1, ↓reduceIte, one_pow]
      have h0 : φ₁ (b (0 : Fin (m + 2)) ^ (2 : ℕ)) = (u₁⁻¹) ^ (2 : ℕ) := by
        rw [map_pow, hφ₁_gen]; dsimp only [f]; simp
      have h1 : φ₁ (b (Fin.succ (0 : Fin (m + 1))) ^ (2 : ℕ)) = (u₁ ^ (2 : ℕ)) ^ (2 : ℕ) := by
        rw [map_pow, hφ₁_gen]; dsimp only [f]; simp
      rw [h0, h1, htail, mul_one]
      group
    rw [hprod]
    dsimp only [f]
    simp only [↓reduceIte]
    group
    rfl
  refine not_isTestElement_of_end_mem_zpowers hr b φ₁ hφ₁_fix fun j ↦ ?_
  rw [hφ₁_gen]
  dsimp only [f]
  split_ifs
  · exact ⟨-1, zpow_neg_one u₁⟩
  · exact ⟨2, zpow_natCast u₁ 2⟩
  · exact ⟨0, zpow_zero u₁⟩

/-- Rank-`1` boundary sharpness for $u_1$: when `r = 1`, the element $b_0^2 b_0 = b_0^3$ IS a
Shpilrain test element in `G`. -/
theorem isTestElement_powerProduct_two_mul_x0_rank_one {G : Type*} [Group G]
    (b : FreeGroupBasis (Fin 1) G) :
    Group.IsTestElement (b.powerProduct 2 * b 0) := by
  have heq : b.powerProduct 2 * b 0 = b.powerProduct 3 := by
    simp only [FreeGroupBasis.powerProduct_def, FreeGroup.powerProduct_def, List.finRange_succ,
      List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_pow, FreeGroupBasis.repr_symm_apply_of]
    group
  rw [heq]
  exact isTestElement_powerProduct b (by omega)

/-- For an even-rank free basis `b : FreeGroupBasis (Fin (2 * n)) G` (`1 ≤ n`), the element
$u_2 = [b_0, b_1][b_2, b_3]\cdots [b_{2n-2}, b_{2n-1}] b_0$ is a test element for monomorphisms,
but is not a Shpilrain test element. -/
theorem example_monoTestElement_not_isTestElement_commutator {G : Type*} [Group G] {n : ℕ}
    (hn : 1 ≤ n) (b : FreeGroupBasis (Fin (2 * n)) G) :
    Group.IsMonoTestElement (b.commutatorProduct * b ⟨0, by omega⟩) ∧
      ¬ Group.IsTestElement (b.commutatorProduct * b ⟨0, by omega⟩) := by
  classical
  let u₂ : G := b.commutatorProduct * b ⟨0, by omega⟩
  have hw_cyc : b.IsCyclicallyReduced b.commutatorProduct :=
    isCyclicallyReduced_of_minimizesLength (minimizesLength_commutatorProduct b)
  have hw_head : (b.repr b.commutatorProduct).toWord.head? =
      some ((⟨0, by omega⟩ : Fin (2 * n)), true) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hrepr : b.repr b.commutatorProduct = FreeGroup.commutatorProduct (m + 1) := by
      simp [FreeGroupBasis.commutatorProduct_def]
    rw [hrepr, commutatorProduct_toWord_head? m]
    rfl
  have hu₂_cyc : b.IsCyclicallyReduced u₂ :=
    isCyclicallyReduced_mul_basis_of_head?_eq b hw_cyc hw_head
  have hu₂_sub : b.HasSubword u₂ u₂ :=
    b.hasSubword_iff_toWord_infix.mpr (List.infix_refl _)
  refine ⟨(isMonoTestElement_of_contains_commutatorProduct_mul_x0 hn b hu₂_cyc hu₂_sub).2, ?_⟩
  let φ₂ : G →* G := (FreeGroup.lift fun _ : Fin (2 * n) ↦ u₂).comp b.repr.toMonoidHom
  have hφ₂_gen : ∀ j : Fin (2 * n), φ₂ (b j) = u₂ := fun j ↦ by simp [φ₂]
  have hφ₂_fix : φ₂ u₂ = u₂ := by
    dsimp only [u₂]
    rw [map_mul, hφ₂_gen ⟨0, by omega⟩]
    have hcomm_prod : φ₂ b.commutatorProduct = 1 := by
      have hrepr : b.commutatorProduct =
          ((List.finRange n).map fun j ↦
            ⁅b (⟨2 * j.1, by omega⟩ : Fin (2 * n)),
              b (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n))⁆).prod := by
        rw [FreeGroupBasis.commutatorProduct_def, FreeGroup.commutatorProduct_def, map_list_prod]
        simp [List.map_map, Function.comp_def, commutatorElement_def]
      rw [hrepr, map_list_prod, List.map_map]
      refine List.prod_eq_one ?_
      intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨j, _, rfl⟩
      simp only [Function.comp_apply, commutatorElement_def, map_mul, map_inv, hφ₂_gen]
      group
    rw [hcomm_prod, one_mul]
  exact not_isTestElement_of_end_mem_zpowers (by omega) b φ₂ hφ₂_fix fun j ↦
    ⟨1, by dsimp only; rw [zpow_one]; exact (hφ₂_gen j).symm⟩

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity witness on `FreeGroup (Fin 2)` with cyclically reduced `a`:
for the standard basis `b`, $w = [x_0, x_1]$ and $a = [x_0, x_1] x_0$ jointly satisfy all
hypotheses of `not_isSimpleElement_of_le_axisInterLength` and
`isMonoTestElement_of_le_axisInterLength`, yielding that $a$ is non-simple and a test element for
monomorphisms (while not a Shpilrain test element). -/
theorem intended_domain_witness_fin_two :
    let b := FreeGroupBasis.ofFreeGroup (Fin 2)
    let w : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
    let a : FreeGroup (Fin 2) := w * FreeGroup.of (0 : Fin 2)
    ¬ Group.IsSimpleElement w ∧
      Group.IsMonoTestElement w ∧
      b.MinimizesLength w ∧
      a ≠ 1 ∧
      ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w ∧
      ¬ Group.IsSimpleElement a ∧
      Group.IsMonoTestElement a ∧
      ¬ Group.IsTestElement a := by
  intro b w a
  let b₁ : FreeGroupBasis (Fin (2 * 1)) (FreeGroup (Fin 2)) := b
  have hw_eq : w = b₁.commutatorProduct := by
    simp [w, b₁, b, FreeGroupBasis.commutatorProduct_def, FreeGroup.commutatorProduct_def,
      List.finRange_succ]
  have hw_test : Group.IsTestElement w := hw_eq ▸ isTestElement_commutatorProduct (n := 1) b₁
  have hw_mono : Group.IsMonoTestElement w := hw_test.isMonoTestElement
  have hw_nsimp : ¬ Group.IsSimpleElement w :=
    ((turner_retract_and_freeFactor_theorem b).2 w).mp hw_mono
  have hw_min : b.MinimizesLength w := hw_eq ▸ minimizesLength_commutatorProduct (n := 1) b₁
  have hw_cyc : b.IsCyclicallyReduced w := isCyclicallyReduced_of_minimizesLength hw_min
  have hw_head : (b.repr w).toWord.head? = some ((0 : Fin 2), true) := by
    have hrepr : b.repr w = FreeGroup.commutatorProduct 1 := by
      simp [hw_eq, b₁, FreeGroupBasis.commutatorProduct_def]
    rw [hrepr]
    exact commutatorProduct_toWord_head? 0
  have ha_cyc : b.IsCyclicallyReduced a :=
    isCyclicallyReduced_mul_basis_of_head?_eq b hw_cyc hw_head
  have ha_ne : a ≠ 1 := by
    intro ha1
    have hlen_w : b.wordLength w = 4 := by
      simpa [hw_eq] using b₁.wordLength_commutatorProduct
    have hle := wordLength_le_mul_basis_add_one b w (0 : Fin 2)
    have ha_eq : w * b 0 = 1 := ha1
    rw [ha_eq, b.wordLength_one] at hle
    omega
  have hinter : ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w := by
    refine le_axisInterLength_of_mul_first_prefix b (rest := 1) hw_cyc hw_head (by simp [a, b])
      ?_ ha_cyc
    rw [b.wordLength_one, add_zero]
    exact wordLength_mul_basis_eq_of_head?_eq b hw_cyc hw_head
  have hex38 := example_monoTestElement_not_isTestElement_commutator (n := 1) (by omega) b₁
  have ha_eq_u₂ : a = b₁.commutatorProduct * b₁ ⟨0, by omega⟩ := by
    simp [a, hw_eq, b₁, b]
  exact ⟨hw_nsimp, hw_mono, hw_min, ha_ne, hinter,
    not_isSimpleElement_of_le_axisInterLength (by omega) b hw_nsimp hw_min ha_ne hinter,
    isMonoTestElement_of_le_axisInterLength (by omega) b hw_mono hw_min ha_ne hinter,
    ha_eq_u₂ ▸ hex38.2⟩

/-- Joint intended-domain non-vacuity witness on `FreeGroup (Fin 2)` with a **non-cyclically
reduced** element `a`: for $w = [x_0, x_1]$ and $a = w (x_0 x_1 x_0) w^{-1}$, `a` is NOT cyclically
reduced with respect to the standard basis `b`, yet $|X_a \cap X_w| \ge |w|_b + 1$, so
`isMonoTestElement_of_le_axisInterLength` certifies that `a` is a test element for monomorphisms. -/
theorem intended_domain_witness_non_cyclicallyReduced_fin_two :
    let b := FreeGroupBasis.ofFreeGroup (Fin 2)
    let w : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆
    let u : FreeGroup (Fin 2) := w * FreeGroup.of (0 : Fin 2)
    let a : FreeGroup (Fin 2) := w * u * w⁻¹
    ¬ b.IsCyclicallyReduced a ∧
      a ≠ 1 ∧
      ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w ∧
      Group.IsMonoTestElement a := by
  intro b w u a
  obtain ⟨hw_nsimp, hw_mono, hw_min, hu_ne, hinter_u, _, _, _⟩ := intended_domain_witness_fin_two
  have ha_ne : a ≠ 1 := by
    intro ha1
    apply hu_ne
    have h := congrArg (fun z ↦ w⁻¹ * z * w) ha1
    simpa [a, mul_assoc] using h
  have haxis_a : b.axisEdges a = (Prod.map (b.repr w * ·) id) '' b.axisEdges u :=
    b.axisEdges_conj w u
  have haxis_w : b.axisEdges w = (Prod.map (b.repr w * ·) id) '' b.axisEdges w := by
    have hc := b.axisEdges_conj w w
    simpa [mul_inv_cancel_right] using hc
  have hinter_a : ((b.wordLength w + 1 : ℕ) : ℕ∞) ≤ b.axisInterLength a w := by
    have heq : b.axisInterLength a w = b.axisInterLength u w := by
      conv_lhs => rw [b.axisInterLength_def, haxis_a, haxis_w]
      rw [b.axisInterLength_def,
        ← Set.image_inter (FreeGroup.leftMul_prodMap_injective (b.repr w)),
        (FreeGroup.leftMul_prodMap_injective (b.repr w)).encard_image]
    rwa [heq]
  have ha_not_cyc : ¬ b.IsCyclicallyReduced a := by
    rw [b.isCyclicallyReduced_iff_wordLength_eq_cyclicLength]
    have hcyc_eq : b.cyclicLength a = b.cyclicLength u := b.cyclicLength_conj w u
    have hw_cyc : b.IsCyclicallyReduced w := isCyclicallyReduced_of_minimizesLength hw_min
    let b₁ : FreeGroupBasis (Fin (2 * 1)) (FreeGroup (Fin 2)) := b
    have hw_eq : w = b₁.commutatorProduct := by
      simp [w, b₁, b, FreeGroupBasis.commutatorProduct_def, FreeGroup.commutatorProduct_def,
        List.finRange_succ]
    have hw_head : (b.repr w).toWord.head? = some ((0 : Fin 2), true) := by
      have hrepr : b.repr w = FreeGroup.commutatorProduct 1 := by
        simp [hw_eq, b₁, FreeGroupBasis.commutatorProduct_def]
      rw [hrepr]; exact commutatorProduct_toWord_head? 0
    have hu_cyc : b.IsCyclicallyReduced u :=
      isCyclicallyReduced_mul_basis_of_head?_eq b hw_cyc hw_head
    have hu_len : b.wordLength u = 5 := by
      have hw_len : b.wordLength w = 4 := by
        simpa [hw_eq] using b₁.wordLength_commutatorProduct
      have hmul : b.wordLength u = b.wordLength w + 1 :=
        wordLength_mul_basis_eq_of_head?_eq b hw_cyc hw_head
      omega
    have hcu_len : b.cyclicLength a = 5 := by
      rw [hcyc_eq, ← b.isCyclicallyReduced_iff_wordLength_eq_cyclicLength.mp hu_cyc, hu_len]
    have ha_word : a = w * w * FreeGroup.of (0 : Fin 2) * w⁻¹ := by
      dsimp only [a, u]; group
    have ha_len : b.wordLength a = 13 := by
      rw [b.wordLength_eq_norm, FreeGroup.norm]
      change a.toWord.length = 13
      decide
    omega
  exact ⟨ha_not_cyc, ha_ne, hinter_a,
    isMonoTestElement_of_le_axisInterLength (by omega) b hw_mono hw_min ha_ne hinter_a⟩

end Papers.arxiv_2408_13449
