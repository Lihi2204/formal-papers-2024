module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.MarkedGroup.Word
public import Papers.arxiv_2402_08501.VerbalPower

import Mathlib.GroupTheory.Perm.Fin

/-!
# Classification and Verbality of Fully Invariant Subgroups of `TreeAut (Fin d)`

This module completes the formalization of Section 4 (lines 672–725) of Delizia, Garciarena, and
Noce (*On verbal subgroups of the group of automorphisms of regular rooted trees*,
`arXiv:2402.08501`):

1. **Lemmas 18–19 (`M3=M22`, `M=M`)**:
   $M_3 = M_2^2$ for $3 \le d$ (`verbalSeries_three_eq_powerSubgroup_two`), and for odd $d \ge 3$
   and all $k \ge 0$:
   $M_{2k+1} = M_{2k}^2$ (`verbalSeries_two_mul_add_one_eq_powerSubgroup`) and
   $M_{2k+2} = M_{2k+1}^{e_d}$ (`verbalSeries_two_mul_add_two_eq_powerSubgroup`).
2. **Full invariance and verbality of `M_k`**:
   each `verbalSeries d k` is fully invariant (`isFullyInvariant_verbalSeries`), power subgroups
   of verbal subgroups are verbal (`powerSubgroup_verbalSubgroup`), and each `verbalSeries d k` is
   defined by a single finite-variable word (`exists_singleWord_verbalSeries`).
3. **Theorem 20 (repaired for nontrivial subgroups) and formalization-note counterexamples**:
   every nontrivial fully invariant subgroup of `TreeAut (Fin d)` ($d \ge 3$ odd) equals
   `verbalSeries d k` for a unique `k` (`exists_unique_verbalSeries_eq_of_isFullyInvariant`), and
   every fully invariant subgroup (including `⊥`) is single-word verbal
   (`exists_singleWord_of_isFullyInvariant`). Includes explicit counterexamples for the omitted
   nontriviality hypothesis in Theorem 20 and the proof steps in Lemmas 9 and 14.

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08501.verbalSeries_three_eq_powerSubgroup_two`
- `Papers.arxiv_2402_08501.verbalSeries_two_mul_add_one_eq_powerSubgroup`
- `Papers.arxiv_2402_08501.verbalSeries_two_mul_add_two_eq_powerSubgroup`
- `Papers.arxiv_2402_08501.isFullyInvariant_verbalSeries`
- `Papers.arxiv_2402_08501.powerSubgroup_verbalSubgroup`
- `Papers.arxiv_2402_08501.exists_verbalSubgroup_verbalSeries`
- `Papers.arxiv_2402_08501.exists_singleWord_verbalSeries`
- `Papers.arxiv_2402_08501.exists_unique_verbalSeries_eq_of_isFullyInvariant`
- `Papers.arxiv_2402_08501.isFullyInvariant_eq_bot_or_exists_unique_verbalSeries`
- `Papers.arxiv_2402_08501.exists_singleWord_of_isFullyInvariant`
- `Papers.arxiv_2402_08501.fullyInvariant_classification_theorem`
- `Papers.arxiv_2402_08501.counterexample_theorem20_bot`
- `Papers.arxiv_2402_08501.counterexample_lemma9_theta_not_mulHom`
- `Papers.arxiv_2402_08501.counterexample_lemma14_conj_ne`

## Source correspondence

- `survey.tex`, Section 4 (Verbal subgroups, lines 672–725):
  Lemma 18, Lemma 19, and Theorem 20.
- `survey.tex`, Section 3 (Lemma 9, line 450; Lemma 14, lines 576–577).

## Formalization notes

- Theorem 20 (`survey.tex` line 713) omits nontriviality $G \ne \{1\}$ (`⊥` is fully invariant and
  verbal yet outside `{M_k}`; `counterexample_theorem20_bot`).
- Full invariance of $M_k$ (`survey.tex` line 601): states that full invariance of $M_k$ ($k \ge 0$)
  follows immediately from Lemmas 12 and 14 (which only cover $M_0 \setminus M_1$ and
  $M_1 \setminus M_2$ and exclude $d = 2, 4$); `isFullyInvariant_verbalSeries` proves full
  invariance for odd $d \ge 3$ inductively via Lemma 19 and `isFullyInvariant_powerSubgroup`.
- Lemma 9 proof (`survey.tex` line 450): coordinate shift $\theta$ fails multiplicativity for
  $d \ge 3$ (`counterexample_lemma9_theta_not_mulHom`).
- Lemma 14 proof (`survey.tex` lines 576–577): $x = (a^{-1}, a, 1, \dots, 1)$ gives
  $h^x h^{-1} \ne (a, a^{-1}, 1, \dots, 1)$ (`counterexample_lemma14_conj_ne`).
- Lemma 19 proof (`survey.tex` line 695): inner blocks write $d^k$ instead of $d$
  ($d^{k-1}$ blocks of size $d$).
- See also `counterexample_leftToRight_ne_f1` (`WreathCalculus.lean`) and
  `counterexample_theorem5_proof` (`DerivedSubgroup.lean`).
-/

public section

namespace Papers.arxiv_2402_08501

/-! ### 1. Lemmas 18 and 19 (`M₃ = M₂²` and `M_k` Power Recurrences) -/

section Lemmas18And19

private lemma single_coord_prod_wreathPair {d : ℕ} (f : Fin d → TreeAut (Fin d)) :
    ((List.finRange d).map
        (fun k : Fin d ↦ wreathPair (fun j : Fin d ↦ if j = k then f k else 1) 1)).prod =
      wreathPair f 1 := by
  have hmap :
      (List.finRange d).map
          (fun k : Fin d ↦ wreathPair (fun j : Fin d ↦ if j = k then f k else 1) 1) =
        ((List.finRange d).map (fun k j : Fin d ↦ if j = k then f k else 1)).map
          (fun g ↦ wreathPair g 1) := by
    rw [List.map_map]; rfl
  rw [hmap, wreathPair_listProd, wreathPair_eq_iff]
  refine ⟨funext fun j ↦ ?_, rfl⟩
  have haux : ∀ L : List (Fin d), L.Nodup →
      (L.map (fun k ↦ if j = k then f k else 1)).prod = if j ∈ L then f j else 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.prod_cons, ih hL.2]
      by_cases hjx : j = x
      · subst hjx; simp [hL.1]
      · simp [hjx]
  have hmem := haux (List.finRange d) (List.nodup_finRange d)
  simp only [List.mem_finRange, ite_true] at hmem
  simpa [List.map_map, Function.comp_def] using hmem

private lemma prod_ofFn_two_coords {d : ℕ} (hd : 2 ≤ d) (a b : TreeAut (Fin d)) :
    (List.ofFn (fun j : Fin d ↦ if j.1 = 0 then a else if j.1 = 1 then b else 1)).prod =
      a * b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let f : Fin (m + 2) → TreeAut (Fin (m + 2)) :=
    fun j ↦ if j.1 = 0 then a else if j.1 = 1 then b else 1
  have htail : (List.ofFn (fun j : Fin m ↦ f j.succ.succ)).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      dsimp [f]
  change (List.ofFn f).prod = a * b
  rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, htail, mul_one]
  have hf0 : f 0 = a := by dsimp [f]
  have hf1 : f (0 : Fin (m + 1)).succ = b := by dsimp [f]
  rw [hf0, hf1]

/-- **Lemma 18** (`M3=M22`): for $3 \le d$, $M_3 = M_2^2$. -/
theorem verbalSeries_three_eq_powerSubgroup_two {d : ℕ} (hd : 3 ≤ d) :
    powerSubgroup (verbalSeries d 2) 2 = verbalSeries d 3 := by
  refine le_antisymm ?_ ?_
  · rw [powerSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [verbalSeries_two, Subgroup.mem_inf] at hg
    obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = g := ⟨_, _, wreathPair_firstLevelPerm_inv g⟩
    have hσ : σ = 1 := by
      simpa using (TreeAut.mem_levelStabilizer_one_iff.mp hg.2).2
    subst hσ
    have hsq : wreathPair f 1 ^ 2 = wreathPair (fun i ↦ f i ^ 2) 1 := by
      rw [pow_two, wreathPair_mul, inv_one, one_mul]
      refine congrArg (wreathPair · 1) (funext fun i ↦ ?_)
      simp [pow_two]
    rw [hsq, SetLike.mem_coe, verbalSeries_add_two d (by decide : 1 ≤ 1),
      mem_branchingProduct_iff_wreathPair]
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [← verbalSeries_one_eq_powerSubgroup_zero d, verbalSeries_zero]
    exact pow_mem_powerSubgroup (H := (⊤ : Subgroup (TreeAut (Fin d)))) (Subgroup.mem_top (f i)) 2
  · rw [verbalSeries_add_two d (by decide : 1 ≤ 1)]
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    let ι : Fin d → (TreeAut (Fin d) →* TreeAut (Fin d)) := fun k ↦
      { toFun := fun z ↦ wreathPair (fun j : Fin d ↦ if j = k then z else 1) 1
        map_one' :=
          (wreathPair_eq_iff.mpr ⟨funext fun j ↦ by split_ifs <;> rfl, rfl⟩).trans wreathPair_one
        map_mul' := fun z₁ z₂ ↦ by
          simp only [wreathPair_mul, inv_one, Equiv.Perm.coe_one, id_eq, one_mul]
          refine congrArg (wreathPair · 1) (funext fun j ↦ ?_)
          split_ifs <;> simp }
    have hι₀_sq : ∀ x : TreeAut (Fin d), ι i₀ (x ^ 2) ∈ powerSubgroup (verbalSeries d 2) 2 := by
      intro x
      obtain ⟨a, ha_sq, _, hx_comm⟩ := exists_sq_eq_one_ne_one_in_coset_commutator hd x
      have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rwa [← pow_two])
      let u := wreathPair (fun j : Fin d ↦ if j.1 = 0 then x else if j.1 = 1 then a else 1) 1
      have hu_prod :
          (List.ofFn (fun j : Fin d ↦
            if j.1 = 0 then x else if j.1 = 1 then a else 1)).prod ∈
              commutator (TreeAut (Fin d)) := by
        rw [prod_ofFn_two_coords (by omega : 2 ≤ d) x a, ← ha_inv]
        exact hx_comm
      have hu_mem : u ∈ verbalSeries d 2 := by
        rw [verbalSeries_two, Subgroup.mem_inf]
        refine ⟨mem_commutator_wreathPair_iff.mpr ⟨hu_prod, Subgroup.one_mem _⟩,
          (TreeAut.mem_levelStabilizer_one_iff).mpr
            ⟨Subgroup.mem_top _, firstLevelPerm_wreathPair _ 1⟩⟩
      have hu_sq : u ^ 2 = ι i₀ (x ^ 2) := by
        dsimp [u, ι]
        rw [pow_two, wreathPair_mul, inv_one, one_mul, wreathPair_eq_iff]
        refine ⟨funext fun j ↦ ?_, rfl⟩
        simp only [Equiv.Perm.coe_one, id_eq]
        by_cases hj0 : j.1 = 0
        · have hj : j = i₀ := Fin.ext hj0
          have hi0 : i₀.1 = 0 := rfl
          simp [hj, hi0, pow_two]
        · by_cases hj1 : j.1 = 1
          · have hj : j ≠ i₀ := fun e ↦ hj0 (by rw [e])
            simp [hj, hj1, ← pow_two, ha_sq]
          · have hj : j ≠ i₀ := fun e ↦ hj0 (by rw [e])
            simp [hj, hj0, hj1]
      rw [← hu_sq]
      exact pow_mem_powerSubgroup hu_mem 2
    have hι₀_mem : ∀ {y : TreeAut (Fin d)}, y ∈ verbalSeries d 1 →
        ι i₀ y ∈ powerSubgroup (verbalSeries d 2) 2 := by
      have hle : (powerSubgroup (verbalSeries d 0) 2).map (ι i₀) ≤
          powerSubgroup (verbalSeries d 2) 2 := by
        rw [Subgroup.map_le_iff_le_comap, powerSubgroup_def, Subgroup.closure_le]
        rintro _ ⟨x, _, rfl⟩
        exact hι₀_sq x
      intro y hy
      rw [← verbalSeries_one_eq_powerSubgroup_zero d] at hy
      exact hle ⟨y, hy, rfl⟩
    have hι_mem : ∀ (k : Fin d) {y : TreeAut (Fin d)}, y ∈ verbalSeries d 1 →
        ι k y ∈ powerSubgroup (verbalSeries d 2) 2 := by
      intro k y hy
      have hconj : paperConj (ι i₀ y) (rootedPermHom (Equiv.swap i₀ k)) = ι k y := by
        dsimp [ι]
        rw [wreathPair_conj_rootedPermHom, mul_one, inv_mul_cancel, wreathPair_eq_iff]
        refine ⟨funext fun j ↦ ?_, rfl⟩
        simp [Equiv.swap_apply_eq_iff]
      rw [← hconj, paperConj_def]
      exact (instNormalPowerSubgroup (verbalSeries d 2) 2).conj_mem _ (hι₀_mem hy)
        (rootedPermHom (Equiv.swap i₀ k))⁻¹
    intro z hz
    obtain ⟨f, σ, rfl⟩ : ∃ f σ, wreathPair f σ = z := ⟨_, _, wreathPair_firstLevelPerm_inv z⟩
    rw [mem_branchingProduct_iff_wreathPair] at hz
    obtain ⟨rfl, hf⟩ := hz
    rw [← single_coord_prod_wreathPair f]
    exact Subgroup.list_prod_mem _ fun w hw ↦ by
      rw [List.mem_map] at hw
      obtain ⟨k, _, rfl⟩ := hw
      exact hι_mem k (hf k)

private lemma verbalSeries_two_mul_add_three_eq_iter (d k : ℕ) :
    verbalSeries d (2 * k + 3) = Nat.iterate TreeAut.branchingProduct k (verbalSeries d 3) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega,
      verbalSeries_add_two d (by omega : 1 ≤ 2 * k + 3), ih, Function.iterate_succ_apply']

/-- **Lemma 19** (`M=M`, odd-index step): for $3 \le d$ and all $k \ge 0$,
$M_{2k+1} = M_{2k}^2$. -/
theorem verbalSeries_two_mul_add_one_eq_powerSubgroup {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    verbalSeries d (2 * k + 1) = powerSubgroup (verbalSeries d (2 * k)) 2 := by
  cases k with
  | zero =>
    simpa using (verbalSeries_one_eq_powerSubgroup_zero d).symm
  | succ m =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, verbalSeries_two_mul_add_three_eq_iter d m,
      ← verbalSeries_three_eq_powerSubgroup_two hd, ← powerSubgroup_iterate_branchingProduct,
      ← verbalSeries_two_mul_add_two_eq_iter d m]
    rfl

/-- **Lemma 19** (`M=M`, even-index step): for odd $d \ge 3$ and all $k \ge 0$,
$M_{2k+2} = M_{2k+1}^{e_d}$. -/
theorem verbalSeries_two_mul_add_two_eq_powerSubgroup {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (k : ℕ) :
    verbalSeries d (2 * k + 2) =
      powerSubgroup (verbalSeries d (2 * k + 1)) (Monoid.exponent (alternatingGroup (Fin d))) := by
  rw [verbalSeries_two_mul_add_two_eq_iter d k, ← verbalSeries_two_eq_powerSubgroup_one hd hodd,
    ← powerSubgroup_iterate_branchingProduct, ← verbalSeries_two_mul_add_one_eq_iter d k]

/-- Every subgroup `verbalSeries d k` is fully invariant for odd $d \ge 3$. -/
theorem isFullyInvariant_verbalSeries {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (k : ℕ) :
    IsFullyInvariant (verbalSeries d k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [verbalSeries_zero]
      exact isFullyInvariant_top _
    | k + 1 =>
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m + 1 = 2 * m + 1 by omega,
          verbalSeries_two_mul_add_one_eq_powerSubgroup hd m]
        exact isFullyInvariant_powerSubgroup (ih (2 * m) (by omega)) 2
      · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
          verbalSeries_two_mul_add_two_eq_powerSubgroup hd hodd m]
        exact isFullyInvariant_powerSubgroup (ih (2 * m + 1) (by omega)) _

end Lemmas18And19

/-! ### 2. Verbality of Power Subgroups and of `M_k` -/

section Verbality

private def indexedWord : ℕ → List (FreeGroup ℕ × Bool) → FreeGroup ℕ
  | _, [] => 1
  | i, (w, b) :: rest =>
    let u := FreeGroup.lift (FreeGroup.of ∘ Nat.pair i) w
    (if b then u⁻¹ else u) * indexedWord (i + 1) rest

private def evalTermList {G : Type*} [Group G] : List (FreeGroup ℕ × Bool × (ℕ → G)) → G
  | [] => 1
  | (w, b, ψ) :: ts =>
    (if b then (FreeGroup.evalWord w ψ)⁻¹ else FreeGroup.evalWord w ψ) * evalTermList ts

private lemma evalTermList_append {G : Type*} [Group G]
    (ts₁ ts₂ : List (FreeGroup ℕ × Bool × (ℕ → G))) :
    evalTermList (ts₁ ++ ts₂) = evalTermList ts₁ * evalTermList ts₂ := by
  induction ts₁ with
  | nil => simp [evalTermList]
  | cons t ts₁ ih =>
    rcases t with ⟨w, b, ψ⟩
    simp only [List.cons_append, evalTermList, ih, mul_assoc]

private lemma evalTermList_inv {G : Type*} [Group G]
    (ts : List (FreeGroup ℕ × Bool × (ℕ → G))) :
    (evalTermList ts)⁻¹ =
      evalTermList (ts.reverse.map (fun t ↦ (t.1, !t.2.1, t.2.2))) := by
  induction ts with
  | nil => simp [evalTermList]
  | cons t ts ih =>
    rcases t with ⟨w, b, ψ⟩
    rw [evalTermList, mul_inv_rev, ih, List.reverse_cons, List.map_append,
      List.map_singleton, evalTermList_append]
    congr 1
    cases b <;> simp [evalTermList]

private lemma exists_termList_of_mem_verbalSubgroup {G : Type*} [Group G]
    {W : Set (FreeGroup ℕ)} {h : G} (hh : h ∈ Group.verbalSubgroup G W) :
    ∃ ts : List (FreeGroup ℕ × Bool × (ℕ → G)),
      (∀ t ∈ ts, t.1 ∈ W) ∧ evalTermList ts = h := by
  rw [Group.verbalSubgroup_eq_closure] at hh
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨w, hw, ψ, rfl⟩ := hx
    refine ⟨[(w, false, ψ)], fun t ht ↦ ?_, by simp [evalTermList]⟩
    rw [List.mem_singleton] at ht
    rwa [ht]
  | one => exact ⟨[], fun _ hmem ↦ False.elim (List.not_mem_nil hmem), rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ts₁, hts₁, rfl⟩ := ihx
    obtain ⟨ts₂, hts₂, rfl⟩ := ihy
    refine ⟨ts₁ ++ ts₂, fun t ht ↦ ?_, evalTermList_append ts₁ ts₂⟩
    rcases List.mem_append.mp ht with ht1 | ht2
    · exact hts₁ t ht1
    · exact hts₂ t ht2
  | inv x _ ihx =>
    obtain ⟨ts, hts, rfl⟩ := ihx
    refine ⟨ts.reverse.map (fun t ↦ (t.1, !t.2.1, t.2.2)), fun t ht ↦ ?_,
      (evalTermList_inv ts).symm⟩
    rw [List.mem_map] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    exact hts t₀ (List.mem_reverse.mp ht₀)

private lemma evalWord_indexedWord_mem_verbalSubgroup {G : Type*} [Group G]
    (W : Set (FreeGroup ℕ)) :
    ∀ (L : List (FreeGroup ℕ × Bool)) (k : ℕ) (g : ℕ → G),
      (∀ p ∈ L, p.1 ∈ W) →
        FreeGroup.evalWord (indexedWord k L) g ∈ Group.verbalSubgroup G W := by
  intro L
  induction L with
  | nil =>
    intro k g _
    simp [indexedWord, FreeGroup.evalWord_one]
  | cons p L ih =>
    intro k g hL
    rcases p with ⟨w, b⟩
    have hw : w ∈ W := hL (w, b) List.mem_cons_self
    have hrest := ih (k + 1) g (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
    rw [indexedWord, FreeGroup.evalWord_mul]
    refine Subgroup.mul_mem _ ?_ hrest
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, FreeGroup.evalWord_lift_of_comp]
      exact Group.evalWord_mem_verbalSubgroup hw _
    · simp only [↓reduceIte, FreeGroup.evalWord_inv, FreeGroup.evalWord_lift_of_comp]
      exact Subgroup.inv_mem _ (Group.evalWord_mem_verbalSubgroup hw _)

private lemma evalWord_indexedWord_eq_evalTermList {G : Type*} [Group G] :
    ∀ (ts : List (FreeGroup ℕ × Bool × (ℕ → G))) (k : ℕ) (g : ℕ → G),
      (∀ (j : ℕ) (hj : j < ts.length) (x : ℕ), g (Nat.pair (k + j) x) = ts[j].2.2 x) →
        FreeGroup.evalWord (indexedWord k (ts.map (fun t ↦ (t.1, t.2.1)))) g = evalTermList ts := by
  intro ts
  induction ts with
  | nil =>
    intro k g _
    simp [indexedWord, evalTermList, FreeGroup.evalWord_one]
  | cons t ts ih =>
    intro k g hg
    rcases t with ⟨w, b, ψ⟩
    rw [List.map_cons, indexedWord, FreeGroup.evalWord_mul, evalTermList]
    have hhead : g ∘ Nat.pair k = ψ := by
      ext x
      have h0 := hg 0 (by simp) x
      simpa using h0
    have htail :
        FreeGroup.evalWord (indexedWord (k + 1) (ts.map (fun t ↦ (t.1, t.2.1)))) g =
          evalTermList ts := by
      refine ih (k + 1) g fun j hj x ↦ ?_
      have hj' := hg (j + 1) (by simp; omega) x
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj'
    rw [htail]
    congr 1
    cases b
    · simp [FreeGroup.evalWord_lift_of_comp, hhead]
    · simp [FreeGroup.evalWord_inv, FreeGroup.evalWord_lift_of_comp, hhead]

/-- Every power subgroup of a verbal subgroup is again a verbal subgroup. -/
theorem powerSubgroup_verbalSubgroup (G : Type*) [Group G] (W : Set (FreeGroup ℕ)) (n : ℕ) :
    ∃ W' : Set (FreeGroup ℕ),
      powerSubgroup (Group.verbalSubgroup G W) n = Group.verbalSubgroup G W' := by
  let W' : Set (FreeGroup ℕ) :=
    {u : FreeGroup ℕ |
      ∃ L : List (FreeGroup ℕ × Bool), (∀ p ∈ L, p.1 ∈ W) ∧ u = indexedWord 0 L ^ n}
  refine ⟨W', le_antisymm ?_ ?_⟩
  · rw [powerSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨ts, hts, rfl⟩ := exists_termList_of_mem_verbalSubgroup hh
    let L := ts.map (fun t ↦ (t.1, t.2.1))
    have hL : ∀ p ∈ L, p.1 ∈ W := fun p hp ↦ by
      rw [List.mem_map] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      exact hts t ht
    let g : ℕ → G := fun m ↦
      match ts[(Nat.unpair m).1]? with
      | some t => t.2.2 (Nat.unpair m).2
      | none => 1
    have hg : FreeGroup.evalWord (indexedWord 0 L ^ n) g = evalTermList ts ^ n := by
      rw [FreeGroup.evalWord_pow]
      congr 1
      refine evalWord_indexedWord_eq_evalTermList ts 0 g fun j hj x ↦ ?_
      simp only [g, Nat.zero_add, Nat.unpair_pair, List.getElem?_eq_getElem hj]
    rw [← hg, SetLike.mem_coe]
    exact Group.evalWord_mem_verbalSubgroup (W := W') ⟨L, hL, rfl⟩ g
  · rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
    rintro x hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨u, ⟨L, hL, rfl⟩, g, rfl⟩ := hx
    rw [FreeGroup.evalWord_pow, SetLike.mem_coe]
    exact pow_mem_powerSubgroup (evalWord_indexedWord_mem_verbalSubgroup W L 0 g hL) n

/-- Every `verbalSeries d k` is a verbal subgroup for odd $d \ge 3$. -/
theorem exists_verbalSubgroup_verbalSeries {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (k : ℕ) :
    ∃ W : Set (FreeGroup ℕ), verbalSeries d k = Group.verbalSubgroup (TreeAut (Fin d)) W := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨{FreeGroup.of 0}, ?_⟩
      rw [verbalSeries_zero, eq_comm, eq_top_iff]
      intro g _
      simpa [FreeGroup.evalWord_of] using
        Group.evalWord_mem_verbalSubgroup (G := TreeAut (Fin d))
          (Set.mem_singleton (FreeGroup.of 0)) (fun _ ↦ g)
    | k + 1 =>
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · obtain ⟨W, hW⟩ := ih (2 * m) (by omega)
        obtain ⟨W', hW'⟩ := powerSubgroup_verbalSubgroup (TreeAut (Fin d)) W 2
        refine ⟨W', ?_⟩
        rw [show m + m + 1 = 2 * m + 1 by omega,
          verbalSeries_two_mul_add_one_eq_powerSubgroup hd m, hW, hW']
      · obtain ⟨W, hW⟩ := ih (2 * m + 1) (by omega)
        obtain ⟨W', hW'⟩ := powerSubgroup_verbalSubgroup (TreeAut (Fin d)) W
          (Monoid.exponent (alternatingGroup (Fin d)))
        refine ⟨W', ?_⟩
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
          verbalSeries_two_mul_add_two_eq_powerSubgroup hd hodd m, hW, hW']

private lemma evalWord_one_fun {α G : Type*} [Group G] (w : FreeGroup α) :
    FreeGroup.evalWord w (fun _ : α ↦ (1 : G)) = 1 := by
  induction w using FreeGroup.induction_on with
  | one => exact FreeGroup.evalWord_one _
  | of _ => simp [FreeGroup.evalWord_of]
  | inv_of _ _ => simp [FreeGroup.evalWord_inv, FreeGroup.evalWord_of]
  | mul u v ihu ihv => rw [FreeGroup.evalWord_mul, ihu, ihv, mul_one]

private def disjointProdWord : ℕ → List (FreeGroup ℕ) → FreeGroup ℕ
  | _, [] => 1
  | i, w :: ws => FreeGroup.lift (FreeGroup.of ∘ Nat.pair i) w * disjointProdWord (i + 1) ws

private lemma evalWord_disjointProdWord_mem {G : Type*} [Group G] (W : Set (FreeGroup ℕ)) :
    ∀ (ws : List (FreeGroup ℕ)) (k : ℕ) (g : ℕ → G),
      (∀ w ∈ ws, w ∈ W) →
        FreeGroup.evalWord (disjointProdWord k ws) g ∈ Group.verbalSubgroup G W := by
  intro ws
  induction ws with
  | nil =>
    intro k g _
    simp [disjointProdWord, FreeGroup.evalWord_one]
  | cons w ws ih =>
    intro k g hws
    rw [disjointProdWord, FreeGroup.evalWord_mul, FreeGroup.evalWord_lift_of_comp]
    exact Subgroup.mul_mem _ (Group.evalWord_mem_verbalSubgroup (hws w List.mem_cons_self) _)
      (ih (k + 1) g fun u hu ↦ hws u (List.mem_cons_of_mem w hu))

private lemma evalWord_disjointProdWord_of_eq_one {G : Type*} [Group G] :
    ∀ (ws : List (FreeGroup ℕ)) (k : ℕ) (g : ℕ → G),
      (∀ (i : ℕ) (x : ℕ), k ≤ i → g (Nat.pair i x) = 1) →
        FreeGroup.evalWord (disjointProdWord k ws) g = 1 := by
  intro ws
  induction ws with
  | nil =>
    intro k g _
    simp [disjointProdWord, FreeGroup.evalWord_one]
  | cons w ws ih =>
    intro k g hg
    rw [disjointProdWord, FreeGroup.evalWord_mul, FreeGroup.evalWord_lift_of_comp]
    have hhead : g ∘ Nat.pair k = fun _ ↦ 1 := funext fun x ↦ hg k x le_rfl
    have htail : FreeGroup.evalWord (disjointProdWord (k + 1) ws) g = 1 :=
      ih (k + 1) g fun i x hi ↦ hg i x (by omega)
    rw [hhead, evalWord_one_fun, htail, mul_one]

private lemma evalWord_disjointProdWord_at {G : Type*} [Group G] :
    ∀ (ws : List (FreeGroup ℕ)) (k j : ℕ) (hj : j < ws.length) (ψ : ℕ → G),
      let φ : ℕ → G := fun m ↦ if (Nat.unpair m).1 = k + j then ψ (Nat.unpair m).2 else 1
      FreeGroup.evalWord (disjointProdWord k ws) φ = FreeGroup.evalWord ws[j] ψ := by
  intro ws
  induction ws with
  | nil =>
    intro k j hj _
    simp at hj
  | cons w ws ih =>
    intro k j hj ψ φ
    rw [disjointProdWord, FreeGroup.evalWord_mul, FreeGroup.evalWord_lift_of_comp]
    cases j with
    | zero =>
      have hhead : φ ∘ Nat.pair k = ψ := funext fun x ↦ by
        simp [φ, Nat.unpair_pair]
      have htail : FreeGroup.evalWord (disjointProdWord (k + 1) ws) φ = 1 :=
        evalWord_disjointProdWord_of_eq_one ws (k + 1) φ fun i x hi ↦ by
          have hne : i ≠ k := by omega
          simp [φ, Nat.unpair_pair, hne]
      rw [hhead, htail, mul_one]
      rfl
    | succ j' =>
      have hhead : φ ∘ Nat.pair k = fun _ ↦ 1 := funext fun x ↦ by
        simp [φ, Nat.unpair_pair]
      have hj' : j' < ws.length := by
        rw [List.length_cons] at hj
        omega
      have htail : FreeGroup.evalWord (disjointProdWord (k + 1) ws) φ =
          FreeGroup.evalWord ws[j'] ψ := by
        have hφ : φ = fun m ↦
            if (Nat.unpair m).1 = (k + 1) + j' then ψ (Nat.unpair m).2 else 1 := by
          ext m; simp [φ, Nat.add_assoc, Nat.add_comm 1 j']
        rw [hφ]
        exact ih (k + 1) j' hj' ψ
      rw [hhead, evalWord_one_fun, htail, one_mul]
      rfl

private lemma exists_fin_word_lift_eq (u : FreeGroup ℕ) :
    ∃ (m : ℕ) (w : FreeGroup (Fin m)), FreeGroup.lift (FreeGroup.of ∘ Fin.val) w = u := by
  induction u using FreeGroup.induction_on with
  | one => exact ⟨0, 1, map_one _⟩
  | of a => exact ⟨a + 1, FreeGroup.of ⟨a, Nat.lt_succ_self a⟩, by simp⟩
  | inv_of a _ => exact ⟨a + 1, (FreeGroup.of ⟨a, Nat.lt_succ_self a⟩)⁻¹, by simp⟩
  | mul x y ihx ihy =>
    obtain ⟨m₁, w₁, hw₁⟩ := ihx
    obtain ⟨m₂, w₂, hw₂⟩ := ihy
    let m := max m₁ m₂
    let f₁ : Fin m₁ → FreeGroup (Fin m) := FreeGroup.of ∘ Fin.castLE (le_max_left m₁ m₂)
    let f₂ : Fin m₂ → FreeGroup (Fin m) := FreeGroup.of ∘ Fin.castLE (le_max_right m₁ m₂)
    refine ⟨m, FreeGroup.lift f₁ w₁ * FreeGroup.lift f₂ w₂, ?_⟩
    have hcomp₁ :
        (FreeGroup.lift (FreeGroup.of ∘ (Fin.val : Fin m → ℕ))).comp (FreeGroup.lift f₁) =
          FreeGroup.lift (FreeGroup.of ∘ Fin.val) := by
      ext i
      simp [f₁]
    have hcomp₂ :
        (FreeGroup.lift (FreeGroup.of ∘ (Fin.val : Fin m → ℕ))).comp (FreeGroup.lift f₂) =
          FreeGroup.lift (FreeGroup.of ∘ Fin.val) := by
      ext i
      simp [f₂]
    rw [map_mul, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hcomp₁, hcomp₂, hw₁, hw₂]

/-- Every `verbalSeries d k` is determined by a single finite-variable group word when $3 \le d$
and $d$ is odd. -/
theorem exists_singleWord_verbalSeries {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (k : ℕ) :
    ∃ m : ℕ, ∃ w : FreeGroup (Fin m),
      verbalSeries d k = Group.verbalSubgroup (TreeAut (Fin d)) {w} := by
  obtain ⟨W, hW⟩ := exists_verbalSubgroup_verbalSeries hd hodd k
  have hlt : verbalSeries d (k + 1) < verbalSeries d k :=
    strictAnti_verbalSeries hd (Nat.lt_succ_self k)
  obtain ⟨g, hg1, hg2⟩ : ∃ g : TreeAut (Fin d),
      g ∈ verbalSeries d k ∧ g ∉ verbalSeries d (k + 1) := by
    by_contra hall
    push Not at hall
    exact hlt.not_ge fun x hx ↦ hall x hx
  have hgW : g ∈ Group.verbalSubgroup (TreeAut (Fin d)) W := hW ▸ hg1
  obtain ⟨ts, hts, rfl⟩ := exists_termList_of_mem_verbalSubgroup hgW
  let ws := ts.map Prod.fst
  let u := disjointProdWord 0 ws
  have hle_u : Group.verbalSubgroup (TreeAut (Fin d)) {u} ≤ verbalSeries d k := by
    rw [hW, Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
    rintro _ hx
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Set.mem_range] at hx
    obtain ⟨w', rfl, φ, rfl⟩ := hx
    rw [SetLike.mem_coe]
    exact evalWord_disjointProdWord_mem W ws 0 φ fun w hw ↦ by
      rw [List.mem_map] at hw
      obtain ⟨t, ht, rfl⟩ := hw
      exact hts t ht
  have hg_u : evalTermList ts ∈ Group.verbalSubgroup (TreeAut (Fin d)) {u} := by
    suffices hsub : ∀ ts' : List (FreeGroup ℕ × Bool × (ℕ → TreeAut (Fin d))),
        (∀ t ∈ ts', ∃ (j : ℕ) (hj : j < ws.length), ws[j] = t.1) →
          evalTermList ts' ∈ Group.verbalSubgroup (TreeAut (Fin d)) {u} by
      refine hsub ts fun t ht ↦ ?_
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem ht
      have hj' : j < ws.length := by simpa [ws] using hj
      refine ⟨j, hj', ?_⟩
      simp [ws, hjt]
    intro ts' hts'
    induction ts' with
    | nil => simp [evalTermList]
    | cons t ts' ih =>
      obtain ⟨j, hj, hjt⟩ := hts' t List.mem_cons_self
      have hwj : FreeGroup.evalWord t.1 t.2.2 ∈ Group.verbalSubgroup (TreeAut (Fin d)) {u} := by
        let φ : ℕ → TreeAut (Fin d) :=
          fun m ↦ if (Nat.unpair m).1 = 0 + j then t.2.2 (Nat.unpair m).2 else 1
        have heq := evalWord_disjointProdWord_at ws 0 j hj t.2.2
        rw [hjt] at heq
        rw [← heq]
        exact Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u) φ
      have hrest := ih fun s hs ↦ hts' s (List.mem_cons_of_mem t hs)
      rcases t with ⟨w₀, b₀, ψ₀⟩
      rw [evalTermList]
      refine Subgroup.mul_mem _ ?_ hrest
      cases b₀
      · simpa using hwj
      · simpa using Subgroup.inv_mem _ hwj
  have hge_u : verbalSeries d k ≤ Group.verbalSubgroup (TreeAut (Fin d)) {u} :=
    (verbalSeries_le_endomorphicClosure_of_mem_sdiff hd hodd k hg1 hg2).trans
      (endomorphicClosure_le_of_isFullyInvariant (isFullyInvariant_verbalSubgroup _ _) hg_u)
  have heq_u : verbalSeries d k = Group.verbalSubgroup (TreeAut (Fin d)) {u} :=
    le_antisymm hge_u hle_u
  obtain ⟨m, w, hw⟩ := exists_fin_word_lift_eq u
  refine ⟨m, w, ?_⟩
  rw [heq_u]
  refine le_antisymm ?_ ?_
  · rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
    rintro _ hx
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Set.mem_range] at hx
    obtain ⟨w', hw', g, rfl⟩ := hx
    rw [hw', ← hw, FreeGroup.evalWord_lift_of_comp, SetLike.mem_coe]
    exact Group.evalWord_mem_verbalSubgroup (Set.mem_singleton w) (g ∘ Fin.val)
  · rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
    rintro _ hx
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Set.mem_range] at hx
    obtain ⟨w', hw', g', rfl⟩ := hx
    let g : ℕ → TreeAut (Fin d) := fun n ↦ if hn : n < m then g' ⟨n, hn⟩ else 1
    have hg_comp : g ∘ Fin.val = g' := funext fun i ↦ by simp [g]
    have heq : FreeGroup.evalWord w g' = FreeGroup.evalWord u g := by
      rw [← hg_comp, ← FreeGroup.evalWord_lift_of_comp, hw]
    rw [hw', heq, SetLike.mem_coe]
    exact Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u) g

end Verbality

/-! ### 3. Theorem 20 and Formalization-Note Counterexamples -/

section Theorem20AndWitnesses

/-- **Theorem 20** (sharp classification for nontrivial subgroups): for odd $d \ge 3$, every
nontrivial fully invariant subgroup `H` of `TreeAut (Fin d)` equals `verbalSeries d k` for a
unique `k : ℕ`. -/
theorem exists_unique_verbalSeries_eq_of_isFullyInvariant {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {H : Subgroup (TreeAut (Fin d))} (hH : IsFullyInvariant H) (hH_ne : H ≠ ⊥) :
    ∃! k : ℕ, H = verbalSeries d k := by
  classical
  have hex_g : ∃ g ∈ H, g ≠ 1 := by
    by_contra h
    push Not at h
    exact hH_ne ((Subgroup.eq_bot_iff_forall H).mpr h)
  obtain ⟨g₁, hg₁, hg₁_ne⟩ := hex_g
  have hg₁_not : ∃ k : ℕ, g₁ ∉ verbalSeries d (k + 1) := by
    by_contra hall
    push Not at hall
    have hinf : g₁ ∈ ⨅ k : ℕ, verbalSeries d k := Subgroup.mem_iInf.mpr fun k ↦ by
      cases k with
      | zero => rw [verbalSeries_zero]; exact Subgroup.mem_top _
      | succ k => exact hall k
    rw [iInf_verbalSeries_eq_bot] at hinf
    exact hg₁_ne (Subgroup.mem_bot.mp hinf)
  obtain ⟨k₁, hk₁⟩ := hg₁_not
  have hex : ∃ k : ℕ, ∃ g ∈ H, g ∉ verbalSeries d (k + 1) := ⟨k₁, g₁, hg₁, hk₁⟩
  let k₀ := Nat.find hex
  obtain ⟨g₀, hg₀, hg₀_not⟩ := Nat.find_spec hex
  have hle : H ≤ verbalSeries d k₀ := by
    cases hk0 : k₀ with
    | zero => rw [verbalSeries_zero]; exact le_top
    | succ m =>
      have hmin := Nat.find_min hex (by omega : m < k₀)
      push Not at hmin
      exact fun x hx ↦ hmin x hx
  have hg₀_mem : g₀ ∈ verbalSeries d k₀ := hle hg₀
  have hge : verbalSeries d k₀ ≤ H :=
    (verbalSeries_le_endomorphicClosure_of_mem_sdiff hd hodd k₀ hg₀_mem hg₀_not).trans
      (endomorphicClosure_le_of_isFullyInvariant hH hg₀)
  refine ⟨k₀, le_antisymm hle hge, fun k hk ↦ ?_⟩
  exact (strictAnti_verbalSeries hd).injective (hk.symm.trans (le_antisymm hle hge))

/-- Complete classification of fully invariant subgroups of `TreeAut (Fin d)` for odd $d \ge 3$:
every fully invariant subgroup is either `⊥` or `verbalSeries d k` for a unique `k`. -/
theorem isFullyInvariant_eq_bot_or_exists_unique_verbalSeries {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {H : Subgroup (TreeAut (Fin d))} (hH : IsFullyInvariant H) :
    H = ⊥ ∨ ∃! k : ℕ, H = verbalSeries d k := by
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · exact Or.inr (exists_unique_verbalSeries_eq_of_isFullyInvariant hd hodd hH hbot)

/-- Every fully invariant subgroup of `TreeAut (Fin d)` (for odd $d \ge 3$, including `⊥`) is
verbal, defined by a single finite-variable group word. -/
theorem exists_singleWord_of_isFullyInvariant {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {H : Subgroup (TreeAut (Fin d))} (hH : IsFullyInvariant H) :
    ∃ m : ℕ, ∃ w : FreeGroup (Fin m), H = Group.verbalSubgroup (TreeAut (Fin d)) {w} := by
  rcases isFullyInvariant_eq_bot_or_exists_unique_verbalSeries hd hodd hH with
    rfl | ⟨k, hk, _⟩
  · refine ⟨0, 1, ?_⟩
    rw [eq_comm, Group.verbalSubgroup_eq_bot_iff_satisfiesIdentitySet,
      Group.satisfiesIdentitySet_iff]
    rintro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw, Group.satisfiesIdentity_iff]
    intro _
    exact FreeGroup.evalWord_one _
  · rw [hk]
    exact exists_singleWord_verbalSeries hd hodd k

/-- **Theorem 20** (bundled summary): for odd $d \ge 3$, `verbalSeries d` is a strictly descending
chain of fully invariant single-word verbal subgroups, exhausting all nontrivial fully invariant
subgroups of `TreeAut (Fin d)`, and every fully invariant subgroup is verbal. -/
theorem fullyInvariant_classification_theorem {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    StrictAnti (verbalSeries d) ∧
      (∀ k : ℕ, IsFullyInvariant (verbalSeries d k)) ∧
      (∀ k : ℕ, ∃ m : ℕ, ∃ w : FreeGroup (Fin m),
        verbalSeries d k = Group.verbalSubgroup (TreeAut (Fin d)) {w}) ∧
      (∀ {H : Subgroup (TreeAut (Fin d))}, IsFullyInvariant H → H ≠ ⊥ →
        ∃! k : ℕ, H = verbalSeries d k) ∧
      (∀ {H : Subgroup (TreeAut (Fin d))}, IsFullyInvariant H →
        ∃ m : ℕ, ∃ w : FreeGroup (Fin m), H = Group.verbalSubgroup (TreeAut (Fin d)) {w}) :=
  ⟨strictAnti_verbalSeries hd,
   isFullyInvariant_verbalSeries hd hodd,
   exists_singleWord_verbalSeries hd hodd,
   fun hH hne ↦ exists_unique_verbalSeries_eq_of_isFullyInvariant hd hodd hH hne,
   fun hH ↦ exists_singleWord_of_isFullyInvariant hd hodd hH⟩

/-- Formalization-note witness for Theorem 20 (`survey.tex` line 713): the trivial subgroup
`⊥ : Subgroup (TreeAut (Fin 3))` is fully invariant and single-word verbal, yet distinct from
`verbalSeries 3 k` for every `k : ℕ`. -/
theorem counterexample_theorem20_bot :
    IsFullyInvariant (⊥ : Subgroup (TreeAut (Fin 3))) ∧
      (∃ m : ℕ, ∃ w : FreeGroup (Fin m),
        (⊥ : Subgroup (TreeAut (Fin 3))) = Group.verbalSubgroup (TreeAut (Fin 3)) {w}) ∧
      ∀ k : ℕ, (⊥ : Subgroup (TreeAut (Fin 3))) ≠ verbalSeries 3 k := by
  refine ⟨isFullyInvariant_bot _, ?_, fun k hk ↦ ?_⟩
  · exact exists_singleWord_of_isFullyInvariant (d := 3) (by decide) (by decide)
      (isFullyInvariant_bot _)
  · have hlt : verbalSeries 3 (k + 1) < verbalSeries 3 k :=
      strictAnti_verbalSeries (d := 3) (by decide) (Nat.lt_succ_self k)
    rw [← hk] at hlt
    exact hlt.not_ge bot_le

/-- Formalization-note witness for the proof of Lemma 9 (`survey.tex` line 450): the
cyclic coordinate-shift map
$\theta((x_1, \dots, x_d)\sigma) = (x_2, \dots, x_d, x_1)\sigma$ fails to preserve
multiplication on `TreeAut (Fin 3)`. -/
theorem counterexample_lemma9_theta_not_mulHom :
    let θ : TreeAut (Fin 3) → TreeAut (Fin 3) := fun g ↦
      wreathPair
        (fun i : Fin 3 ↦
          g.restrictLetter (g.firstLevelPerm.symm ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩))
        g.firstLevelPerm
    ∃ g h : TreeAut (Fin 3), θ (g * h) ≠ θ g * θ h := by
  intro θ
  let i₀ : Fin 3 := 0
  let i₁ : Fin 3 := 1
  let y : TreeAut (Fin 3) := rootedPermHom (Equiv.swap i₀ i₁)
  let g : TreeAut (Fin 3) := rootedPermHom (Equiv.swap i₀ i₁)
  let h : TreeAut (Fin 3) := wreathPair (fun i : Fin 3 ↦ if i = i₀ then y else 1) 1
  refine ⟨g, h, fun heq ↦ ?_⟩
  have hgh : g * h =
      wreathPair (fun i : Fin 3 ↦ if Equiv.swap i₀ i₁ i = i₀ then y else 1)
        (Equiv.swap i₀ i₁) := by
    dsimp [g, h]
    rw [rootedPermHom_apply, wreathPair_mul]
    simp only [Pi.one_apply, one_mul, mul_one, Equiv.swap_inv]
    rfl
  have hθ_eval : ∀ (f : Fin 3 → TreeAut (Fin 3)) (σ : Equiv.Perm (Fin 3)),
      θ (wreathPair f σ) =
        wreathPair (fun i : Fin 3 ↦ f ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) σ := by
    intro f σ
    dsimp [θ]
    simp
  rw [hgh, hθ_eval] at heq
  have hθg : θ g = g := by
    dsimp [g]
    rw [rootedPermHom_apply, hθ_eval]
    rfl
  have hθh : θ h =
      wreathPair (fun i : Fin 3 ↦
        if (⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i₀ then y else 1) 1 := by
    dsimp [h]
    rw [hθ_eval]
  rw [hθg, hθh, show g = wreathPair 1 (Equiv.swap i₀ i₁) from rootedPermHom_apply _,
    wreathPair_mul, Equiv.swap_inv, mul_one, wreathPair_eq_iff] at heq
  have hc0 := congrFun heq.1 i₀
  simp only [Pi.one_apply, one_mul] at hc0
  have hlhs : Equiv.swap i₀ i₁ (⟨(i₀.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i₀ := by
    decide
  have hrhs : ((⟨((Equiv.swap i₀ i₁ i₀).1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i₀) =
      False := by
    decide
  simp only [hlhs, ↓reduceIte, hrhs] at hc0
  have h01 : (Equiv.swap i₀ i₁) i₀ = i₀ := by
    have := congrArg (fun a : TreeAut (Fin 3) ↦ a.firstLevelPerm i₀) hc0
    simpa [y] using this
  exact absurd h01 (by decide)

/-- Formalization-note witness for the proof of Lemma 14 (`survey.tex` lines 576–577):
with $h = (1, 1, 1)(0\;1\;2)$, $a = \mathrm{rootedPermHom}(\mathrm{swap}\;0\;1)$, and
$x = (a^{-1}, a, 1)$, $h^x h^{-1} \ne (a, a^{-1}, 1)$ in `TreeAut (Fin 3)` because the third
coordinate of $h^x h^{-1}$ is $a \ne 1$. -/
theorem counterexample_lemma14_conj_ne :
    let i₀ : Fin 3 := 0
    let i₁ : Fin 3 := 1
    let i₂ : Fin 3 := 2
    let h : TreeAut (Fin 3) := rootedPermHom (Equiv.swap i₀ i₁ * Equiv.swap i₁ i₂)
    let a : TreeAut (Fin 3) := rootedPermHom (Equiv.swap i₀ i₁)
    let x : TreeAut (Fin 3) :=
      wreathPair (fun i : Fin 3 ↦ if i = i₀ then a⁻¹ else if i = i₁ then a else 1) 1
    paperConj h x * h⁻¹ ≠
      wreathPair (fun i : Fin 3 ↦ if i = i₀ then a else if i = i₁ then a⁻¹ else 1) 1 := by
  intro i₀ i₁ i₂ h a x heq
  let c : Equiv.Perm (Fin 3) := Equiv.swap i₀ i₁ * Equiv.swap i₁ i₂
  have hh_def : h = wreathPair 1 c := rootedPermHom_apply c
  rw [hh_def, wreathPair_inv, wreathPair_conj, wreathPair_mul, wreathPair_eq_iff] at heq
  have hc2 := congrFun heq.1 i₂
  have hcinv2 : c⁻¹ i₂ = i₁ := by decide
  simp only [Pi.one_apply, Equiv.Perm.one_apply, inv_one, mul_one, hcinv2] at hc2
  have hi20 : i₂ ≠ i₀ := by decide
  have hi21 : i₂ ≠ i₁ := by decide
  have hi10 : i₁ ≠ i₀ := by decide
  simp only [hi20, ↓reduceIte, hi21, hi10, inv_one] at hc2
  have h01 : (Equiv.swap i₀ i₁) i₀ = i₀ := by
    have := congrArg (fun z : TreeAut (Fin 3) ↦ z.firstLevelPerm i₀) hc2
    simpa [a] using this
  exact absurd h01 (by decide)

end Theorem20AndWitnesses

end Papers.arxiv_2402_08501
