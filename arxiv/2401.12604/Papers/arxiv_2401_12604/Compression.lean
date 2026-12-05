module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.PeckingOrder
public import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separations via the Compression Rate

This module formalizes Section 5 of *On Pigeonhole Principles and Ramsey in TFNP*
(arXiv:2401.12604): the randomized black-box lower bound separating `PPP^{dt}` (`2-Pigeon`) from
`n-PWPP^{dt}` via the compression rate (`thm:lb:compression`, `lem:claim1`, `lem:depth_0`,
`lemma:useless_h1h2`, `lem:hit`, `lemma:nothit_h1h2`), and the corollary
`PPP^{dt} ⊈ n-PWPP^{dt}`.

## Main definitions

* `PigeonDT`: pigeon-alphabet decision trees querying `h : Fin (N + 1) → Fin N`.
* `permMap`: hard `2-Pigeon^{N+1}_N` instance induced by a permutation `π : Equiv.Perm (Fin N)`
  with the `(N+1)`-st pigeon mapped to hole `0`.
* `swapSol`: the "second dice" permutation swapping the unique solution `π⁻¹(0)` to `j*`.

## Main results

* `card_perm_queries_hit_le`: exact factorial bound
  `#{π | i*(π) ∈ queries T π} ≤ T.depth * (N - 1)!`.
* `card_perm_no_nonWit_le`: Lemma `lem:claim1` (`main.tex:1213`).
* `swapSol_sum_eq`: uniform marginal invariance of the second dice.
* `card_perm_success_depth_zero_le`: Lemma `lem:depth_0` (`main.tex:1239`).
* `card_perm_success_step_le`: Lemmas `lem:hit` and `lemma:nothit_h1h2` (`main.tex:1300, 1312`).
* `no_randDTReduction_pigeon_to_weak`: quantitative Theorem `thm:lb:compression` (`main.tex:1176`).
* `not_mem_nPWPPdt_tightPigeonTwo`: Corollary `PPP^{dt} ⊈ n-PWPP^{dt}` (`main.tex:1178`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib

/-! ### Pigeon-alphabet decision trees -/

/-- A decision tree over a pigeonhole map `h : Fin M → Fin N` that queries an entire pigeon
`p : Fin M` and branches on its hole `v : Fin N`. -/
inductive PigeonDT (M N : ℕ) (O : Type*) : Type _
  | leaf (o : O)
  | node (p : Fin M) (branches : Fin N → PigeonDT M N O)

namespace PigeonDT

variable {M N : ℕ} {O : Type*}

/-- Evaluate a pigeon-query decision tree on `h : Fin M → Fin N`. -/
@[expose] def eval : PigeonDT M N O → (Fin M → Fin N) → O
  | .leaf o, _ => o
  | .node p br, h => (br (h p)).eval h

/-- Depth of a pigeon-query decision tree. -/
@[expose] def depth : PigeonDT M N O → ℕ
  | .leaf _ => 0
  | .node _ br => 1 + Finset.univ.sup fun v => (br v).depth

/-- The finite set of pigeons in `Fin M` queried when evaluating `T` on `h`. -/
@[expose] def queries : PigeonDT M N O → (Fin M → Fin N) → Finset (Fin M)
  | .leaf _, _ => ∅
  | .node p br, h => insert p ((br (h p)).queries h)

theorem card_queries_le_depth (T : PigeonDT M N O) (h : Fin M → Fin N) :
    (T.queries h).card ≤ T.depth := by
  induction T with
  | leaf _ => simp [queries, depth]
  | node p br ih =>
    simp only [queries, depth]
    have h1 : (insert p ((br (h p)).queries h)).card ≤ ((br (h p)).queries h).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (br (h p)).depth ≤ Finset.univ.sup fun v => (br v).depth :=
      Finset.le_sup (f := fun v => (br v).depth) (Finset.mem_univ (h p))
    have h3 := ih (h p)
    omega

theorem eval_eq_of_eq_on_queries (T : PigeonDT M N O) {h₁ h₂ : Fin M → Fin N}
    (heq : ∀ p ∈ T.queries h₁, h₁ p = h₂ p) :
    T.eval h₁ = T.eval h₂ ∧ T.queries h₁ = T.queries h₂ := by
  induction T with
  | leaf o => simp [eval, queries]
  | node p br ih =>
    have hp : h₁ p = h₂ p := heq p (by simp [queries])
    have hsub : ∀ q ∈ (br (h₁ p)).queries h₁, h₁ q = h₂ q :=
      fun q hq => heq q (by simp [queries, hq])
    obtain ⟨hev, hq⟩ := ih (h₁ p) hsub
    simp only [eval, queries, ← hp, hev, hq, and_self]

/-- Convert any binary decision tree on `Fin (M * bitWidth N)` into an equivalent `PigeonDT`
with depth no larger than the binary tree's depth. -/
def ofBinary : DecisionTree (Fin (M * bitWidth N)) O → PigeonDT M N O
  | .leaf o => .leaf o
  | .node idx t₀ t₁ =>
    let q := finProdFinEquiv.symm idx
    .node q.1 fun v => if encodeFin v q.2 then ofBinary t₁ else ofBinary t₀

theorem eval_ofBinary (T : DecisionTree (Fin (M * bitWidth N)) O) (h : Fin M → Fin N) :
    (ofBinary T).eval h = T.eval (encodeMap h) := by
  induction T with
  | leaf o => rfl
  | node idx t₀ t₁ ih₀ ih₁ =>
    simp only [ofBinary, eval, DecisionTree.eval_node, encodeMap_apply]
    set q := finProdFinEquiv.symm idx
    cases hb : encodeFin (h q.1) q.2
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      exact ih₀
    · simp only [↓reduceIte, Bool.cond_true]
      exact ih₁

theorem depth_ofBinary_le (T : DecisionTree (Fin (M * bitWidth N)) O) :
    (ofBinary T).depth ≤ T.depth := by
  induction T with
  | leaf o => simp [ofBinary, depth]
  | node idx t₀ t₁ ih₀ ih₁ =>
    simp only [ofBinary, depth, DecisionTree.depth_node]
    have hsup : (Finset.univ.sup fun v : Fin N =>
        (if encodeFin v (finProdFinEquiv.symm idx).2 =
          true then ofBinary t₁ else ofBinary t₀).depth) ≤
        max t₀.depth t₁.depth := by
      refine Finset.sup_le fun v _ => ?_
      split_ifs
      · exact ih₁.trans (le_max_right _ _)
      · exact ih₀.trans (le_max_left _ _)
    omega

end PigeonDT

/-! ### The hard permutation distribution `D_N` and the second dice `swapSol` -/

/-- Lift a permutation `π : Equiv.Perm (Fin N)` to a `2-Pigeon^{N+1}_N` instance `permMap hN π`:
pigeons `0 .. N - 1` follow `π`, and pigeon `N` maps to hole `0`. -/
@[expose] def permMap {N : ℕ} (hN : 0 < N) (π : Equiv.Perm (Fin N)) : Fin (N + 1) → Fin N :=
  fun p => if hp : p.val < N then π ⟨p.val, hp⟩ else ⟨0, hN⟩

/-- The unique colliding pigeon in `Fin N` for `permMap hN π`, namely `π⁻¹(0)`. -/
@[expose] def uniqueSol {N : ℕ} (hN : 0 < N) (π : Equiv.Perm (Fin N)) : Fin N :=
  π.symm ⟨0, hN⟩

/-- The canonical 2-collision set `{i*(π), N}` of `permMap hN π`. -/
@[expose] def uniqueSolSet {N : ℕ} (hN : 0 < N) (π : Equiv.Perm (Fin N)) : Finset (Fin (N + 1)) :=
  {⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩, ⟨N, Nat.lt_succ_self N⟩}

/-- Every valid 2-collision of `permMap hN π` equals `uniqueSolSet hN π`. -/
theorem isTCollision_permMap_iff {N : ℕ} (hN : 0 < N) (π : Equiv.Perm (Fin N))
    (S : Finset (Fin (N + 1))) :
    IsTCollision 2 (permMap hN π) S ↔ S = uniqueSolSet hN π := by
  classical
  constructor
  · rintro ⟨hcard, y, hy⟩
    have hgt1 : 1 < S.card := by omega
    -- If both elements of `S` had `p.val < N`, injectivity of `π` would contradict `S.card = 2`.
    have hNmem : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) ∈ S := by
      by_contra hnot
      obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨p₂, hp₂, hne⟩ := Finset.exists_mem_ne hgt1 p₁
      have h1lt : p₁.val < N := by
        have := p₁.isLt; by_contra hge
        have : p₁ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (show p₁.val = N by omega)
        exact hnot (this ▸ hp₁)
      have h2lt : p₂.val < N := by
        have := p₂.isLt; by_contra hge
        have : p₂ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (show p₂.val = N by omega)
        exact hnot (this ▸ hp₂)
      have e1 : π ⟨p₁.val, h1lt⟩ = y := by simpa [permMap, h1lt] using hy p₁ hp₁
      have e2 : π ⟨p₂.val, h2lt⟩ = y := by simpa [permMap, h2lt] using hy p₂ hp₂
      have heq := π.injective (e1.trans e2.symm)
      exact hne (Fin.ext (congrArg (Fin.val (n := N)) heq).symm)
    have hy0 : y = ⟨0, hN⟩ := by
      have := hy ⟨N, Nat.lt_succ_self N⟩ hNmem
      simpa [permMap] using this.symm
    obtain ⟨p₁, hp₁, hne⟩ := Finset.exists_mem_ne hgt1 ⟨N, Nat.lt_succ_self N⟩
    have h1lt : p₁.val < N := by
      have := p₁.isLt; by_contra hge
      exact hne (Fin.ext (show p₁.val = N by omega))
    have hp1_eq : (⟨p₁.val, h1lt⟩ : Fin N) = uniqueSol hN π := by
      apply π.injective
      have e1 : π ⟨p₁.val, h1lt⟩ = y := by simpa [permMap, h1lt] using hy p₁ hp₁
      rw [e1, hy0, uniqueSol, Equiv.apply_symm_apply]
    have hsub : uniqueSolSet hN π ⊆ S := by
      intro x hx
      simp only [uniqueSolSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have : (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) =
            p₁ := Fin.ext (by rw [← hp1_eq])
        rwa [this]
      · exact hNmem
    have hcard_u : (uniqueSolSet hN π).card = 2 := by
      rw [uniqueSolSet, Finset.card_pair]
      intro heq
      have hval : (uniqueSol hN π).val = N := congrArg Fin.val heq
      have := (uniqueSol hN π).isLt
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · rintro rfl
    refine ⟨?_, ⟨0, hN⟩, fun p hp => ?_⟩
    · rw [uniqueSolSet, Finset.card_pair]
      intro heq
      have hval : (uniqueSol hN π).val = N := congrArg Fin.val heq
      have := (uniqueSol hN π).isLt
      omega
    · simp only [uniqueSolSet, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [permMap, uniqueSol]
      · simp [permMap]

/-- The "second dice" permutation (`main.tex:1242`): swap the unique solution of `π` from
`uniqueSol hN π` to `j*`. -/
@[expose] def swapSol {N : ℕ} (hN : 0 < N) (π : Equiv.Perm (Fin N)) (jStar : Fin N) :
    Equiv.Perm (Fin N) :=
  π * Equiv.swap (uniqueSol hN π) jStar

theorem uniqueSol_swapSol {N : ℕ} (hN : 0 < N) (π : Equiv.Perm (Fin N)) (jStar : Fin N) :
    uniqueSol hN (swapSol hN π jStar) = jStar := by
  unfold swapSol
  unfold uniqueSol
  apply (π * Equiv.swap (π.symm ⟨0, hN⟩) jStar).injective
  rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
    Equiv.apply_symm_apply]

theorem permMap_swapSol_eq_of_ne {N : ℕ} (hN : 0 < N) (π : Equiv.Perm (Fin N)) (jStar : Fin N)
    (p : Fin (N + 1))
    (hp1 : p.val ≠ (uniqueSol hN π).val) (hp2 : p.val ≠ jStar.val) :
    permMap hN (swapSol hN π jStar) p = permMap hN π p := by
  unfold permMap swapSol
  split_ifs with hlt
  · simp only [Equiv.Perm.mul_apply]
    have hne1 : (⟨p.val, hlt⟩ : Fin N) ≠ uniqueSol hN π := fun h => hp1 (congrArg Fin.val h)
    have hne2 : (⟨p.val, hlt⟩ : Fin N) ≠ jStar := fun h => hp2 (congrArg Fin.val h)
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · rfl

/-- Exact marginal uniformity of the second dice: summing any function `Φ` over `(π, j*)` equals
`N` times its sum over `σ ∈ Equiv.Perm (Fin N)`. -/
theorem sum_swapSol {N : ℕ} (hN : 0 < N) (Φ : Equiv.Perm (Fin N) → ℝ) :
    ∑ π : Equiv.Perm (Fin N), ∑ jStar : Fin N, Φ (swapSol hN π jStar) =
      (N : ℝ) * ∑ σ : Equiv.Perm (Fin N), Φ σ := by
  -- Explicit bijection `(π, j*) ↦ (swapSol hN π j*, uniqueSol hN π)` on `Perm (Fin N) × Fin N`!
  let fwd : Equiv.Perm (Fin N) × Fin N → Equiv.Perm (Fin N) × Fin N :=
    fun p => (swapSol hN p.1 p.2, uniqueSol hN p.1)
  let bwd : Equiv.Perm (Fin N) × Fin N → Equiv.Perm (Fin N) × Fin N :=
    fun q => (q.1 * Equiv.swap q.2 (uniqueSol hN q.1), uniqueSol hN q.1)
  have hleft : Function.LeftInverse bwd fwd := by
    rintro ⟨π, jStar⟩
    dsimp only [fwd, bwd]
    rw [uniqueSol_swapSol]
    ext1
    · unfold swapSol
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · rfl
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨σ, iStar⟩
    dsimp only [fwd, bwd]
    have hu : uniqueSol hN (σ * Equiv.swap iStar (uniqueSol hN σ)) = iStar := by
      unfold uniqueSol
      apply (σ * Equiv.swap iStar (σ.symm ⟨0, hN⟩)).injective
      rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.apply_symm_apply]
    ext1
    · unfold swapSol
      rw [hu, mul_assoc, Equiv.swap_mul_self, mul_one]
    · exact hu
  let e : Equiv.Perm (Fin N) × Fin N ≃ Equiv.Perm (Fin N) × Fin N :=
    ⟨fwd, bwd, hleft, hright⟩
  calc ∑ π : Equiv.Perm (Fin N), ∑ jStar : Fin N, Φ (swapSol hN π jStar)
      = ∑ p : Equiv.Perm (Fin N) × Fin N, Φ (e p).1 := by
        rw [Fintype.sum_prod_type]; rfl
    _ = ∑ q : Equiv.Perm (Fin N) × Fin N, Φ q.1 :=
        Fintype.sum_equiv e _ (fun q => Φ q.1) (fun _ => rfl)
    _ = ∑ σ : Equiv.Perm (Fin N), ∑ _iStar : Fin N, Φ σ := Fintype.sum_prod_type _
    _ = (N : ℝ) * ∑ σ : Equiv.Perm (Fin N), Φ σ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]

/-! ### Exact factorial hitting bound (`lem:claim1`) -/

/-- Exact factorial bound for querying `i*(π) = π⁻¹(0)`: for any `PigeonDT (N + 1) N O`,
at most `T.depth * (N - 1)!` permutations `π : Equiv.Perm (Fin N)` have `i*(π)` queried by `T`
on `permMap hN π`. -/
theorem card_perm_queries_hit_le {N : ℕ} {O : Type*} (hN : 0 < N)
    (T : PigeonDT (N + 1) N O) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
      (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
        T.queries (permMap hN π)).card ≤ T.depth * (N - 1).factorial := by
  classical
  -- Induct on `T` generalizing a partial injection `σ : Fin N → Option (Fin N)` avoiding hole `0`.
  suffices hgen : ∀ (T : PigeonDT (N + 1) N O) (σ : Fin N → Option (Fin N)),
      (∀ i j v, σ i = some v → σ j = some v → i = j) →
      (∀ i, σ i ≠ some ⟨0, hN⟩) →
      (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
        (∀ i v, σ i = some v → π i = v) ∧
        (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
          T.queries (permMap hN π)).card ≤
        T.depth * (N - (Finset.univ.filter fun i : Fin N => (σ i).isSome).card - 1).factorial by
    have h0 := hgen T (fun _ => none) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)
    have hempty : (Finset.univ.filter fun i : Fin N => ((none : Option (Fin N))).isSome).card =
      0 := by
      simp
    rw [hempty, Nat.sub_zero] at h0
    convert h0 using 2
    ext π; simp
  intro T
  induction T with
  | leaf o =>
    intro σ _ _
    simp [PigeonDT.queries, PigeonDT.depth]
  | node p br ih =>
    intro σ hinj hno0
    let domσ : Finset (Fin N) := Finset.univ.filter fun i => (σ i).isSome
    let r := domσ.card
    have hr_lt : r < N := by
      -- Since `σ` avoids `0` and is injective, `domσ` maps injectively into `Fin N \ {0}`!
      let img : Finset (Fin N) := Finset.univ.filter fun v => ∃ i, σ i = some v
      have hcard_eq : domσ.card = img.card := by
        refine Finset.card_bij (fun i hi => Option.get (σ i) (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Option.some_get _).symm⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          have e1 := (Option.some_get (Finset.mem_filter.mp hi₁).2).symm
          have e2 := (Option.some_get (Finset.mem_filter.mp hi₂).2).symm
          rw [heq] at e1
          exact hinj i₁ i₂ _ e1 e2
        · intro v hv
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩, by simp [hi]⟩
      have hsub : img ⊆ Finset.univ.erase ⟨0, hN⟩ := by
        intro v hv
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_erase.mpr ⟨fun heq => hno0 i (heq ▸ hi), Finset.mem_univ v⟩
      have hle := (Finset.card_le_card hsub).trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
      dsimp only [r]; omega
    have hbr_le : ∀ v : Fin N, (br v).depth + 1 ≤ (PigeonDT.node p br).depth := fun v => by
      simp only [PigeonDT.depth]
      have := Finset.le_sup (f := fun w => (br w).depth) (Finset.mem_univ v)
      omega
    by_cases hpN : p.val < N
    · let p' : Fin N := ⟨p.val, hpN⟩
      cases hsp : σ p' with
      | some v₀ =>
        -- `p'` is already fixed to `v₀ ≠ 0`, so `p ≠ uniqueSol π`, and we recurse on `br v₀`!
        have hv0_ne : v₀ ≠ ⟨0, hN⟩ := fun heq => hno0 p' (heq ▸ hsp)
        have hsub :
            (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
              (∀ i v, σ i = some v → π i = v) ∧
              (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
                (PigeonDT.node p br).queries (permMap hN π)) ⊆
            (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
              (∀ i v, σ i = some v → π i = v) ∧
              (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
                (br v₀).queries (permMap hN π)) := by
          intro π hπ
          obtain ⟨hext, hq⟩ := (Finset.mem_filter.mp hπ).2
          have hπp : π p' = v₀ := hext p' v₀ hsp
          have hpm : permMap hN π p = v₀ := by simp [permMap, hpN, p', hπp]
          simp only [PigeonDT.queries, Finset.mem_insert, hpm] at hq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext, ?_⟩
          rcases hq with heq | hmem
          · exfalso
            have hval : (uniqueSol hN π).val = p.val := congrArg Fin.val heq
            have hu : uniqueSol hN π = p' := Fin.ext hval
            have h0 : π p' = ⟨0, hN⟩ := by rw [← hu]; simp [uniqueSol]
            exact hv0_ne (hπp.symm.trans h0)
          · exact hmem
        calc _ ≤ (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
                  (∀ i v, σ i = some v → π i = v) ∧
                  (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
                    (br v₀).queries (permMap hN π)).card := Finset.card_le_card hsub
          _ ≤ (br v₀).depth * (N - r - 1).factorial := ih v₀ σ hinj hno0
          _ ≤ (PigeonDT.node p br).depth * (N - r - 1).factorial :=
              Nat.mul_le_mul_right _ (by have := hbr_le v₀; omega)
      | none =>
        -- Partition by `v = π p' ∈ avail := Fin N \ im(σ)`!
        let avail : Finset (Fin N) := Finset.univ.filter fun v => ∀ i, σ i ≠ some v
        have havail_card : avail.card = N - r := by
          let img : Finset (Fin N) := Finset.univ.filter fun v => ∃ i, σ i = some v
          have hcard_eq : r = img.card := by
            refine Finset.card_bij (fun i hi => Option.get (σ i) (Finset.mem_filter.mp hi).2)
              ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Option.some_get _).symm⟩
            · intro i₁ hi₁ i₂ hi₂ heq
              have e1 := (Option.some_get (Finset.mem_filter.mp hi₁).2).symm
              have e2 := (Option.some_get (Finset.mem_filter.mp hi₂).2).symm
              rw [heq] at e1
              exact hinj i₁ i₂ _ e1 e2
            · intro v hv
              obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩, by simp [hi]⟩
          have hcompl : avail = Finset.univ \ img := by
            ext v; simp [avail, img]
          rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ img), Finset.card_univ,
            Fintype.card_fin, ← hcard_eq]
        have h0avail : (⟨0, hN⟩ : Fin N) ∈ avail :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno0⟩
        -- Count permutations extending `σ` with `π p' = v₀` for ANY `v₀ ∈ avail`: equals `(N - r -
        -- 1)!`!
        have hcount_ext : ∀ (v₀ : Fin N), v₀ ∈ avail →
            (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
              (∀ i v, Function.update σ p' (some v₀) i = some v → π i = v)).card =
            (N - r - 1).factorial := by
          intro v₀ hv₀
          let σ' := Function.update σ p' (some v₀)
          let dom' : Finset (Fin N) := Finset.univ.filter fun i => (σ' i).isSome
          have hp'_not : p' ∉ domσ := by simp [domσ, hsp]
          have hdom'_eq : dom' = insert p' domσ := by
            ext i
            by_cases hi : i = p'
            · subst hi; simp [dom', σ']
            · simp [dom', domσ, σ', hi]
          have hdom'_card : dom'.card = r + 1 := by
            rw [hdom'_eq, Finset.card_insert_of_notMem hp'_not]
          let img' : Finset (Fin N) := Finset.univ.filter fun v => ∃ i, σ' i = some v
          have hinj' : ∀ i j v, σ' i = some v → σ' j = some v → i = j := by
            intro i j v h1 h2
            by_cases hi : i = p' <;> by_cases hj : j = p'
            · rw [hi, hj]
            · subst hi
              simp only [σ', Function.update_self, Option.some.injEq] at h1
              subst h1
              simp only [σ', Function.update_of_ne hj] at h2
              exact False.elim ((Finset.mem_filter.mp hv₀).2 j h2)
            · subst hj
              simp only [σ', Function.update_self, Option.some.injEq] at h2
              subst h2
              simp only [σ', Function.update_of_ne hi] at h1
              exact False.elim ((Finset.mem_filter.mp hv₀).2 i h1)
            · simp only [σ', Function.update_of_ne hi] at h1
              simp only [σ', Function.update_of_ne hj] at h2
              exact hinj i j v h1 h2
          have himg'_card : img'.card = r + 1 := by
            rw [← hdom'_card]
            symm
            refine Finset.card_bij (fun i hi => Option.get (σ' i) (Finset.mem_filter.mp hi).2)
              ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Option.some_get _).symm⟩
            · intro i₁ hi₁ i₂ hi₂ heq
              have e1 := (Option.some_get (Finset.mem_filter.mp hi₁).2).symm
              have e2 := (Option.some_get (Finset.mem_filter.mp hi₂).2).symm
              rw [heq] at e1
              exact hinj' i₁ i₂ _ e1 e2
            · intro v hv
              obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩, by simp [hi]⟩
          -- Bijection between `{π | π extends σ'}` and `(Finset.univ \ dom') ≃ (Finset.univ \
          -- img')`!
          let A : Finset (Fin N) := Finset.univ \ dom'
          let B : Finset (Fin N) := Finset.univ \ img'
          have hAcard : A.card = N - r - 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hdom'_card]; omega
          have hBcard : B.card = N - r - 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, himg'_card]; omega
          have hAB_equiv : Fintype.card (A ≃ B) = (N - r - 1).factorial := by
            have eA : A ≃ Fin (N - r - 1) := Fintype.equivFinOfCardEq (by simp [hAcard])
            have eB : B ≃ Fin (N - r - 1) := Fintype.equivFinOfCardEq (by simp [hBcard])
            have eAll : (A ≃ B) ≃ Equiv.Perm (Fin (N - r - 1)) :=
              { toFun := fun f => eA.symm.trans (f.trans eB)
                invFun := fun g => eA.trans (g.trans eB.symm)
                left_inv := fun f => by ext x; simp
                right_inv := fun g => by ext x; simp }
            rw [Fintype.card_congr eAll, Fintype.card_perm, Fintype.card_fin]
          rw [← hAB_equiv, ← Finset.card_univ]
          -- Show bijection between the filtered perms and `A ≃ B`.
          refine Finset.card_bij
            (fun π hπ =>
              have hext : ∀ i v, σ' i = some v → π i = v := (Finset.mem_filter.mp hπ).2
              { toFun := fun ⟨i, hi⟩ => ⟨π i, by
                  rw [Finset.mem_sdiff]
                  refine ⟨Finset.mem_univ _, fun himg => ?_⟩
                  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp himg).2
                  have hπj : π j = π i := hext j (π i) hj
                  have hji : j = i := π.injective hπj
                  have : i ∈ dom' := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, by rw [← hji]; simp [hj]⟩
                  exact (Finset.mem_sdiff.mp hi).2 this⟩
                invFun := fun ⟨v, hv⟩ => ⟨π.symm v, by
                  rw [Finset.mem_sdiff]
                  refine ⟨Finset.mem_univ _, fun hdom => ?_⟩
                  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hdom).2
                  have hπw : π (π.symm v) = w := hext (π.symm v) w hw
                  simp only [Equiv.apply_symm_apply] at hπw
                  subst hπw
                  have : v ∈ img' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.symm v, hw⟩
                  exact (Finset.mem_sdiff.mp hv).2 this⟩
                left_inv := fun ⟨i, _⟩ => by ext; simp
                right_inv := fun ⟨v, _⟩ => by ext; simp })
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro π₁ hπ₁ π₂ hπ₂ heq
            ext i
            by_cases hi : i ∈ dom'
            · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
              rw [(Finset.mem_filter.mp hπ₁).2 i v hv, (Finset.mem_filter.mp hπ₂).2 i v hv]
            · have hiA : i ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
              exact congrArg Fin.val (congrArg (fun f : A ≃ B => (f ⟨i, hiA⟩).1) heq)
          · intro f _
            -- Build `π : Equiv.Perm (Fin N)` equal to `σ'` on `dom'` and `f` on `A`!
            let hfun_to : Fin N → Fin N := fun i =>
              if hi : i ∈ dom' then Option.get (σ' i) (Finset.mem_filter.mp hi).2
              else (f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
            let hfun_inv : Fin N → Fin N := fun v =>
              if hv : v ∈ img' then Classical.choose (Finset.mem_filter.mp hv).2
              else (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1
            have hleft : Function.LeftInverse hfun_inv hfun_to := by
              intro i
              dsimp only [hfun_to, hfun_inv]
              by_cases hi : i ∈ dom'
              · simp only [hi, ↓reduceDIte]
                have hv : Option.get (σ' i) (Finset.mem_filter.mp hi).2 ∈ img' :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Option.some_get _).symm⟩
                simp only [hv, ↓reduceDIte]
                have hspec := Classical.choose_spec (Finset.mem_filter.mp hv).2
                exact hinj' _ i _ hspec (Option.some_get _).symm
              · simp only [hi, ↓reduceDIte]
                have hB := (f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2
                have hnv : (f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 ∉ img' :=
                  (Finset.mem_sdiff.mp hB).2
                simp [hnv]
            have hright : Function.RightInverse hfun_inv hfun_to := by
              intro v
              dsimp only [hfun_to, hfun_inv]
              by_cases hv : v ∈ img'
              · simp only [hv, ↓reduceDIte]
                have hspec := Classical.choose_spec (Finset.mem_filter.mp hv).2
                have hi : Classical.choose (Finset.mem_filter.mp hv).2 ∈ dom' :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hspec]⟩
                simp only [hi, ↓reduceDIte]
                have hget := (Option.some_get (Finset.mem_filter.mp hi).2).symm
                exact Option.some.inj (hget.symm.trans hspec)
              · simp only [hv, ↓reduceDIte]
                have hA := (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).2
                have hni : (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1 ∉ dom' :=
                  (Finset.mem_sdiff.mp hA).2
                simp [hni]
            let π : Equiv.Perm (Fin N) := ⟨hfun_to, hfun_inv, hleft, hright⟩
            refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i v hiv => ?_⟩, ?_⟩
            · have hiv' : σ' i = some v := hiv
              have hi : i ∈ dom' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hiv']⟩
              dsimp only [π, Equiv.coe_fn_mk, hfun_to]
              simp [hi, hiv']
            · ext ⟨i, hiA⟩
              have hni : i ∉ dom' := (Finset.mem_sdiff.mp hiA).2
              dsimp only [π, Equiv.coe_fn_mk, hfun_to]
              simp [hni]
        -- Partition the target set by `v = π p' ∈ avail`!
        let target := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
          (∀ i v, σ i = some v → π i = v) ∧
          (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
            (PigeonDT.node p br).queries (permMap hN π)
        have hpart : target.card =
            ∑ v ∈ avail, (target.filter fun π => π p' = v).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext π
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hπ
              refine ⟨π p', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩, hπ, rfl⟩
              have hπi := (Finset.mem_filter.mp hπ).2.1 i (π p') hi
              have hEq := π.injective hπi
              subst hEq; simp [hsp] at hi
            · rintro ⟨_, _, hπ, _⟩; exact hπ
          · intro v₁ _ v₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro π h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart, ← Finset.add_sum_erase avail _ h0avail]
        -- Term `v = 0`: bounded by `(N - r - 1)!` via `hcount_ext`!
        have hterm0 : (target.filter fun π => π p' = ⟨0, hN⟩).card ≤ (N - r - 1).factorial := by
          rw [← hcount_ext ⟨0, hN⟩ h0avail]
          refine Finset.card_le_card fun π hπ => ?_
          obtain ⟨hπt, hπp⟩ := Finset.mem_filter.mp hπ
          have hext := (Finset.mem_filter.mp hπt).2.1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i v hiv => ?_⟩
          by_cases hip : i = p'
          · subst hip; simp only [Function.update_self, Option.some.injEq] at hiv; rw [← hiv, hπp]
          · simp only [Function.update_of_ne hip] at hiv; exact hext i v hiv
        -- Terms `v ∈ avail.erase 0`: apply `ih v` on `σ_v := Function.update σ p' (some v)`!
        have hterm_pos : ∀ v ∈ avail.erase ⟨0, hN⟩,
            (target.filter fun π => π p' = v).card ≤
              (br v).depth * (N - (r + 1) - 1).factorial := by
          intro v hv
          have hvne : v ≠ ⟨0, hN⟩ := (Finset.mem_erase.mp hv).1
          have hvav : v ∈ avail := (Finset.mem_erase.mp hv).2
          let σ' := Function.update σ p' (some v)
          have hinj' : ∀ i j w, σ' i = some w → σ' j = some w → i = j := by
            intro i j w h1 h2
            by_cases hi : i = p' <;> by_cases hj : j = p'
            · rw [hi, hj]
            · subst hi; simp only [σ', Function.update_self, Option.some.injEq] at h1; subst h1
              simp only [σ', Function.update_of_ne hj] at h2
              exact False.elim ((Finset.mem_filter.mp hvav).2 j h2)
            · subst hj; simp only [σ', Function.update_self, Option.some.injEq] at h2; subst h2
              simp only [σ', Function.update_of_ne hi] at h1
              exact False.elim ((Finset.mem_filter.mp hvav).2 i h1)
            · simp only [σ', Function.update_of_ne hi] at h1
              simp only [σ', Function.update_of_ne hj] at h2
              exact hinj i j w h1 h2
          have hno0' : ∀ i, σ' i ≠ some ⟨0, hN⟩ := by
            intro i
            by_cases hi : i = p'
            · subst hi; simp [σ', hvne]
            · simp [σ', Function.update_of_ne hi, hno0 i]
          have hdom'_card : (Finset.univ.filter fun i : Fin N => (σ' i).isSome).card = r + 1 := by
            have hp'_not : p' ∉ domσ := by simp [domσ, hsp]
            have heq : (Finset.univ.filter fun i : Fin N => (σ' i).isSome) = insert p' domσ := by
              ext i; by_cases hi : i = p'
              · subst hi; simp [σ']
              · simp [σ', domσ, hi]
            rw [heq, Finset.card_insert_of_notMem hp'_not]
          have hsub : (target.filter fun π => π p' = v) ⊆
              Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
                (∀ i w, σ' i = some w → π i = w) ∧
                (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
                  (br v).queries (permMap hN π) := by
            intro π hπ
            obtain ⟨hπt, hπp⟩ := Finset.mem_filter.mp hπ
            obtain ⟨hext, hq⟩ := (Finset.mem_filter.mp hπt).2
            have hpm : permMap hN π p = v := by simp [permMap, hpN, p', hπp]
            simp only [PigeonDT.queries, Finset.mem_insert, hpm] at hq
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i w hiw => ?_, ?_⟩
            · by_cases hi : i = p'
              · subst hi; simp only [σ', Function.update_self, Option.some.injEq] at hiw
                rw [← hiw, hπp]
              · simp only [σ', Function.update_of_ne hi] at hiw; exact hext i w hiw
            · rcases hq with heq | hmem
              · exfalso
                have hval : (uniqueSol hN π).val = p.val := congrArg Fin.val heq
                have hu : uniqueSol hN π = p' := Fin.ext hval
                have h0 : π p' = ⟨0, hN⟩ := by rw [← hu]; simp [uniqueSol]
                exact hvne (hπp.symm.trans h0)
              · exact hmem
          have hih := ih v σ' hinj' hno0'
          rw [hdom'_card] at hih
          exact (Finset.card_le_card hsub).trans hih
        -- Sum over `avail.erase 0`!
        let dMax := Finset.univ.sup fun v : Fin N => (br v).depth
        have hdepth_eq : (PigeonDT.node p br).depth = dMax + 1 := by
          simp [PigeonDT.depth, dMax, add_comm]
        rw [hdepth_eq]
        have hsum_er :
            ∑ v ∈ avail.erase ⟨0, hN⟩, (target.filter fun π => π p' = v).card ≤
              dMax * (N - r - 1).factorial := by
          have her_card : (avail.erase ⟨0, hN⟩).card = N - r - 1 := by
            rw [Finset.card_erase_of_mem h0avail, havail_card]
          by_cases hrem : N - r - 1 = 0
          · have hempty : avail.erase ⟨0, hN⟩ = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hempty, Finset.sum_empty]; exact Nat.zero_le _
          · have hfac_eq : (N - r - 1) * (N - (r + 1) - 1).factorial = (N - r - 1).factorial := by
              have hsub1 : N - (r + 1) - 1 = (N - r - 1) - 1 := by omega
              rw [hsub1]
              exact Nat.mul_factorial_pred hrem
            calc ∑ v ∈ avail.erase ⟨0, hN⟩, (target.filter fun π => π p' = v).card
                ≤ ∑ v ∈ avail.erase ⟨0, hN⟩, (br v).depth * (N - (r + 1) - 1).factorial :=
                  Finset.sum_le_sum hterm_pos
              _ ≤ ∑ _v ∈ avail.erase ⟨0, hN⟩, dMax * (N - (r + 1) - 1).factorial :=
                  Finset.sum_le_sum fun v _ =>
                    Nat.mul_le_mul_right _ (Finset.le_sup (f :=
                      fun w => (br w).depth) (Finset.mem_univ v))
              _ = (N - r - 1) * (dMax * (N - (r + 1) - 1).factorial) := by
                  rw [Finset.sum_const, her_card, smul_eq_mul]
              _ = dMax * ((N - r - 1) * (N - (r + 1) - 1).factorial) := by ring
              _ = dMax * (N - r - 1).factorial := by rw [hfac_eq]
        calc (target.filter fun π => π p' = ⟨0, hN⟩).card +
              ∑ v ∈ avail.erase ⟨0, hN⟩, (target.filter fun π => π p' = v).card
            ≤ (N - r - 1).factorial + dMax * (N - r - 1).factorial :=
              Nat.add_le_add hterm0 hsum_er
          _ = (dMax + 1) * (N - r - 1).factorial := by ring
    · -- `p = ⟨N, _⟩`: `permMap hN π p = ⟨0, hN⟩` deterministically and `p ≠ uniqueSol π`!
      have hp_eq : p.val = N := by have := p.isLt; omega
      have hsub :
          (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
            (∀ i v, σ i = some v → π i = v) ∧
            (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
              (PigeonDT.node p br).queries (permMap hN π)) ⊆
          (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
            (∀ i v, σ i = some v → π i = v) ∧
            (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
              (br ⟨0, hN⟩).queries (permMap hN π)) := by
        intro π hπ
        obtain ⟨hext, hq⟩ := (Finset.mem_filter.mp hπ).2
        have hpm : permMap hN π p = ⟨0, hN⟩ := by simp [permMap, hpN]
        simp only [PigeonDT.queries, Finset.mem_insert, hpm] at hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext, ?_⟩
        rcases hq with heq | hmem
        · exfalso
          have hval : (uniqueSol hN π).val = p.val := congrArg Fin.val heq
          have := (uniqueSol hN π).isLt
          omega
        · exact hmem
      calc _ ≤ (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
                (∀ i v, σ i = some v → π i = v) ∧
                (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
                  (br ⟨0, hN⟩).queries (permMap hN π)).card := Finset.card_le_card hsub
        _ ≤ (br ⟨0, hN⟩).depth * (N - r - 1).factorial := ih ⟨0, hN⟩ σ hinj hno0
        _ ≤ (PigeonDT.node p br).depth * (N - r - 1).factorial :=
            Nat.mul_le_mul_right _ (by have := hbr_le ⟨0, hN⟩; omega)

/-! ### Non-witnessing solutions, Lemma `lem:claim1`, Lemma `lem:depth_0`, Lemma `lem:hit`,
and Theorem `thm:lb:compression` -/

/-- A pigeon `p : Fin M'` in `f(π)` is non-witnessing if `f p` does not query `uniqueSol hN π`. -/
@[expose] def IsNonWitPigeon {N M' N' : ℕ} (hN : 0 < N)
    (f : Fin M' → PigeonDT (N + 1) N (Fin N')) (π : Equiv.Perm (Fin N)) (p : Fin M') : Prop :=
  (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∉
    (f p).queries (permMap hN π)

/-- A `t`-collision `o : Finset (Fin M')` of `f(π)` is a non-witnessing solution
(`NonWit(π, o)`). -/
@[expose] def IsNonWitSol {N t M' N' : ℕ} (hN : 0 < N)
    (f : Fin M' → PigeonDT (N + 1) N (Fin N')) (π : Equiv.Perm (Fin N))
    (o : Finset (Fin M')) : Prop :=
  IsTCollision t (fun p => (f p).eval (permMap hN π)) o ∧ ∀ p ∈ o, IsNonWitPigeon hN f π p

/-- **Lemma `lem:claim1`** (`main.tex:1213`): if `M' ≥ (t - 1) * N' + cN` (`1 ≤ cN`, `1 ≤ t`) and
every `f p` has depth `≤ d`, then at most `(M' * d * (N - 1)!) / cN` permutations `π` fail to
admit a non-witnessing `t`-collision of `f(π)`. -/
theorem card_perm_no_nonWitSol_mul_le {N t M' N' cN d : ℕ} (hN : 0 < N) (ht : 1 ≤ t)
    (hM' : (t - 1) * N' + cN ≤ M')
    (f : Fin M' → PigeonDT (N + 1) N (Fin N')) (hf : ∀ p, (f p).depth ≤ d) :
    cN * Nat.card {π : Equiv.Perm (Fin N) //
      ¬ ∃ o : Finset (Fin M'), IsNonWitSol (t := t) hN f π o} ≤
      M' * d * (N - 1).factorial := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let bad := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
    ¬ ∃ o : Finset (Fin M'), IsNonWitSol (t := t) hN f π o
  -- On every `π ∈ bad`, at least `cN` pigeons `p : Fin M'` are witnessing!
  have hbad_wit : ∀ π ∈ bad,
      cN ≤ (Finset.univ.filter fun p : Fin M' => ¬ IsNonWitPigeon hN f π p).card := by
    intro π hπ
    have hno : ¬ ∃ o : Finset (Fin M'), IsNonWitSol (t := t) hN f π o :=
      (Finset.mem_filter.mp hπ).2
    by_contra hlt
    push Not at hlt
    let nonWits := Finset.univ.filter fun p : Fin M' => IsNonWitPigeon hN f π p
    let wits := Finset.univ.filter fun p : Fin M' => ¬ IsNonWitPigeon hN f π p
    have hwits_lt : wits.card < cN := hlt
    have hsplit : nonWits.card + wits.card = M' := by
      have hdisj : Disjoint nonWits wits := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : nonWits ∪ wits = Finset.univ := by
        ext p; simp [nonWits, wits, em]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hnw_gt : (Finset.univ : Finset (Fin N')).card * (t - 1) < nonWits.card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [Nat.mul_comm]
      omega
    obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun p => (f p).eval (permMap hN π)) (fun _ _ => Finset.mem_univ _) hnw_gt
    have hge : t ≤ (nonWits.filter fun p => (f p).eval (permMap hN π) = y).card := by omega
    obtain ⟨o, hosub, hocard⟩ := Finset.exists_subset_card_eq hge
    apply hno
    refine ⟨o, ⟨hocard, y, fun p hp => (Finset.mem_filter.mp (hosub hp)).2⟩, fun p hp => ?_⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hosub hp)).1).2
  -- Double-count `(π, p)` where `p` is witnessing for `π`!
  calc cN * bad.card = ∑ _π ∈ bad, cN := by simp [Nat.mul_comm]
    _ ≤ ∑ π ∈ bad, (Finset.univ.filter fun p : Fin M' => ¬ IsNonWitPigeon hN f π p).card :=
        Finset.sum_le_sum hbad_wit
    _ ≤ ∑ π : Equiv.Perm (Fin N),
          (Finset.univ.filter fun p : Fin M' => ¬ IsNonWitPigeon hN f π p).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ p : Fin M',
          (Finset.univ.filter fun π : Equiv.Perm (Fin N) => ¬ IsNonWitPigeon hN f π p).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _p : Fin M', d * (N - 1).factorial := Finset.sum_le_sum fun p _ => by
        have h1 := card_perm_queries_hit_le hN (f p)
        have h2 : (Finset.univ.filter fun π : Equiv.Perm (Fin N) => ¬ IsNonWitPigeon hN f π p) =
            Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
              (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
                (f p).queries (permMap hN π) := by
          ext π; simp [IsNonWitPigeon]
        rw [h2]
        exact h1.trans (Nat.mul_le_mul_right _ (hf p))
    _ = M' * d * (N - 1).factorial := by simp [Nat.mul_assoc]

/-- Truncate a `PigeonDT (N + 1) N (Finset (Fin (N + 1)))` of depth `≤ k + 1` to depth `≤ k`,
outputting `{i, N}` as soon as a query reveals `h(i) = 0` (`i < N`) or at the `k`-th queried
pigeon `p` (Lemma `lem:hit`, `main.tex:1300`). -/
def truncateHit {N : ℕ} (hN : 0 < N) :
    ℕ → PigeonDT (N + 1) N (Finset (Fin (N + 1))) → PigeonDT (N + 1) N (Finset (Fin (N + 1)))
  | _, .leaf S => .leaf S
  | 0, .node p _ => .leaf {p, ⟨N, Nat.lt_succ_self N⟩}
  | k + 1, .node p br =>
    .node p fun v =>
      if p.val < N ∧ v = ⟨0, hN⟩ then .leaf {p, ⟨N, Nat.lt_succ_self N⟩}
      else truncateHit hN k (br v)

theorem depth_truncateHit_le {N : ℕ} (hN : 0 < N) :
    ∀ (k : ℕ) (T : PigeonDT (N + 1) N (Finset (Fin (N + 1)))),
      (truncateHit hN k T).depth ≤ k := by
  intro k
  induction k with
  | zero =>
    intro T; cases T <;> simp [truncateHit, PigeonDT.depth]
  | succ k ih =>
    intro T
    cases T with
    | leaf _ => simp [truncateHit, PigeonDT.depth]
    | node p br =>
      simp only [truncateHit, PigeonDT.depth]
      have hsup : (Finset.univ.sup fun v : Fin N =>
          (if p.val < N ∧ v = ⟨0, hN⟩ then
            PigeonDT.leaf {p, ⟨N, Nat.lt_succ_self N⟩}
          else truncateHit hN k (br v)).depth) ≤ k := by
        refine Finset.sup_le fun v _ => ?_
        split_ifs
        · simp [PigeonDT.depth]
        · exact ih (br v)
      omega

/-- **Lemma `lem:hit`** (`main.tex:1300`): if `T` has depth `≤ k + 1` and `T` queries
`uniqueSol hN π` on `permMap hN π`, then `truncateHit hN k T` outputs `uniqueSolSet hN π`! -/
theorem eval_truncateHit_of_mem_queries {N : ℕ} (hN : 0 < N) :
    ∀ (k : ℕ) (T : PigeonDT (N + 1) N (Finset (Fin (N + 1)))),
      T.depth ≤ k + 1 →
      ∀ π : Equiv.Perm (Fin N),
        (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
          T.queries (permMap hN π) →
        (truncateHit hN k T).eval (permMap hN π) = uniqueSolSet hN π := by
  intro k
  induction k with
  | zero =>
    intro T hTd π hq
    cases T with
    | leaf _ => simp [PigeonDT.queries] at hq
    | node p br =>
      have hbr0 : ∀ v, (br v).depth = 0 := by
        intro v
        have h1 : (br v).depth ≤ Finset.univ.sup fun w => (br w).depth :=
          Finset.le_sup (f := fun w => (br w).depth) (Finset.mem_univ v)
        simp only [PigeonDT.depth] at hTd
        omega
      have hbr_emp : ((br (permMap hN π p)).queries (permMap hN π)) = ∅ := by
        have hc := (br (permMap hN π p)).card_queries_le_depth (permMap hN π)
        rw [hbr0] at hc
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      simp only [PigeonDT.queries, hbr_emp, Finset.mem_insert, Finset.notMem_empty, or_false] at hq
      rw [← hq]; rfl
  | succ k ih =>
    intro T hTd π hq
    cases T with
    | leaf _ => simp [PigeonDT.queries] at hq
    | node p br =>
      simp only [truncateHit, PigeonDT.eval]
      by_cases hp_eq : p = ⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩
      · subst hp_eq
        have hpm : permMap hN π ⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ =
            ⟨0, hN⟩ := by simp [permMap, uniqueSol]
        have hlt : (uniqueSol hN π).val < N := (uniqueSol hN π).isLt
        simp only [hpm, hlt, and_self, ↓reduceIte]; rfl
      · have hnot : ¬ (p.val < N ∧ permMap hN π p = ⟨0, hN⟩) := by
          rintro ⟨hlt, h0⟩
          apply hp_eq
          have hπp : π ⟨p.val, hlt⟩ = ⟨0, hN⟩ := by simpa [permMap, hlt] using h0
          have hu : (⟨p.val, hlt⟩ : Fin N) = uniqueSol hN π := by
            apply π.injective; rw [hπp]; simp [uniqueSol]
          exact Fin.ext (show p.val = (uniqueSol hN π).val from congrArg Fin.val hu)
        simp only [hnot, ↓reduceIte]
        simp only [PigeonDT.queries, Finset.mem_insert] at hq
        have hq' : (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
            (br (permMap hN π p)).queries (permMap hN π) := by
          rcases hq with h | h
          · exact False.elim (hp_eq h.symm)
          · exact h
        have hbr_d : (br (permMap hN π p)).depth ≤ k + 1 := by
          have h1 : (br (permMap hN π p)).depth ≤ Finset.univ.sup fun w => (br w).depth :=
            Finset.le_sup (f := fun w => (br w).depth) (Finset.mem_univ _)
          simp only [PigeonDT.depth] at hTd
          omega
        exact ih (br (permMap hN π p)) hbr_d π hq'

/-- Maximum number of permutations `π : Equiv.Perm (Fin N)` on which a depth-`≤ k` pigeon-query
decoder `g` succeeds on all non-witnessing `t`-collisions of `f(π)`. -/
@[expose] def NonWitSuccess {N t M' N' : ℕ} (hN : 0 < N)
    (f : Fin M' → PigeonDT (N + 1) N (Fin N'))
    (g : Finset (Fin M') → PigeonDT (N + 1) N (Finset (Fin (N + 1))))
    (π : Equiv.Perm (Fin N)) : Prop :=
  ∀ o : Finset (Fin M'), IsNonWitSol (t := t) hN f π o →
    (g o).eval (permMap hN π) = uniqueSolSet hN π

/-- Core induction bounding `#{π | NonWitSuccess hN f g π}` for every depth-`≤ k` decoder `g`
(combining Lemmas `lem:claim1`, `lem:depth_0`, `lemma:useless_h1h2`, `lem:hit`, and
`lemma:nothit_h1h2`). -/
theorem card_perm_nonWitSuccess_le {N t M' N' cN d : ℕ} (hN : 0 < N) (ht : 1 ≤ t)
    (hcN : 1 ≤ cN) (hM' : (t - 1) * N' + cN ≤ M')
    (f : Fin M' → PigeonDT (N + 1) N (Fin N')) (hf : ∀ p, (f p).depth ≤ d) :
    ∀ (k : ℕ) (g : Finset (Fin M') → PigeonDT (N + 1) N (Finset (Fin (N + 1)))),
      (∀ o, (g o).depth ≤ k) →
      (Nat.card {π : Equiv.Perm (Fin N) // NonWitSuccess (t := t) hN f g π} : ℝ) /
        (N.factorial : ℝ) ≤
        ((M' * d : ℕ) : ℝ) / ((cN * N : ℕ) : ℝ) +
          ((k + 1 : ℕ) : ℝ) * ((t * d + k + 1 : ℕ) : ℝ) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hfac_eq : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hN.ne').symm
  -- Helper: given a fixed `π` and a non-witnessing solution `o*` of `f(π)` such that `g o*`
  -- does NOT query `uniqueSol hN π`, at most `t * d + k + 1` choices of `j* : Fin N` make
  -- `NonWitSuccess (t := t) hN f g (swapSol hN π j*)` hold!
  have hsecond_dice : ∀ (k : ℕ) (g : Finset (Fin M') → PigeonDT (N + 1) N (Finset (Fin (N + 1))))
      (_hg : ∀ o, (g o).depth ≤ k) (π : Equiv.Perm (Fin N)) (oStar : Finset (Fin M')),
      IsNonWitSol (t := t) hN f π oStar →
      (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∉
        (g oStar).queries (permMap hN π) →
      (Finset.univ.filter fun jStar : Fin N =>
        NonWitSuccess (t := t) hN f g (swapSol hN π jStar)).card ≤ t * d + k + 1 := by
    intro k g hg π oStar hoStar hnotHitG
    let Q : Finset (Fin (N + 1)) :=
      (oStar.biUnion fun p => (f p).queries (permMap hN π)) ∪ (g oStar).queries (permMap hN π)
    have hQcard : Q.card ≤ t * d + k := by
      have h1 : (oStar.biUnion fun p => (f p).queries (permMap hN π)).card ≤ t * d := by
        calc (oStar.biUnion fun p => (f p).queries (permMap hN π)).card
            ≤ ∑ p ∈ oStar, ((f p).queries (permMap hN π)).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ oStar, d := Finset.sum_le_sum fun p _ =>
                ((f p).card_queries_le_depth _).trans (hf p)
          _ = oStar.card * d := by simp
          _ = t * d := by rw [hoStar.1.1]
      have h2 : ((g oStar).queries (permMap hN π)).card ≤ k :=
        ((g oStar).card_queries_le_depth _).trans (hg oStar)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    have huNotQ : (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N +
      1)) ∉ Q := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp h1
        exact hoStar.2 p hp hqp
      · exact hnotHitG h2
    -- Split `j*` into those in `Q` (at most `Q.card ≤ t * d + k`) and those outside `Q` (at most
    -- 1)!
    let goodJ := Finset.univ.filter fun jStar : Fin N =>
      NonWitSuccess (t := t) hN f g (swapSol hN π jStar)
    let inQ := goodJ.filter fun jStar : Fin N =>
      (⟨jStar.val, Nat.lt_succ_of_lt jStar.isLt⟩ : Fin (N + 1)) ∈ Q
    let outQ := goodJ.filter fun jStar : Fin N =>
      (⟨jStar.val, Nat.lt_succ_of_lt jStar.isLt⟩ : Fin (N + 1)) ∉ Q
    have hsplit : inQ.card + outQ.card = goodJ.card := by
      have hdisj : Disjoint inQ outQ := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : inQ ∪ outQ = goodJ := by
        ext j; simp only [inQ, outQ, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (em _).elim (fun hp => Or.inl ⟨h, hp⟩)
          (fun hp => Or.inr ⟨h, hp⟩)⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hinQ_le : inQ.card ≤ Q.card := by
      refine Finset.card_le_card_of_injOn
        (fun jStar : Fin N => (⟨jStar.val, Nat.lt_succ_of_lt jStar.isLt⟩ : Fin (N + 1)))
        (fun jStar hj => (Finset.mem_filter.mp hj).2)
        (fun a _ b _ heq => Fin.ext (congrArg (Fin.val (n := N + 1)) heq))
    have houtQ_le : outQ.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j₁ hj₁ j₂ hj₂
      have hproc : ∀ jStar ∈ outQ, (g oStar).eval (permMap hN π) =
          uniqueSolSet hN (swapSol hN π jStar) := by
        intro jStar hj
        have hsucc : NonWitSuccess (t := t) hN f g (swapSol hN π jStar) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hjNotQ : (⟨jStar.val, Nat.lt_succ_of_lt jStar.isLt⟩ : Fin (N + 1)) ∉ Q :=
          (Finset.mem_filter.mp hj).2
        -- Show `permMap hN (swapSol hN π jStar)` agrees with `permMap hN π` on all of `Q`!
        have hagreeQ : ∀ q ∈ Q, permMap hN (swapSol hN π jStar) q = permMap hN π q := by
          intro q hq
          apply permMap_swapSol_eq_of_ne hN π jStar q
          · intro heq; exact huNotQ ((Fin.ext heq.symm :
              (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) =
                q) ▸ hq)
          · intro heq; exact hjNotQ ((Fin.ext heq.symm :
              (⟨jStar.val, Nat.lt_succ_of_lt jStar.isLt⟩ : Fin (N + 1)) = q) ▸ hq)
        -- Therefore `oStar` is STILL a non-witnessing solution of `f (swapSol hN π jStar)`!
        have hoStar2 : IsNonWitSol (t := t) hN f (swapSol hN π jStar) oStar := by
          have heval_p : ∀ p ∈ oStar,
              (f p).eval (permMap hN π) = (f p).eval (permMap hN (swapSol hN π jStar)) ∧
              (f p).queries (permMap hN π) = (f p).queries (permMap hN (swapSol hN π jStar)) := by
            intro p hp
            exact (f p).eval_eq_of_eq_on_queries fun q hq =>
              (hagreeQ q (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩))).symm
          refine ⟨⟨hoStar.1.1, ?_⟩, fun p hp => ?_⟩
          · obtain ⟨y, hy⟩ := hoStar.1.2
            exact ⟨y, fun p hp => by dsimp only; rw [← (heval_p p hp).1]; exact hy p hp⟩
          · unfold IsNonWitPigeon
            have hu_eq :
                (⟨(uniqueSol hN (swapSol hN π jStar)).val,
                  Nat.lt_succ_of_lt (uniqueSol hN (swapSol hN π jStar)).isLt⟩ : Fin (N + 1)) =
                ⟨jStar.val, Nat.lt_succ_of_lt jStar.isLt⟩ :=
              Fin.ext (congrArg (Fin.val (n := N)) (uniqueSol_swapSol hN π jStar))
            rw [hu_eq, ← (heval_p p hp).2]
            intro hmem
            exact hjNotQ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hmem⟩))
        have hg_eq : (g oStar).eval (permMap hN π) =
            (g oStar).eval (permMap hN (swapSol hN π jStar)) :=
          ((g oStar).eval_eq_of_eq_on_queries fun q hq =>
            (hagreeQ q (Finset.mem_union_right _ hq)).symm).1
        rw [hg_eq]
        exact hsucc oStar hoStar2
      have e1 := hproc j₁ hj₁
      have e2 := hproc j₂ hj₂
      have heq_sets : uniqueSolSet hN (swapSol hN π j₁) = uniqueSolSet hN (swapSol hN π j₂) :=
        e1.symm.trans e2
      have hset_eq : ∀ j : Fin N,
          uniqueSolSet hN (swapSol hN π j) =
            {⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ⟨N, Nat.lt_succ_self N⟩} := fun j => by
        unfold uniqueSolSet
        congr 1
        exact Fin.ext (congrArg (Fin.val (n := N)) (uniqueSol_swapSol hN π j))
      rw [hset_eq j₁, hset_eq j₂] at heq_sets
      have hmem1 : (⟨j₁.val, Nat.lt_succ_of_lt j₁.isLt⟩ : Fin (N + 1)) ∈
          ({⟨j₂.val, Nat.lt_succ_of_lt j₂.isLt⟩, ⟨N, Nat.lt_succ_self N⟩} : Finset (Fin (N + 1))) :=
        heq_sets ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h | h
      · exact Fin.ext (congrArg (Fin.val (n := N + 1)) h)
      · exfalso
        have hval : j₁.val = N := congrArg Fin.val h
        have := j₁.isLt; omega
    change goodJ.card ≤ t * d + k + 1
    omega
  -- Shared second-dice averaging step: given `E : Finset (Perm (Fin N))` and a bound `B` on
  -- `j*`-successes outside `E`, deduce `P[NonWitSuccess] ≤ |E|/N! + B/N`.
  have havg_step : ∀ (g : Finset (Fin M') → PigeonDT (N + 1) N (Finset (Fin (N + 1))))
      (E : Finset (Equiv.Perm (Fin N))) (B : ℕ),
      (∀ π, π ∉ E → (Finset.univ.filter fun jStar : Fin N =>
        NonWitSuccess (t := t) hN f g (swapSol hN π jStar)).card ≤ B) →
      ((Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
        NonWitSuccess (t := t) hN f g π).card : ℝ) / (N.factorial : ℝ) ≤
        (E.card : ℝ) / (N.factorial : ℝ) + (B : ℝ) / (N : ℝ) := by
    intro g E B hB
    have hsum_id :
        ((Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
          NonWitSuccess (t := t) hN f g π).card : ℝ) * (N : ℝ) =
        ∑ π : Equiv.Perm (Fin N), ((Finset.univ.filter fun jStar : Fin N =>
          NonWitSuccess (t := t) hN f g (swapSol hN π jStar)).card : ℝ) := by
      have h1 := sum_swapSol hN (fun σ => if NonWitSuccess (t := t) hN f g σ then (1 : ℝ) else 0)
      have hL : ∑ π : Equiv.Perm (Fin N), ∑ jStar : Fin N,
          (if NonWitSuccess (t := t) hN f g (swapSol hN π jStar) then (1 : ℝ) else 0) =
          ∑ π : Equiv.Perm (Fin N), ((Finset.univ.filter fun jStar : Fin N =>
            NonWitSuccess (t := t) hN f g (swapSol hN π jStar)).card : ℝ) :=
        Finset.sum_congr rfl fun π _ => by simp [Finset.sum_boole]
      have hR : (N : ℝ) * ∑ σ : Equiv.Perm (Fin N),
          (if NonWitSuccess (t := t) hN f g σ then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
            NonWitSuccess (t := t) hN f g π).card : ℝ) * (N : ℝ) := by
        simp [Finset.sum_boole, mul_comm]
      rw [← hL, h1, hR]
    have hsum_le :
        ((Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
          NonWitSuccess (t := t) hN f g π).card : ℝ) * (N : ℝ) ≤
        (E.card : ℝ) * (N : ℝ) + (N.factorial : ℝ) * (B : ℝ) := by
      rw [hsum_id]
      calc ∑ π : Equiv.Perm (Fin N), ((Finset.univ.filter fun jStar : Fin N =>
              NonWitSuccess (t := t) hN f g (swapSol hN π jStar)).card : ℝ)
          ≤ ∑ π : Equiv.Perm (Fin N), (if π ∈ E then (N : ℝ) else (B : ℝ)) :=
            Finset.sum_le_sum fun π _ => by
              by_cases hπ : π ∈ E
              · simp only [hπ, ↓reduceIte]
                exact_mod_cast (Finset.card_le_univ _).trans (by simp)
              · simp only [hπ, ↓reduceIte]; exact_mod_cast hB π hπ
        _ ≤ ∑ π : Equiv.Perm (Fin N), ((if π ∈ E then (N : ℝ) else 0) + (B : ℝ)) :=
            Finset.sum_le_sum fun π _ => by
              split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) B]
        _ = (E.card : ℝ) * (N : ℝ) + (N.factorial : ℝ) * (B : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.sum_const,
              Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ((Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
        NonWitSuccess (t := t) hN f g π).card : ℝ) ≤
        (E.card : ℝ) + (N.factorial : ℝ) * ((B : ℝ) / (N : ℝ)) := by
      have := (le_div_iff₀ hNpos).mpr hsum_le
      calc _ ≤ ((E.card : ℝ) * (N : ℝ) + (N.factorial : ℝ) * (B : ℝ)) / (N : ℝ) := this
        _ = (E.card : ℝ) + (N.factorial : ℝ) * ((B : ℝ) / (N : ℝ)) := by field_simp [hNpos.ne']
    calc _ ≤ ((E.card : ℝ) + (N.factorial : ℝ) * ((B : ℝ) / (N : ℝ))) / (N.factorial : ℝ) :=
          div_le_div_of_nonneg_right h1 hfac_pos.le
      _ = (E.card : ℝ) / (N.factorial : ℝ) + (B : ℝ) / (N : ℝ) := by field_simp [hfac_pos.ne']
  -- Now prove the main bound by induction on `k`!
  intro k
  induction k with
  | zero =>
    intro g hg
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let noNW := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
      ¬ ∃ o : Finset (Fin M'), IsNonWitSol (t := t) hN f π o
    have hdiv := havg_step g noNW (t * d + 0 + 1) fun π hπ => by
      have hex : ∃ o : Finset (Fin M'), IsNonWitSol (t := t) hN f π o := by
        by_contra hno; exact hπ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
      obtain ⟨oStar, hoStar⟩ := hex
      have hnotG : (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∉
          (g oStar).queries (permMap hN π) := by
        have hc := ((g oStar).card_queries_le_depth (permMap hN π)).trans (hg oStar)
        rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)]; simp
      exact hsecond_dice 0 g hg π oStar hoStar hnotG
    have hclaim1 : (noNW.card : ℝ) / (N.factorial : ℝ) ≤
        ((M' * d : ℕ) : ℝ) / ((cN * N : ℕ) : ℝ) := by
      have hcN_pos : (0 : ℝ) < (cN : ℝ) := by exact_mod_cast hcN
      have h1 : (cN : ℝ) * (noNW.card : ℝ) ≤ ((M' * d : ℕ) : ℝ) * ((N - 1).factorial : ℝ) := by
        have hraw := card_perm_no_nonWitSol_mul_le hN ht hM' f hf
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hraw
        exact_mod_cast hraw
      rw [div_le_div_iff₀ hfac_pos (by exact_mod_cast Nat.mul_pos hcN hN), hfac_eq, Nat.cast_mul]
      have hfac1_nonneg : (0 : ℝ) ≤ ((N - 1).factorial : ℝ) := by positivity
      nlinarith
    have hzero : ((0 + 1 : ℕ) : ℝ) * ((t * d + 0 + 1 : ℕ) : ℝ) / (N : ℝ) =
        ((t * d + 0 + 1 : ℕ) : ℝ) / (N : ℝ) := by norm_num
    rw [hzero]; linarith
  | succ k ih =>
    intro g hg
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let g' : Finset (Fin M') → PigeonDT (N + 1) N (Finset (Fin (N + 1))) :=
      fun o => truncateHit hN k (g o)
    have hih := ih g' (fun o => depth_truncateHit_le hN k (g o))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hih
    let allHit := Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
      ∀ o : Finset (Fin M'), IsNonWitSol (t := t) hN f π o →
        (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∈
          (g o).queries (permMap hN π)
    have hallHit_sub : allHit ⊆
        Finset.univ.filter fun π : Equiv.Perm (Fin N) => NonWitSuccess (t := t) hN f g' π := by
      intro π hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun o ho => ?_⟩
      exact eval_truncateHit_of_mem_queries hN k (g o) (hg o) π
        ((Finset.mem_filter.mp hπ).2 o ho)
    have hdiv := havg_step g allHit (t * d + (k + 1) + 1) fun π hπ => by
      have hex : ∃ oStar : Finset (Fin M'), IsNonWitSol (t := t) hN f π oStar ∧
          (⟨(uniqueSol hN π).val, Nat.lt_succ_of_lt (uniqueSol hN π).isLt⟩ : Fin (N + 1)) ∉
            (g oStar).queries (permMap hN π) := by
        by_contra hno; push Not at hno
        exact hπ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
      obtain ⟨oStar, hoStar, hnotG⟩ := hex
      exact hsecond_dice (k + 1) g hg π oStar hoStar hnotG
    have hallHit_le : (allHit.card : ℝ) / (N.factorial : ℝ) ≤
        ((M' * d : ℕ) : ℝ) / ((cN * N : ℕ) : ℝ) +
          ((k + 1 : ℕ) : ℝ) * ((t * d + k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      (div_le_div_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hallHit_sub) hfac_pos.le).trans hih
    have hmono_k : ((k + 1 : ℕ) : ℝ) * ((t * d + k + 1 : ℕ) : ℝ) / (N : ℝ) +
        ((t * d + (k + 1) + 1 : ℕ) : ℝ) / (N : ℝ) ≤
        ((k + 1 + 1 : ℕ) : ℝ) * ((t * d + (k + 1) + 1 : ℕ) : ℝ) / (N : ℝ) := by
      have h1 : ((t * d + k + 1 : ℕ) : ℝ) ≤ ((t * d + (k + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show t * d + k + 1 ≤ t * d + (k + 1) + 1 by omega)
      have h2 : ((k + 1 : ℕ) : ℝ) * ((t * d + k + 1 : ℕ) : ℝ) + ((t * d + (k + 1) + 1 : ℕ) : ℝ) ≤
          ((k + 1 + 1 : ℕ) : ℝ) * ((t * d + (k + 1) + 1 : ℕ) : ℝ) := by
        have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]; nlinarith
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 hNpos.le
    linarith

/-- **Theorem `thm:lb:compression`** (`main.tex:1176`, quantitative form):
no randomized depth-`d_bin` decision-tree reduction exists from `2-Pigeon^{N+1}_N` to
`t-Pigeon^{M'}_{N'}` with `M' ≥ (t - 1) * N' + cN` whenever
`M' * d / (cN * N) + (d + 1) * (t * d + d + 1) / N < 1 / 2` (where `d = d_bin * bitWidth N'`). -/
theorem no_randDTReduction_pigeon_to_weak {N t M' N' cN d_bin : ℕ}
    (hN : 0 < N) (hN' : 0 < N') (ht : 1 ≤ t) (hcN : 1 ≤ cN)
    (hM' : (t - 1) * N' + cN ≤ M')
    (hsmall :
      let d := d_bin * bitWidth N'
      ((M' * d : ℕ) : ℝ) / ((cN * N : ℕ) : ℝ) +
        ((d + 1 : ℕ) : ℝ) * ((t * d + d + 1 : ℕ) : ℝ) / (N : ℝ) < 1 / 2) :
    IsEmpty (RandDTReduction (pigeonRel 2 (N + 1) N hN) (pigeonRel t M' N' hN') d_bin) := by
  classical
  refine ⟨fun rred => ?_⟩
  let _instSeedF : Fintype rred.Seed := rred.seedFintype
  let _instSeedD : DecidableEq rred.Seed := rred.seedDecEq
  let d := d_bin * bitWidth N'
  -- By Yao's minimax, some seed `s₀ : rred.Seed` succeeds on at least `N! / 2` permutations!
  let okSeed (s : rred.Seed) (π : Equiv.Perm (Fin N)) : Prop :=
    ∀ o : Finset (Fin M'),
      pigeonRel t M' N' hN' (fun j => (rred.f s j).eval (encodeMap (permMap hN π))) o →
      pigeonRel 2 (N + 1) N hN (encodeMap (permMap hN π))
        ((rred.g s o).eval (encodeMap (permMap hN π)))
  have havg : (1 / 2 : ℝ) * (N.factorial : ℝ) ≤
      ∑ s : rred.Seed, rred.dist s *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin N) => okSeed s π).card : ℝ) := by
    calc (1 / 2 : ℝ) * (N.factorial : ℝ)
        = ∑ _π : Equiv.Perm (Fin N), (1 / 2 : ℝ) := by
          simp [Fintype.card_perm, Fintype.card_fin, mul_comm]
      _ ≤ ∑ π : Equiv.Perm (Fin N),
            ∑ s : rred.Seed, if okSeed s π then rred.dist s else 0 :=
          Finset.sum_le_sum fun π _ => by
            obtain ⟨S, hSok, hSsum⟩ := rred.sound_prob (encodeMap (permMap hN π))
            calc (1 / 2 : ℝ) ≤ ∑ s ∈ S, rred.dist s := hSsum
              _ = ∑ s ∈ S, if okSeed s π then rred.dist s else 0 :=
                  Finset.sum_congr rfl fun s hs => by
                    have h : okSeed s π := hSok s hs
                    simp only [h, ↓reduceIte]
              _ ≤ ∑ s : rred.Seed, if okSeed s π then rred.dist s else 0 :=
                  Finset.sum_le_univ_sum_of_nonneg fun s => by
                    split_ifs
                    · exact rred.dist_nonneg s
                    · exact le_rfl
      _ = ∑ s : rred.Seed,
            ∑ π : Equiv.Perm (Fin N), if okSeed s π then rred.dist s else 0 := Finset.sum_comm
      _ = ∑ s : rred.Seed, rred.dist s *
            ((Finset.univ.filter fun π : Equiv.Perm (Fin N) => okSeed s π).card : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hex_seed : ∃ s₀ : rred.Seed,
      (1 / 2 : ℝ) * (N.factorial : ℝ) ≤
        ((Finset.univ.filter fun π : Equiv.Perm (Fin N) => okSeed s₀ π).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ s : rred.Seed, rred.dist s *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin N) => okSeed s π).card : ℝ) <
        ∑ s : rred.Seed, rred.dist s * ((1 / 2 : ℝ) * (N.factorial : ℝ)) := by
      have hex_pos : ∃ s : rred.Seed, 0 < rred.dist s := by
        by_contra hall0
        push Not at hall0
        have hzero : ∑ s : rred.Seed, rred.dist s = 0 :=
          Finset.sum_eq_zero fun s _ => le_antisymm (hall0 s) (rred.dist_nonneg s)
        linarith [rred.dist_sum]
      obtain ⟨s₁, hs₁⟩ := hex_pos
      exact Finset.sum_lt_sum
        (fun s _ => mul_le_mul_of_nonneg_left (hno s).le (rred.dist_nonneg s))
        ⟨s₁, Finset.mem_univ s₁, mul_lt_mul_of_pos_left (hno s₁) hs₁⟩
    rw [← Finset.sum_mul, rred.dist_sum, one_mul] at hlt
    linarith
  obtain ⟨s₀, hs₀⟩ := hex_seed
  -- Convert `(rred.f s₀, rred.g s₀)` into pigeon-query trees of depth `≤ d`!
  let fP : Fin M' → PigeonDT (N + 1) N (Fin N') :=
    fun p => PigeonDT.ofBinary (dtBind (rred.f s₀) (queryPigeonTree hN' p))
  let gP : Finset (Fin M') → PigeonDT (N + 1) N (Finset (Fin (N + 1))) :=
    fun o => PigeonDT.ofBinary (rred.g s₀ o)
  have hfP : ∀ p, (fP p).depth ≤ d := fun p => by
    calc (fP p).depth ≤ (dtBind (rred.f s₀) (queryPigeonTree hN' p)).depth :=
          PigeonDT.depth_ofBinary_le _
      _ ≤ d_bin * (queryPigeonTree hN' p).depth := depth_dtBind_le _ (rred.depth_f s₀) _
      _ = d := by rw [depth_queryPigeonTree]
  have hgP : ∀ o, (gP o).depth ≤ d := fun o =>
    (PigeonDT.depth_ofBinary_le _).trans ((rred.depth_g s₀ o).trans
      (Nat.le_mul_of_pos_right d_bin (one_le_bitWidth N')))
  have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin N) => okSeed s₀ π) ⊆
      Finset.univ.filter fun π : Equiv.Perm (Fin N) => NonWitSuccess (t := t) hN fP gP π := by
    intro π hπ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun o ho => ?_⟩
    have hok := (Finset.mem_filter.mp hπ).2 o
    have hfeq : decodeMap hN' (fun j => (rred.f s₀ j).eval (encodeMap (permMap hN π))) =
        fun p => (fP p).eval (permMap hN π) := by
      funext p
      rw [PigeonDT.eval_ofBinary, eval_dtBind, eval_queryPigeonTree]
    have hres := hok (by rw [pigeonRel_iff, hfeq]; exact ho.1)
    rw [pigeonRel_iff, decodeMap_encodeMap, ← PigeonDT.eval_ofBinary] at hres
    exact (isTCollision_permMap_iff hN π _).mp hres
  have hbound := card_perm_nonWitSuccess_le hN ht hcN hM' fP hfP d gP hgP
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbound
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hge_half : (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun π : Equiv.Perm (Fin N) => NonWitSuccess (t :=
        t) hN fP gP π).card : ℝ) /
        (N.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    exact hs₀.trans (by exact_mod_cast Finset.card_le_card hsub)
  linarith

/-- **Corollary** (`main.tex:1178`): `PPP^{dt} ⊈ n-PWPP^{dt}` (even against randomized reductions;
stated here in particular for deterministic `PolyLogRed`,
  giving `tightPigeonFamily 2 ∉ n-PWPP^{dt}`). -/
theorem not_mem_nPWPPdt_tightPigeonTwo :
    tightPigeonFamily (fun _ => 2) (fun _ => le_rfl) ∉
      tPWPPdt (fun n => max 2 n) (fun _ => le_max_left 2 _) := by
  rintro ⟨c, hc, K, deg, hK⟩
  have hlog16 : ∀ n ≥ 1,
      logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n) ≤ 16 * n := by
    intro n hn
    have hup := logSize_tightPigeon_le (t := fun _ => 2) (C := 2) (c := 0) (fun _ => by simp) n
    calc logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n)
        ≤ (2 + 2) * (n + 1) ^ (0 + 1) + (2 + 6) := hup
      _ ≤ 16 * n := by ring_nf; omega
  let P := K * 16 ^ deg + K + 1
  have hmd : ∀ n ≥ 1,
      K * (logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n)) ^ deg + K ≤
        P * n ^ deg := by
    intro n hn
    have h1 := Nat.pow_le_pow_left (hlog16 n hn) deg
    rw [Nat.mul_pow] at h1
    have hn1 : 1 ≤ n ^ deg := one_le_pow₀ hn
    dsimp only [P]; nlinarith
  -- Choose `n` large enough that `2 * ((P + 2) * (P + 2) * n^(2*deg) + ... ) < 2 ^ n`!
  let A : ℕ := 16 * (P + c + 2) ^ 5
  let e : ℕ := 5 * deg
  obtain ⟨n₀, hn₀⟩ := exists_poly_le_two_pow_div_two A e
  let n := max n₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hnn0 : n₀ ≤ n := le_max_left _ _
  obtain ⟨m, hmlen, red, hred⟩ := hK n
  -- `m ≤ logSize ((weakPigeonFamily ...).inputLen m) ≤ P * n ^ deg`.
  have hm_le : m ≤ P * n ^ deg := by
    have hlm : m ≤
      logSize ((weakPigeonFamily (fun m => max 2 m) (fun _ => le_max_left 2 _) c hc).inputLen m)
        := by
      rw [weakPigeonFamily_inputLen, logSize_eq_clog]
      have hpos : 1 ≤ max 2 m - 1 + c := by omega
      have hbw := one_le_bitWidth (2 ^ m)
      have h1 : 2 ^ m ≤ ((max 2 m - 1 + c) * 2 ^ m) * bitWidth (2 ^ m) + 2 := by
        calc 2 ^ m = 1 * 2 ^ m * 1 := by ring
          _ ≤ (max 2 m - 1 + c) * 2 ^ m * bitWidth (2 ^ m) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hpos) hbw
          _ ≤ _ + 2 := Nat.le_add_right _ _
      exact (Nat.clog_pow 2 m (by omega)).symm.le.trans (Nat.clog_mono_right 2 h1)
    exact hlm.trans (hmlen.trans (hmd n hn1))
  let d_bin := K * (logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n)) ^ deg +
    K
  have hd_le : d_bin ≤ P * n ^ deg := hmd n hn1
  -- Cast `(2 - 1) * 2 ^ n + 1` to `2 ^ n + 1` and wrap `red` into a 1-point `RandDTReduction`!
  have hcast : ∀ {M₁ M₂ : ℕ} (_hEq : M₁ = M₂)
      (r : DTReduction (pigeonRel 2 M₁ (2 ^ n) (Nat.two_pow_pos n))
        (pigeonRel (max 2 m) ((max 2 m - 1 + c) * 2 ^ m) (2 ^ m) (Nat.two_pow_pos m))),
      r.IsDepthBounded d_bin →
      ∃ r' : DTReduction (pigeonRel 2 M₂ (2 ^ n) (Nat.two_pow_pos n))
        (pigeonRel (max 2 m) ((max 2 m - 1 + c) * 2 ^ m) (2 ^ m) (Nat.two_pow_pos m)),
        r'.IsDepthBounded d_bin := by
    rintro M _ rfl r hr; exact ⟨r, hr⟩
  obtain ⟨red', hred'⟩ := hcast (show (2 - 1) * 2 ^ n + 1 = 2 ^ n + 1 by omega) red hred
  let rred : RandDTReduction
      (pigeonRel 2 (2 ^ n + 1) (2 ^ n) (Nat.two_pow_pos n))
      (pigeonRel (max 2 m) ((max 2 m - 1 + c) * 2 ^ m) (2 ^ m) (Nat.two_pow_pos m))
      d_bin :=
    { Seed := Unit
      dist := fun _ => 1
      dist_nonneg := fun _ => zero_le_one
      dist_sum := by simp
      f := fun _ => red'.f
      g := fun _ => red'.g
      depth_f := fun _ => hred'.1
      depth_g := fun _ => hred'.2
      sound_prob := fun x =>
        ⟨Finset.univ, fun _ _ => red'.correct x, by simp; norm_num⟩ }
  -- Apply `no_randDTReduction_pigeon_to_weak` with `cN = c * 2 ^ m`!
  have hM'_eq : (max 2 m - 1) * 2 ^ m + c * 2 ^ m ≤ (max 2 m - 1 + c) * 2 ^ m := by
    have : (max 2 m - 1 + c) * 2 ^ m = (max 2 m - 1) * 2 ^ m + c * 2 ^ m := by ring
    omega
  have hcN_pos : 1 ≤ c * 2 ^ m := Nat.mul_pos hc (Nat.two_pow_pos m)
  apply (no_randDTReduction_pigeon_to_weak (N := 2 ^ n) (t := max 2 m)
    (M' := (max 2 m - 1 + c) * 2 ^ m) (N' := 2 ^ m) (cN := c * 2 ^ m) (d_bin := d_bin)
    (Nat.two_pow_pos n) (Nat.two_pow_pos m) (by omega) hcN_pos hM'_eq ?_).false rred
  -- Show the quantitative sum is `< 1 / 2`!
  dsimp only
  set d := d_bin * bitWidth (2 ^ m)
  have hnd1 : 1 ≤ n ^ deg := one_le_pow₀ hn1
  have hbw : bitWidth (2 ^ m) ≤ (P + 1) * n ^ deg := by
    rw [bitWidth_two_pow]
    exact max_le (by calc 1 ≤ 1 * n ^ deg := by simpa using hnd1
      _ ≤ (P + 1) * n ^ deg := Nat.mul_le_mul_right _ (by omega))
      (hm_le.trans (Nat.mul_le_mul_right _ (by omega)))
  have hd_bound : d ≤ (P + 1) ^ 2 * n ^ (2 * deg) := by
    calc d = d_bin * bitWidth (2 ^ m) := rfl
      _ ≤ (P * n ^ deg) * ((P + 1) * n ^ deg) := Nat.mul_le_mul hd_le hbw
      _ ≤ ((P + 1) * n ^ deg) * ((P + 1) * n ^ deg) := by nlinarith
      _ = (P + 1) ^ 2 * n ^ (2 * deg) := by rw [show 2 * deg = deg + deg by ring, pow_add]; ring
  have ht_bound : max 2 m ≤ (P + 2) * n ^ deg :=
    max_le (by calc 2 ≤ 2 * n ^ deg := by nlinarith
      _ ≤ (P + 2) * n ^ deg := by nlinarith)
      (hm_le.trans (Nat.mul_le_mul_right _ (by omega)))
  have hratio_M : (((max 2 m - 1 + c) * 2 ^ m * d : ℕ) : ℝ) /
      ((c * 2 ^ m * 2 ^ n : ℕ) : ℝ) ≤
      (((max 2 m + c) * d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hc_ge : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    push_cast
    rw [div_le_div_iff₀ (by positivity) h2n_pos]
    have hle1 : ((max 2 m - 1 : ℕ) : ℝ) + (c : ℝ) ≤ (max 2 m : ℝ) + (c : ℝ) := by
      have : max 2 m - 1 ≤ max 2 m := Nat.sub_le _ _
      have : ((max 2 m - 1 : ℕ) : ℝ) ≤ (max 2 m : ℝ) := by exact_mod_cast this
      linarith
    have hnonneg : (0 : ℝ) ≤ ((max 2 m : ℝ) + (c : ℝ)) * (d : ℝ) := by positivity
    have hle2 : (((max 2 m - 1 : ℕ) : ℝ) + (c : ℝ)) * (d : ℝ) ≤
        ((max 2 m : ℝ) + (c : ℝ)) * (d : ℝ) * (c : ℝ) := by
      calc (((max 2 m - 1 : ℕ) : ℝ) + (c : ℝ)) * (d : ℝ)
          ≤ ((max 2 m : ℝ) + (c : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = ((max 2 m : ℝ) + (c : ℝ)) * (d : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((max 2 m : ℝ) + (c : ℝ)) * (d : ℝ) * (c : ℝ) :=
            mul_le_mul_of_nonneg_left hc_ge hnonneg
    have hmul := mul_le_mul_of_nonneg_right hle2 (mul_nonneg h2m_pos.le h2n_pos.le)
    linarith
  -- Bound the combined numerator `(max 2 m + c) * d + (d + 1) * (max 2 m * d + d + 1)` by `A * n ^
  -- e`!
  have hnum_le : (max 2 m + c) * d + (d + 1) * (max 2 m * d + d + 1) < 2 ^ n / 2 := by
    have hbig := hn₀ n hnn0
    have h1 : max 2 m + c ≤ (P + c + 2) * n ^ deg := by
      calc max 2 m + c ≤ (P + 2) * n ^ deg + c * n ^ deg :=
            Nat.add_le_add ht_bound (Nat.le_mul_of_pos_right c hnd1)
        _ = (P + c + 2) * n ^ deg := by ring
    have hd_le2 : d ≤ (P + c + 2) ^ 2 * n ^ (2 * deg) :=
      hd_bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
    have h2 : d + 1 ≤ 2 * (P + c + 2) ^ 2 * n ^ (2 * deg) := by
      have h1le : 1 ≤ (P + c + 2) ^ 2 * n ^ (2 * deg) :=
        Nat.mul_pos (by positivity) (one_le_pow₀ hn1)
      linarith [hd_le2, h1le]
    have h3 : max 2 m * d + d + 1 ≤ 3 * (P + c + 2) ^ 3 * n ^ (3 * deg) := by
      have hne3 : 1 ≤ n ^ (3 * deg) := one_le_pow₀ hn1
      have htd : max 2 m * d ≤ ((P + c + 2) * n ^ deg) * ((P + c + 2) ^ 2 * n ^ (2 * deg)) :=
        Nat.mul_le_mul (ht_bound.trans (Nat.mul_le_mul_right _ (by omega))) hd_le2
      have htd' : max 2 m * d ≤ (P + c + 2) ^ 3 * n ^ (3 * deg) := by
        calc max 2 m * d ≤ ((P + c + 2) * n ^ deg) * ((P + c + 2) ^ 2 * n ^ (2 * deg)) := htd
          _ = (P + c + 2) ^ 3 * (n ^ deg * n ^ (2 * deg)) := by ring
          _ = (P + c + 2) ^ 3 * n ^ (3 * deg) := by
              rw [← pow_add, show deg + 2 * deg = 3 * deg by ring]
      have hd_le3 : d ≤ (P + c + 2) ^ 3 * n ^ (3 * deg) := by
        have hP1 : (P + 1) ^ 2 ≤ (P + c + 2) ^ 3 := by
          calc (P + 1) ^ 2 ≤ (P + c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ ≤ (P + c + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have hn23 : n ^ (2 * deg) ≤ n ^ (3 * deg) := Nat.pow_le_pow_right hn1 (by omega)
        exact hd_bound.trans (Nat.mul_le_mul hP1 hn23)
      have h1le : 1 ≤ (P + c + 2) ^ 3 * n ^ (3 * deg) := Nat.mul_pos (by positivity) hne3
      linarith [htd', hd_le3, h1le]
    have hprod1 : (max 2 m + c) * d ≤ (P + c + 2) ^ 5 * n ^ e := by
      have hP1 : (P + 1) ^ 2 ≤ (P + c + 2) ^ 4 := by
        calc (P + 1) ^ 2 ≤ (P + c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (P + c + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hn35 : n ^ (3 * deg) ≤ n ^ (5 * deg) := Nat.pow_le_pow_right hn1 (by omega)
      calc (max 2 m + c) * d ≤ ((P + c + 2) * n ^ deg) * ((P + c + 2) ^ 4 * n ^ (2 * deg)) :=
            Nat.mul_le_mul h1 (hd_bound.trans (Nat.mul_le_mul_right _ hP1))
        _ = (P + c + 2) ^ 5 * (n ^ deg * n ^ (2 * deg)) := by ring
        _ = (P + c + 2) ^ 5 * n ^ (3 * deg) := by
            rw [← pow_add, show deg + 2 * deg = 3 * deg by ring]
        _ ≤ (P + c + 2) ^ 5 * n ^ e := Nat.mul_le_mul_left _ hn35
    have hprod2 : (d + 1) * (max 2 m * d + d + 1) ≤ 6 * (P + c + 2) ^ 5 * n ^ e := by
      calc (d + 1) * (max 2 m * d + d + 1)
          ≤ (2 * (P + c + 2) ^ 2 * n ^ (2 * deg)) * (3 * (P + c + 2) ^ 3 * n ^ (3 * deg)) :=
            Nat.mul_le_mul h2 h3
        _ = 6 * (P + c + 2) ^ 5 * (n ^ (2 * deg) * n ^ (3 * deg)) := by ring
        _ = 6 * (P + c + 2) ^ 5 * n ^ e := by
            rw [← pow_add]; dsimp [e]; congr 2; ring
    have hP5 : 0 < (P + c + 2) ^ 5 := by positivity
    have hXpos : 0 < (P + c + 2) ^ 5 * n ^ e := Nat.mul_pos hP5 (one_le_pow₀ hn1)
    have hsum7 : (max 2 m + c) * d + (d + 1) * (max 2 m * d + d + 1) < A * n ^ e + A := by
      set X := (P + c + 2) ^ 5 * n ^ e
      have h7 : (max 2 m + c) * d + (d + 1) * (max 2 m * d + d + 1) ≤ 7 * X := by
        calc (max 2 m + c) * d + (d + 1) * (max 2 m * d + d + 1)
            ≤ X + 6 * X := Nat.add_le_add hprod1 (by simpa [X, mul_assoc] using hprod2)
          _ = 7 * X := by ring
      have h16 : A * n ^ e = 16 * X := by dsimp [A, X]; ring
      rw [h16]
      omega
    exact lt_of_lt_of_le hsum7 hbig
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos n
  have hnum_real : (((max 2 m + c) * d : ℕ) : ℝ) +
      ((d + 1 : ℕ) : ℝ) * ((max 2 m * d + d + 1 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) / 2 := by
    have hnat : 2 * ((max 2 m + c) * d + (d + 1) * (max 2 m * d + d + 1)) < 2 ^ n := by omega
    have hcast : (2 : ℝ) * ((((max 2 m + c) * d : ℕ) : ℝ) +
        ((d + 1 : ℕ) : ℝ) * ((max 2 m * d + d + 1 : ℕ) : ℝ)) < ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hfinal : (((max 2 m + c) * d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
      ((d + 1 : ℕ) : ℝ) * ((max 2 m * d + d + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) < 1 / 2 := by
    rw [← add_div, div_lt_iff₀ h2n_pos]
    linarith
  linarith

end Papers.arxiv_2401_12604
