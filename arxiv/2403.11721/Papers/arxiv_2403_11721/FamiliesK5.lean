module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Grzelec, Tomáš Madaras, Alfréd
   Onderko, "On uniqueness of packing of three copies of 2-factors", arXiv:2403.11721,
   https://arxiv.org/abs/2403.11721v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11721.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.FinCases

/-!
# Packings with $K_5$ for the Five Infinite Families

This module formalizes the $K_5$-containing three-copy packings from Section 4 (`construction`,
`main.tex:222-265`, Figures 1, 2, and 3) of `arXiv:2403.11721` for the five families
$C_3 \cup C_x$, $C_4 \cup C_x$, $C_5 \cup C_x$, $C_6 \cup C_x$, and $2C_3 \cup C_x$ with
$x \ge 11$.

## Main declarations

- `Papers.arxiv_2403_11721.exists_k5_threePacking_C3_Cx`: $K_5$-containing three-packing for
  $C_3 \cup C_x$ ($x \ge 11$).
- `Papers.arxiv_2403_11721.exists_k5_threePacking_C4_Cx`: $K_5$-containing three-packing for
  $C_4 \cup C_x$ ($x \ge 11$).
- `Papers.arxiv_2403_11721.exists_k5_threePacking_C5_Cx`: $K_5$-containing three-packing for
  $C_5 \cup C_x$ ($x \ge 11$).
- `Papers.arxiv_2403_11721.exists_k5_threePacking_C6_Cx`: $K_5$-containing three-packing for
  $C_6 \cup C_x$ ($x \ge 11$).
- `Papers.arxiv_2403_11721.exists_k5_threePacking_two_C3_Cx`: $K_5$-containing three-packing for
  $2C_3 \cup C_x$ ($x \ge 11$).

## Source correspondence

- `main.tex:225-239`, Figures `fig1` and `fig2`: base $x = 11$ packings with $\{v_5,\dots,v_9\}$
  inducing $K_5$.
- `main.tex:240-260`, Figure `fig3`: uniform odd extensions ($x = 11 + 2t$, $t \ge 1$) for $t = 1$,
  $t = 2$, $t = 3$, and $t \ge 4$.
- `main.tex:261-265`: even subdivision ($x = 12 + 2t$) preserving $\{v_5,\dots,v_9\}$.

## Formalization Notes

- `fig1.eps` (`C_6 \cup C_{11}`): the drawn blue $6$-cycle `(v_2, v_{15}, v_{12}, v_{14}, v_{16},
  v_{11})` collides with the red $11$-cycle on edge `v_2 v_{15}`; formalized with the repaired
  blue $6$-cycle `(v_2, v_{16}, v_{14}, v_{12}, v_{15}, v_{11})`.
-/

namespace Papers.arxiv_2403_11721

open SimpleGraph Finset
universe u

section PermGraphInfrastructure

private def permGraph {V : Type*} (f : Equiv.Perm V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (f u = v ∨ f v = u)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma permGraph_adj {V : Type*} (f : Equiv.Perm V) (u v : V) :
    (permGraph f).Adj u v ↔ u ≠ v ∧ (f u = v ∨ f v = u) := Iff.rfl

private lemma disjoint_permGraph_of {V : Type*} (f g : Equiv.Perm V)
    (h1 : ∀ x, f x ≠ g x) (h2 : ∀ x, f (g x) ≠ x) : Disjoint (permGraph f) (permGraph g) := by
  rw [disjoint_iff]; ext u v
  simp only [inf_adj, permGraph_adj, bot_adj, iff_false]
  rintro ⟨⟨_, hf | hf⟩, ⟨_, hg | hg⟩⟩
  · exact h1 u (hf.trans hg.symm)
  · exact h2 v ((congrArg f hg).trans hf)
  · exact h2 u ((congrArg f hg).trans hf)
  · exact h1 v (hf.trans hg.symm)

private def finShift : (m : ℕ) → Equiv.Perm (Fin m)
  | 0 => Equiv.refl (Fin 0)
  | _ + 1 =>
    { toFun := fun i ↦ i + 1
      invFun := fun i ↦ i - 1
      left_inv := fun i ↦ add_sub_cancel_right i 1
      right_inv := fun i ↦ sub_add_cancel i 1 }

private lemma finShift_succ_apply {m : ℕ} (i : Fin (m + 1)) : finShift (m + 1) i = i + 1 := rfl

private lemma finShift_val {m : ℕ} (hm : 0 < m) (k : Fin m) :
    (finShift m k).val = (k.val + 1) % m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  cases n with
  | zero => simp [Fin.eq_zero (finShift 1 k)]
  | succ n =>
    change (k + 1).val = (k.val + 1) % (n + 2)
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]

private lemma finShift_succ {m : ℕ} (hm : 0 < m) (k : Fin m) (hk : k.val + 1 < m) :
    (finShift m k).val = k.val + 1 := by rw [finShift_val hm, Nat.mod_eq_of_lt hk]

private lemma finShift_wrap {m : ℕ} (hm : 0 < m) (k : Fin m) (hk : k.val + 1 = m) :
    (finShift m k).val = 0 := by rw [finShift_val hm, hk, Nat.mod_self]

private lemma finShift_val_ite {m : ℕ} (hm : 0 < m) (k : Fin m) :
    (finShift m k).val = if k.val + 1 < m then k.val + 1 else 0 := by
  split_ifs with h <;> [exact finShift_succ hm k h; exact finShift_wrap hm k (by omega)]

private lemma cycleGraph_eq_permGraph (m : ℕ) :
    SimpleGraph.cycleGraph m = permGraph (finShift m) := by
  ext u v; cases m with
  | zero => exact u.elim0
  | succ m => cases m with
    | zero => have huv : u = v := Fin.eq_of_val_eq (by omega); subst huv; simp
    | succ k =>
      rw [SimpleGraph.cycleGraph_adj, permGraph_adj, finShift_succ_apply, finShift_succ_apply,
        sub_eq_iff_eq_add', sub_eq_iff_eq_add', or_comm, eq_comm (a := v), eq_comm (a := u)]
      refine ⟨?_, fun ⟨_, h⟩ ↦ h⟩
      rintro (h | h) <;> [exact ⟨fun heq ↦ by simp [heq] at h, Or.inl h⟩;
        exact ⟨fun heq ↦ by simp [heq] at h, Or.inr h⟩]

private def cycleShift : (L : List ℕ) → Equiv.Perm (TwoFactorVertex L)
  | [] => Equiv.refl Empty
  | m :: ms => Equiv.sumCongr (finShift m) (cycleShift ms)

private lemma permGraph_sumCongr {V W : Type*} (f : Equiv.Perm V) (g : Equiv.Perm W) :
    permGraph f ⊕g permGraph g = permGraph (Equiv.sumCongr f g) := by
  ext (u | u) (v | v) <;> simp [permGraph_adj]

private lemma twoFactor_eq_permGraph : (L : List ℕ) → twoFactor L = permGraph (cycleShift L)
  | [] => by ext u _; exact u.elim
  | m :: ms => by
    rw [twoFactor, cycleGraph_eq_permGraph, twoFactor_eq_permGraph ms, permGraph_sumCongr]; rfl

private def isoPermGraphOfConj {W V : Type*} {f : Equiv.Perm W} {g : Equiv.Perm V}
    (σ : W ≃ V) (hconj : ∀ x, g (σ x) = σ (f x)) : permGraph f ≃g permGraph g where
  toEquiv := σ
  map_rel_iff' := by simp only [permGraph_adj, ne_eq, σ.injective.eq_iff, hconj, implies_true]

private def twoFactorSumCycleIso (short : List ℕ) (m : ℕ) :
    twoFactor (short ++ [m]) ≃g twoFactor short ⊕g SimpleGraph.cycleGraph m :=
  (twoFactorAppendIso short [m]).trans (Iso.sumCongr Iso.refl (twoFactorSingleIso m))

private noncomputable def equivOfCycleMaps {short : List ℕ} {m : ℕ} {V : Type*} [Fintype V]
    (hcard : Fintype.card V = short.sum + m) (σShort : TwoFactorVertex short → V)
    (cLong : Fin m → V) (hShortInj : Function.Injective σShort)
    (hLongInj : Function.Injective cLong) (hDisj : ∀ s k, σShort s ≠ cLong k) :
    TwoFactorVertex short ⊕ Fin m ≃ V :=
  Equiv.ofBijective (Sum.elim σShort cLong)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro (s₁ | k₁) (s₂ | k₂) h <;> first
        | exact congrArg Sum.inl (hShortInj h) | exact congrArg Sum.inr (hLongInj h)
        | exact (hDisj s₁ k₂ h).elim | exact (hDisj s₂ k₁ h.symm).elim,
      by rw [Fintype.card_sum, card_twoFactorVertex, Fintype.card_fin, hcard]⟩)

private noncomputable def isoTwoFactorSumOfMaps {short : List ℕ} {m : ℕ} {V : Type*}
    [Fintype V] (hcard : Fintype.card V = short.sum + m) (F : Equiv.Perm V)
    (σShort : TwoFactorVertex short → V) (cLong : Fin m → V)
    (hShortInj : Function.Injective σShort) (hLongInj : Function.Injective cLong)
    (hDisj : ∀ s k, σShort s ≠ cLong k)
    (hShortStep : ∀ s, F (σShort s) = σShort (cycleShift short s))
    (hLongStep : ∀ k, F (cLong k) = cLong (finShift m k)) :
    (twoFactor short ⊕g SimpleGraph.cycleGraph m) ≃g permGraph F := by
  let σ := equivOfCycleMaps hcard σShort cLong hShortInj hLongInj hDisj
  rw [show twoFactor short ⊕g SimpleGraph.cycleGraph m =
      permGraph (Equiv.sumCongr (cycleShift short) (finShift m)) by
    rw [twoFactor_eq_permGraph short, cycleGraph_eq_permGraph m, permGraph_sumCongr]]
  exact isoPermGraphOfConj σ fun x ↦ by
    rcases x with s | k <;> [exact hShortStep s; exact hLongStep k]

private noncomputable def permOfCycleMap {short : List ℕ} {m : ℕ} {V : Type*} [Fintype V]
    (hcard : Fintype.card V = short.sum + m) (F : V → V)
    (σShort : TwoFactorVertex short → V) (cLong : Fin m → V)
    (hShortInj : Function.Injective σShort) (hLongInj : Function.Injective cLong)
    (hDisj : ∀ s k, σShort s ≠ cLong k)
    (hShortStep : ∀ s, F (σShort s) = σShort (cycleShift short s))
    (hLongStep : ∀ k, F (cLong k) = cLong (finShift m k)) : Equiv.Perm V :=
  let e := equivOfCycleMaps hcard σShort cLong hShortInj hLongInj hDisj
  have hF : ∀ x, F x = e (Equiv.sumCongr (cycleShift short) (finShift m) (e.symm x)) := fun x ↦ by
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]; rcases w with s | k <;> [exact hShortStep s; exact hLongStep k]
  { toFun := F
    invFun := fun x ↦ e ((Equiv.sumCongr (cycleShift short) (finShift m)).symm (e.symm x))
    left_inv := fun x ↦ by
      dsimp only; rw [hF, e.symm_apply_apply, Equiv.symm_apply_apply, e.apply_symm_apply]
    right_inv := fun x ↦ by
      have h := hF (e ((Equiv.sumCongr (cycleShift short) (finShift m)).symm (e.symm x)))
      rw [h, e.symm_apply_apply, Equiv.apply_symm_apply, e.apply_symm_apply] }

private lemma step_inl_eq {n : ℕ} {α : Type*} {f : Fin n → Fin n} {c : Fin 11 → Fin n}
    (hc : ∀ k, f (c k) = c (finShift 11 k)) {a b : Fin 11} (h : (a.val + 1) % 11 = b.val) :
    (Sum.inl (f (c a)) : Fin n ⊕ α) = Sum.inl (c b) := by
  rw [hc]; exact congrArg (Sum.inl ∘ c) (Fin.ext (by rw [finShift_val (by omega)]; exact h))

private lemma inr_ext {α : Type*} {t : ℕ} {b : Bool} {i j : Fin t} (hij : i.val = j.val) :
    (Sum.inr (b, i) : α ⊕ Bool × Fin t) = Sum.inr (b, j) :=
  congrArg (Sum.inr ∘ Prod.mk b) (Fin.ext hij)

end PermGraphInfrastructure

section EvenSubdivision

private def subdivPermFun {V : Type*} [DecidableEq V] (F : Equiv.Perm V) (u : V) :
    Option V → Option V
  | none => some (F u)
  | some x => if x = u then none else some (F x)

private def subdivPerm {V : Type*} [DecidableEq V] (F : Equiv.Perm V) (u : V) :
    Equiv.Perm (Option V) where
  toFun := subdivPermFun F u
  invFun | none => some u | some y => if y = F u then none else some (F.symm y)
  left_inv := by
    rintro (_ | x); · simp [subdivPermFun]
    · by_cases hx : x = u <;> simp [subdivPermFun, hx]
  right_inv := by
    rintro (_ | y); · simp [subdivPermFun]
    · by_cases hy : y = F u; · simp [subdivPermFun, hy]
      · have hne : F.symm y ≠ u := fun h ↦ hy (by rw [← h, F.apply_symm_apply])
        simp [subdivPermFun, hy, hne]

private lemma subdivPerm_apply {V : Type*} [DecidableEq V] (F : Equiv.Perm V) (u : V)
    (x : Option V) : subdivPerm F u x = subdivPermFun F u x := rfl

private noncomputable def subdivIso {short : List ℕ} {m' : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : Fintype.card V = short.sum + (m' + 1)) (F : Equiv.Perm V)
    (σShort : TwoFactorVertex short → V) (cLong : Fin (m' + 1) → V)
    (hShortInj : Function.Injective σShort) (hLongInj : Function.Injective cLong)
    (hDisj : ∀ s k, σShort s ≠ cLong k)
    (hShortStep : ∀ s, F (σShort s) = σShort (cycleShift short s))
    (hLongStep : ∀ k, F (cLong k) = cLong (finShift (m' + 1) k)) (a : Fin (m' + 1)) :
    (twoFactor short ⊕g SimpleGraph.cycleGraph (m' + 2)) ≃g
      permGraph (subdivPerm F (cLong a)) := by
  let cRot : Fin (m' + 1) → V := fun j ↦ cLong (j + (a + 1))
  have hcRot_inj : Function.Injective cRot := hLongInj.comp (add_left_injective (a + 1))
  have hcRot_last : cRot ⟨m', Nat.lt_succ_self m'⟩ = cLong a := by
    have h1 : (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) + 1 = 0 := by
      rcases m' with _ | k
      · exact Fin.eq_zero _
      · ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 2), Nat.mod_self]
    change cLong (⟨m', Nat.lt_succ_self m'⟩ + (a + 1)) = cLong a
    rw [show (⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) + (a + 1) =
        ((⟨m', Nat.lt_succ_self m'⟩ : Fin (m' + 1)) + 1) + a by ac_rfl, h1, zero_add]
  have hcRot_step : ∀ j : Fin (m' + 1), F (cRot j) = cRot (finShift (m' + 1) j) := fun j ↦ by
    change F (cLong (j + (a + 1))) = cLong (j + 1 + (a + 1))
    rw [hLongStep, finShift_succ_apply]; congr 1; ac_rfl
  let cLong' : Fin (m' + 2) → Option V := fun j ↦
    if hj : j.val < m' + 1 then some (cRot ⟨j.val, hj⟩) else none
  refine isoTwoFactorSumOfMaps (by rw [Fintype.card_option, hcard, Nat.add_assoc])
    (subdivPerm F (cLong a)) (Option.some ∘ σShort) cLong'
    ((Option.some_injective V).comp hShortInj) ?_ ?_ ?_ ?_
  · intro j₁ j₂ h; dsimp only [cLong'] at h
    split_ifs at h <;> first
      | exact Fin.ext (Fin.mk.inj (hcRot_inj (Option.some.inj h))) | exact Fin.ext (by omega)
  · intro s j; dsimp only [cLong', Function.comp_apply]
    split_ifs <;> [exact fun h ↦ hDisj s _ (Option.some.inj h); exact Option.some_ne_none _]
  · intro s; rw [Function.comp_apply, subdivPerm_apply]
    simp only [subdivPermFun, hDisj s a, ↓reduceIte, hShortStep s]; rfl
  · intro j; rw [subdivPerm_apply]
    by_cases hj : j.val + 1 < m' + 1
    · have hne : cRot ⟨j.val, by omega⟩ ≠ cLong a := by
        rw [← hcRot_last]; exact fun h ↦ absurd (Fin.mk.inj (hcRot_inj h)) (by omega)
      have hl : cLong' j = some (cRot ⟨j.val, by omega⟩) := by
        dsimp only [cLong']; split_ifs <;> [rfl; omega]
      have hfs : (finShift (m' + 2) j).val = j.val + 1 := finShift_succ (by omega) j (by omega)
      have hr : cLong' (finShift (m' + 2) j) = some (cRot ⟨j.val + 1, hj⟩) := by
        dsimp only [cLong']; split_ifs <;> [exact congrArg (some ∘ cRot) (Fin.ext hfs); omega]
      rw [hl, hr]; simp only [subdivPermFun, hne, ↓reduceIte, hcRot_step]
      exact congrArg (some ∘ cRot) (Fin.ext (finShift_succ (by omega) _ hj))
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hj) with hjm | hjm
      · have hl : cLong' j = some (cLong a) := by
          rw [← hcRot_last]; dsimp only [cLong']
          split_ifs <;> [exact congrArg (some ∘ cRot) (Fin.ext (by dsimp; omega)); omega]
        have hfs : (finShift (m' + 2) j).val = j.val + 1 := finShift_succ (by omega) j (by omega)
        have hr : cLong' (finShift (m' + 2) j) = none := by
          dsimp only [cLong']; split_ifs <;> [omega; rfl]
        rw [hl, hr]; simp [subdivPermFun]
      · have hl : cLong' j = none := by dsimp only [cLong']; split_ifs <;> [omega; rfl]
        have hfs : (finShift (m' + 2) j).val = 0 := finShift_wrap (by omega) j (by omega)
        have hr : cLong' (finShift (m' + 2) j) = some (cRot ⟨0, Nat.succ_pos m'⟩) := by
          dsimp only [cLong']; split_ifs <;> [exact congrArg (some ∘ cRot) (Fin.ext hfs); omega]
        rw [hl, hr]; simp only [subdivPermFun, ← hcRot_last, hcRot_step]
        exact congrArg (some ∘ cRot) (Fin.ext (finShift_wrap (by omega) ⟨m', _⟩ rfl))

private lemma packWithEvenSubdiv {short : List ℕ} {m : ℕ} (hm : 1 ≤ m) {V : Type u} [Fintype V]
    (hcard : Fintype.card V = short.sum + m) (F : Fin 3 → Equiv.Perm V)
    (h1 : Pairwise fun i j ↦ ∀ x, F i x ≠ F j x) (h2 : Pairwise fun i j ↦ ∀ x, F i (F j x) ≠ x)
    (σShort : Fin 3 → TwoFactorVertex short → V) (cLong : Fin 3 → Fin m → V)
    (hShortInj : ∀ i, Function.Injective (σShort i))
    (hLongInj : ∀ i, Function.Injective (cLong i)) (hDisj : ∀ i s k, σShort i s ≠ cLong i k)
    (hShortStep : ∀ i s, F i (σShort i s) = σShort i (cycleShift short s))
    (hLongStep : ∀ i k, F i (cLong i k) = cLong i (finShift m k)) (a : Fin 3 → Fin m)
    (huv : Pairwise fun i j ↦ cLong i (a i) ≠ cLong j (a j) ∧ F i (cLong i (a i)) ≠
      F j (cLong j (a j)) ∧ cLong i (a i) ≠ F j (cLong j (a j)) ∧
      F i (cLong i (a i)) ≠ cLong j (a j)) (S : Finset V)
    (hS : (packingGraph (fun i ↦ permGraph (F i))).IsNClique 5 S)
    (huS : ∀ i, cLong i (a i) ∉ S ∨ F i (cLong i (a i)) ∉ S) (b : Bool) :
    ∃ (W : Type u) (H : Fin 3 → SimpleGraph W), IsThreePacking (twoFactor (short ++
      [if b then m + 1 else m])) H ∧ ¬ (packingGraph H).CliqueFree 5 := by
  cases b
  · refine ⟨V, fun i ↦ permGraph (F i), isThreePacking_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
      fun hcf ↦ hcf S hS⟩
    · exact ⟨(twoFactorSumCycleIso short m).trans (isoTwoFactorSumOfMaps hcard (F i)
        (σShort i) (cLong i) (hShortInj i) (hLongInj i) (hDisj i) (hShortStep i) (hLongStep i))⟩
    · exact disjoint_permGraph_of (F i) (F j) (h1 hij) (h2 hij)
  · classical
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    let F' : Fin 3 → Equiv.Perm (Option V) := fun i ↦ subdivPerm (F i) (cLong i (a i))
    refine ⟨Option V, fun i ↦ permGraph (F' i), isThreePacking_iff.mpr ⟨fun i ↦ ?_, ?_⟩,
      fun hcf ↦ hcf (S.map ⟨Option.some, Option.some_injective V⟩) ⟨?_, by simpa using hS.card_eq⟩⟩
    · exact ⟨(twoFactorSumCycleIso short (m' + 2)).trans (subdivIso hcard (F i) (σShort i)
        (cLong i) (hShortInj i) (hLongInj i) (hDisj i) (hShortStep i) (hLongStep i) (a i))⟩
    · intro i j hij; refine disjoint_permGraph_of (F' i) (F' j) (fun x ↦ ?_) (fun x ↦ ?_)
      · rcases x with _ | y
        · simp [F', subdivPerm_apply, subdivPermFun, (huv hij).2.1]
        · by_cases hi : y = cLong i (a i) <;> by_cases hj : y = cLong j (a j)
          · exact absurd (hi.symm.trans hj) (huv hij).1
          · simp [F', subdivPerm_apply, subdivPermFun, hi, (huv hij).1]
          · simp [F', subdivPerm_apply, subdivPermFun, hj, (huv hij).1.symm]
          · simp [F', subdivPerm_apply, subdivPermFun, hi, hj, h1 hij y]
      · rcases x with _ | y
        · simp [F', subdivPerm_apply, subdivPermFun, (huv hij.symm).2.2.2]
        · by_cases hj : y = cLong j (a j)
          · subst hj; simp [F', subdivPerm_apply, subdivPermFun, (huv hij).2.2.2]
          · by_cases hfi : F j y = cLong i (a i)
            · simp [F', subdivPerm_apply, subdivPermFun, hj, hfi]
            · simp [F', subdivPerm_apply, subdivPermFun, hj, hfi, h2 hij y]
    · intro x hx y hy hne
      simp only [coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe] at hx hy
      obtain ⟨a', ha', rfl⟩ := hx; obtain ⟨b', hb', rfl⟩ := hy
      obtain ⟨i, hi⟩ := packingGraph_adj.mp (hS.isClique ha' hb' fun h ↦ hne (congrArg _ h))
      refine packingGraph_adj.mpr ⟨i, ⟨hne, ?_⟩⟩
      rcases hi.2 with hxy | hyx
      · have hne_u : a' ≠ cLong i (a i) := fun h ↦ by
          rcases huS i with hna | hnf <;> [exact hna (h ▸ ha'); exact hnf (h ▸ hxy ▸ hb')]
        exact Or.inl (by simp [F', subdivPerm_apply, subdivPermFun, hne_u, hxy])
      · have hne_u : b' ≠ cLong i (a i) := fun h ↦ by
          rcases huS i with hna | hnf <;> [exact hna (h ▸ hb'); exact hnf (h ▸ hyx ▸ ha')]
        exact Or.inr (by simp [F', subdivPerm_apply, subdivPermFun, hne_u, hyx])

end EvenSubdivision

section OddExtensions

private def vtx {n : ℕ} (hn : 11 ≤ n) (k : ℕ) (hk : k < 11 := by omega) : Fin n :=
  ⟨k, lt_of_lt_of_le hk hn⟩

private lemma vtx_eq_iff {n : ℕ} (hn : 11 ≤ n) {a b : ℕ} (ha : a < 11) (hb : b < 11) :
    vtx hn a ha = vtx hn b hb ↔ a = b := by simp [vtx, Fin.ext_iff]

private def badSet {n : ℕ} (hn : 11 ≤ n) : Finset (Fin n) :=
  {vtx hn 0, vtx hn 1, vtx hn 2, vtx hn 7, vtx hn 9, vtx hn 10}

private lemma notMem_badSet_ne {n : ℕ} (hn : 11 ≤ n) {x : Fin n} (hx : x ∉ badSet hn) :
    x ≠ vtx hn 0 ∧ x ≠ vtx hn 1 ∧ x ≠ vtx hn 2 ∧
      x ≠ vtx hn 7 ∧ x ≠ vtx hn 9 ∧ x ≠ vtx hn 10 := by simpa [badSet, not_or] using hx

private def cliqueK5Set {n : ℕ} (hn : 11 ≤ n) : Finset (Fin n) :=
  {vtx hn 4, vtx hn 5, vtx hn 6, vtx hn 7, vtx hn 8}

private def blackFun {n : ℕ} (hn : 11 ≤ n) (f₀ : Fin n → Fin n) (t : ℕ) (ht : 1 ≤ t) :
    Fin n ⊕ (Bool × Fin t) → Fin n ⊕ (Bool × Fin t)
  | Sum.inl y =>
    if y = vtx hn 1 then Sum.inr (false, ⟨0, ht⟩)
    else if y = vtx hn 9 then Sum.inr (true, ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩)
    else Sum.inl (f₀ y)
  | Sum.inr (false, k) =>
    if hk : k.val + 1 < t then Sum.inr (false, ⟨k.val + 1, hk⟩) else Sum.inl (vtx hn 2)
  | Sum.inr (true, k) =>
    if k.val = 0 then Sum.inl (vtx hn 10) else Sum.inr (true, ⟨k.val - 1, by omega⟩)

private def redFun1 {n : ℕ} (hn : 11 ≤ n) (f₁ : Fin n → Fin n) :
    Fin n ⊕ (Bool × Fin 1) → Fin n ⊕ (Bool × Fin 1)
  | Sum.inl y =>
    if y = vtx hn 7 then Sum.inr (true, 0)
    else if y = vtx hn 2 then Sum.inl (vtx hn 10)
    else if y = vtx hn 10 then Sum.inr (false, 0)
    else Sum.inl (f₁ y)
  | Sum.inr (false, _) => Sum.inl (f₁ (vtx hn 2))
  | Sum.inr (true, _) => Sum.inl (vtx hn 2)

private def blueFunSmall {n : ℕ} (hn : 11 ≤ n) (f₂ : Fin n → Fin n) (t : ℕ) (ht : 1 ≤ t) :
    Fin n ⊕ (Bool × Fin t) → Fin n ⊕ (Bool × Fin t)
  | Sum.inl y => if y = vtx hn 0 then Sum.inr (false, ⟨0, ht⟩) else Sum.inl (f₂ y)
  | Sum.inr (false, k) => Sum.inr (true, k)
  | Sum.inr (true, k) =>
    if hk : k.val + 1 < t then Sum.inr (false, ⟨k.val + 1, hk⟩) else Sum.inl (f₂ (vtx hn 0))

private def redFun2 {n : ℕ} (hn : 11 ≤ n) (f₁ : Equiv.Perm (Fin n)) :
    Fin n ⊕ (Bool × Fin 2) → Fin n ⊕ (Bool × Fin 2)
  | Sum.inl y =>
    if y = vtx hn 10 then Sum.inr (true, 1)
    else if y = vtx hn 1 then Sum.inr (true, 0)
    else if y = vtx hn 2 then Sum.inr (false, 0)
    else if y = f₁.symm (vtx hn 1) then Sum.inr (false, 1)
    else Sum.inl (f₁ y)
  | Sum.inr (false, 0) => Sum.inl (f₁ (vtx hn 2))
  | Sum.inr (false, 1) => Sum.inl (f₁ (vtx hn 1))
  | Sum.inr (true, 0) => Sum.inl (vtx hn 2)
  | Sum.inr (true, 1) => Sum.inl (vtx hn 1)

private def redFun3 {n : ℕ} (hn : 11 ≤ n) (f₁ : Equiv.Perm (Fin n)) :
    Fin n ⊕ (Bool × Fin 3) → Fin n ⊕ (Bool × Fin 3)
  | Sum.inl y =>
    if y = vtx hn 10 then Sum.inr (false, 0)
    else if y = vtx hn 1 then Sum.inr (true, 0)
    else if y = f₁.symm (vtx hn 1) then Sum.inr (false, 2)
    else Sum.inl (f₁ y)
  | Sum.inr (false, 0) => Sum.inr (true, 1)
  | Sum.inr (true, 1) => Sum.inr (false, 1)
  | Sum.inr (false, 1) => Sum.inr (true, 2)
  | Sum.inr (true, 2) => Sum.inl (vtx hn 1)
  | Sum.inr (true, 0) => Sum.inl (vtx hn 2)
  | Sum.inr (false, 2) => Sum.inl (f₁ (vtx hn 1))

private def blueFunGe3 {n : ℕ} (hn : 11 ≤ n) (f₂ : Fin n → Fin n) (t : ℕ) (ht : 3 ≤ t) :
    Fin n ⊕ (Bool × Fin t) → Fin n ⊕ (Bool × Fin t)
  | Sum.inl y =>
    if y = vtx hn 2 then Sum.inr (true, ⟨t - 2, by omega⟩)
    else if y = vtx hn 0 then Sum.inr (false, ⟨0, by omega⟩)
    else Sum.inl (f₂ y)
  | Sum.inr (false, k) =>
    if k.val = 0 then Sum.inr (true, ⟨t - 1, by omega⟩)
    else if k.val = 1 then Sum.inl (vtx hn 0)
    else Sum.inr (true, ⟨k.val - 2, by omega⟩)
  | Sum.inr (true, k) =>
    if hk : k.val + 1 = t then Sum.inl (f₂ (vtx hn 0))
    else Sum.inr (false, ⟨k.val + 1, by omega⟩)

private def redFunGe4 {n : ℕ} (hn : 11 ≤ n) (f₁ : Fin n → Fin n) (t : ℕ) (ht : 4 ≤ t) :
    Fin n ⊕ (Bool × Fin t) → Fin n ⊕ (Bool × Fin t)
  | Sum.inl y => if y = vtx hn 10 then Sum.inr (false, ⟨0, by omega⟩) else Sum.inl (f₁ y)
  | Sum.inr (false, k) =>
    if hk : k.val + 1 < t then Sum.inr (true, ⟨k.val + 1, hk⟩) else Sum.inr (true, ⟨0, by omega⟩)
  | Sum.inr (true, k) => if k.val = 0 then Sum.inl (vtx hn 2) else Sum.inr (false, k)

private def blackAlpha (t : ℕ) (k : Fin (11 + 2 * t)) :
    Fin 11 ⊕ (Bool × Fin t) :=
  if hk1 : k.val < 8 then Sum.inl ⟨k.val, by omega⟩
  else if hk2 : k.val < 8 + t then Sum.inr (true, ⟨t - 1 - (k.val - 8), by omega⟩)
  else if hk3 : k.val < 11 + t then Sum.inl ⟨k.val - t, by omega⟩
  else Sum.inr (false, ⟨k.val - (11 + t), by omega⟩)

private lemma blackAlpha_inj (t : ℕ) : Function.Injective (blackAlpha t) := by
  intro k₁ k₂ h; dsimp only [blackAlpha] at h; split_ifs at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h <;>
    first | exact Fin.ext (by omega) | simp at h

private lemma black_step {n : ℕ} (hn : 11 ≤ n) (f₀ : Equiv.Perm (Fin n)) (c₀ : Fin 11 → Fin n)
    (hc0 : Function.Injective c₀) (hc0_step : ∀ k : Fin 11, f₀ (c₀ k) = c₀ (finShift 11 k))
    (hc0_vals : c₀ 0 = vtx hn 2 ∧ c₀ 7 = vtx hn 9 ∧ c₀ 8 = vtx hn 10 ∧
      c₀ 9 = vtx hn 0 ∧ c₀ 10 = vtx hn 1) (t : ℕ) (ht : 1 ≤ t) (k : Fin (11 + 2 * t)) :
    blackFun hn f₀ t ht (Sum.map c₀ id (blackAlpha t k)) =
      Sum.map c₀ id (blackAlpha t (finShift (11 + 2 * t) k)) := by
  rcases hc0_vals with ⟨h0, h7, h8, _, h10⟩
  have fs := finShift_succ (by omega : 0 < 11 + 2 * t) k
  conv_lhs => dsimp only [blackAlpha]
  split_ifs with hk1 hk2 hk3
  · dsimp only [blackAlpha, blackFun]
    simp only [Sum.map_inl, fs (by omega), ← h7, ← h10, hc0.eq_iff, Fin.ext_iff]
    split_ifs <;> first
      | omega | exact inr_ext (by dsimp; omega) | exact step_inl_eq hc0_step (by dsimp; omega)
  · dsimp only [blackAlpha, blackFun]; simp only [Sum.map_inr, id_eq, fs (by omega), ← h8]
    split_ifs <;> first
      | omega | exact inr_ext (by dsimp; omega)
      | exact congrArg (Sum.inl ∘ c₀) (Fin.ext (by dsimp; omega))
  · dsimp only [blackAlpha, blackFun]
    simp only [Sum.map_inl, fs (by omega), ← h7, ← h10, hc0.eq_iff, Fin.ext_iff]
    split_ifs <;> first
      | omega | exact inr_ext (by dsimp; omega) | exact step_inl_eq hc0_step (by dsimp; omega)
  · dsimp only [blackAlpha, blackFun]
    simp only [Sum.map_inr, id_eq, finShift_val_ite (by omega : 0 < 11 + 2 * t) k, ← h0]
    split_ifs <;> first | omega | rfl | exact inr_ext (by dsimp; omega)

private def redAlpha1 (k : Fin 13) : Fin 11 ⊕ (Bool × Fin 1) :=
  if h0 : k.val = 0 then Sum.inl 0
  else if h1 : k.val = 1 then Sum.inl 10
  else if h2 : k.val = 2 then Sum.inr (false, 0)
  else if h12 : k.val = 12 then Sum.inr (true, 0)
  else Sum.inl ⟨k.val - 2, by omega⟩

private def redAlpha2 (k : Fin 15) : Fin 11 ⊕ (Bool × Fin 2) :=
  if h0 : k.val = 0 then Sum.inl 0
  else if h1 : k.val = 1 then Sum.inr (false, 0)
  else if h8 : k.val = 8 then Sum.inr (false, 1)
  else if h12 : k.val = 12 then Sum.inr (true, 1)
  else if h13 : k.val = 13 then Sum.inl 7
  else if h14 : k.val = 14 then Sum.inr (true, 0)
  else Sum.inl ⟨k.val - 1, by omega⟩

private def redAlpha3 (k : Fin 17) : Fin 11 ⊕ (Bool × Fin 3) :=
  if h7 : k.val = 7 then Sum.inr (false, 2)
  else if h11 : k.val = 11 then Sum.inr (false, 0)
  else if h12 : k.val = 12 then Sum.inr (true, 1)
  else if h13 : k.val = 13 then Sum.inr (false, 1)
  else if h14 : k.val = 14 then Sum.inr (true, 2)
  else if h15 : k.val = 15 then Sum.inl 7
  else if h16 : k.val = 16 then Sum.inr (true, 0)
  else Sum.inl ⟨k.val, by omega⟩

private lemma redAlpha1_inj : Function.Injective redAlpha1 := by intro a b; revert a b; decide
private lemma redAlpha2_inj : Function.Injective redAlpha2 := by intro a b; revert a b; decide
private lemma redAlpha3_inj : Function.Injective redAlpha3 := by intro a b; revert a b; decide

private lemma red_step1 {n : ℕ} (hn : 11 ≤ n) (f₁ : Equiv.Perm (Fin n)) (c₁ : Fin 11 → Fin n)
    (hc1 : Function.Injective c₁) (hc1_step : ∀ k : Fin 11, f₁ (c₁ k) = c₁ (finShift 11 k))
    (hc1_vals : c₁ 0 = vtx hn 2 ∧ c₁ 7 = vtx hn 1 ∧ c₁ 9 = vtx hn 7 ∧ c₁ 10 = vtx hn 10)
    (k : Fin 13) : redFun1 hn f₁ (Sum.map c₁ id (redAlpha1 k)) =
      Sum.map c₁ id (redAlpha1 (finShift 13 k)) := by
  rcases hc1_vals with ⟨h0, _, h9, h10⟩
  fin_cases k <;> simp [redAlpha1, finShift, redFun1, ← h0, ← h9, ← h10, hc1.eq_iff, hc1_step]

private lemma red_step2 {n : ℕ} (hn : 11 ≤ n) (f₁ : Equiv.Perm (Fin n)) (c₁ : Fin 11 → Fin n)
    (hc1 : Function.Injective c₁) (hc1_step : ∀ k : Fin 11, f₁ (c₁ k) = c₁ (finShift 11 k))
    (hc1_vals : c₁ 0 = vtx hn 2 ∧ c₁ 7 = vtx hn 1 ∧ c₁ 9 = vtx hn 7 ∧ c₁ 10 = vtx hn 10)
    (k : Fin 15) : redFun2 hn f₁ (Sum.map c₁ id (redAlpha2 k)) =
      Sum.map c₁ id (redAlpha2 (finShift 15 k)) := by
  rcases hc1_vals with ⟨h0, h7, _, h10⟩
  have ha : f₁.symm (c₁ 7) = c₁ 6 := (Equiv.symm_apply_eq f₁).mpr (hc1_step 6).symm
  fin_cases k <;> simp [redAlpha2, finShift, redFun2, ← h0, ← h7, ← h10, ha, hc1.eq_iff, hc1_step]

private lemma red_step3 {n : ℕ} (hn : 11 ≤ n) (f₁ : Equiv.Perm (Fin n)) (c₁ : Fin 11 → Fin n)
    (hc1 : Function.Injective c₁) (hc1_step : ∀ k : Fin 11, f₁ (c₁ k) = c₁ (finShift 11 k))
    (hc1_vals : c₁ 0 = vtx hn 2 ∧ c₁ 7 = vtx hn 1 ∧ c₁ 9 = vtx hn 7 ∧ c₁ 10 = vtx hn 10)
    (k : Fin 17) : redFun3 hn f₁ (Sum.map c₁ id (redAlpha3 k)) =
      Sum.map c₁ id (redAlpha3 (finShift 17 k)) := by
  rcases hc1_vals with ⟨h0, h7, _, h10⟩
  have ha : f₁.symm (c₁ 7) = c₁ 6 := (Equiv.symm_apply_eq f₁).mpr (hc1_step 6).symm
  fin_cases k <;> simp [redAlpha3, finShift, redFun3, ← h0, ← h7, ← h10, ha, hc1.eq_iff, hc1_step]

private def blueAlphaSmall (t : ℕ) (k : Fin (11 + 2 * t)) :
    Fin 11 ⊕ (Bool × Fin t) :=
  if hk1 : k.val < 3 then Sum.inl ⟨k.val, by omega⟩
  else if hk2 : k.val < 3 + 2 * t then
    if (k.val - 3) % 2 = 0 then Sum.inr (false, ⟨(k.val - 3) / 2, by omega⟩)
    else Sum.inr (true, ⟨(k.val - 3) / 2, by omega⟩)
  else Sum.inl ⟨k.val - 2 * t, by omega⟩

private lemma blueAlphaSmall_inj (t : ℕ) :
    Function.Injective (blueAlphaSmall t) := by
  intro k₁ k₂ h; dsimp only [blueAlphaSmall] at h; split_ifs at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h <;>
    first | exact Fin.ext (by omega) | simp at h

private lemma blue_step_small {n : ℕ} (hn : 11 ≤ n) (f₂ : Equiv.Perm (Fin n)) (c₂ : Fin 11 → Fin n)
    (hc2 : Function.Injective c₂) (hc2_step : ∀ k : Fin 11, f₂ (c₂ k) = c₂ (finShift 11 k))
    (hc2_vals : c₂ 0 = vtx hn 9 ∧ c₂ 1 = vtx hn 2 ∧ c₂ 2 = vtx hn 0)
    (t : ℕ) (ht : 1 ≤ t) (k : Fin (11 + 2 * t)) :
    blueFunSmall hn f₂ t ht (Sum.map c₂ id (blueAlphaSmall t k)) =
      Sum.map c₂ id (blueAlphaSmall t (finShift (11 + 2 * t) k)) := by
  rcases hc2_vals with ⟨_, _, h2⟩
  have fs := finShift_succ (by omega : 0 < 11 + 2 * t) k
  conv_lhs => dsimp only [blueAlphaSmall]
  split_ifs with hk1 hk2 heven
  · dsimp only [blueAlphaSmall, blueFunSmall]
    simp only [Sum.map_inl, fs (by omega), ← h2, hc2.eq_iff, Fin.ext_iff]
    split_ifs <;> first
      | omega | exact inr_ext (by dsimp; omega) | exact step_inl_eq hc2_step (by dsimp; omega)
  · dsimp only [blueAlphaSmall, blueFunSmall]; simp only [Sum.map_inr, id_eq, fs (by omega)]
    split_ifs <;> first | omega | exact inr_ext (by dsimp; omega)
  · dsimp only [blueAlphaSmall, blueFunSmall]; simp only [Sum.map_inr, id_eq, fs (by omega), ← h2]
    split_ifs <;> first
      | omega | exact inr_ext (by dsimp; omega) | exact step_inl_eq hc2_step (by dsimp; omega)
  · dsimp only [blueAlphaSmall, blueFunSmall]
    simp only [Sum.map_inl, finShift_val_ite (by omega : 0 < 11 + 2 * t) k,
      ← h2, hc2.eq_iff, Fin.ext_iff]
    split_ifs <;> first | omega | exact step_inl_eq hc2_step (by dsimp; omega)

private def blueAlphaGe3 (t : ℕ) (ht : 3 ≤ t) (k : Fin (11 + 2 * t)) :
    Fin 11 ⊕ (Bool × Fin t) :=
  if hk1 : k.val < 2 then Sum.inl ⟨k.val, by omega⟩
  else if hk2 : k.val < 2 * t then
    if k.val % 2 = 0 then Sum.inr (true, ⟨t - 2 - (k.val - 2) / 2, by omega⟩)
    else Sum.inr (false, ⟨t - 1 - (k.val - 3) / 2, by omega⟩)
  else if hk3 : k.val = 2 * t then Sum.inl 2
  else if hk4 : k.val = 2 * t + 1 then Sum.inr (false, ⟨0, by omega⟩)
  else if hk5 : k.val = 2 * t + 2 then Sum.inr (true, ⟨t - 1, by omega⟩)
  else Sum.inl ⟨k.val - 2 * t, by omega⟩

private lemma blueAlphaGe3_inj (t : ℕ) (ht : 3 ≤ t) : Function.Injective (blueAlphaGe3 t ht) := by
  intro k₁ k₂ h; dsimp only [blueAlphaGe3] at h; split_ifs at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h <;>
    first | exact Fin.ext (by omega) | simp at h

private lemma blue_step_ge3 {n : ℕ} (hn : 11 ≤ n) (f₂ : Equiv.Perm (Fin n)) (c₂ : Fin 11 → Fin n)
    (hc2 : Function.Injective c₂) (hc2_step : ∀ k : Fin 11, f₂ (c₂ k) = c₂ (finShift 11 k))
    (hc2_vals : c₂ 0 = vtx hn 9 ∧ c₂ 1 = vtx hn 2 ∧ c₂ 2 = vtx hn 0)
    (t : ℕ) (ht : 3 ≤ t) (k : Fin (11 + 2 * t)) :
    blueFunGe3 hn f₂ t ht (Sum.map c₂ id (blueAlphaGe3 t ht k)) =
      Sum.map c₂ id (blueAlphaGe3 t ht (finShift (11 + 2 * t) k)) := by
  rcases hc2_vals with ⟨_, h1, h2⟩
  have fs := finShift_succ (by omega : 0 < 11 + 2 * t) k
  conv_lhs => dsimp only [blueAlphaGe3]
  split_ifs with hk1 hk2 heven hk3 hk4 hk5
  · dsimp only [blueAlphaGe3, blueFunGe3]
    simp only [Sum.map_inl, fs (by omega), ← h1, ← h2, hc2.eq_iff, Fin.ext_iff]
    split_ifs <;> first
      | omega | exact inr_ext (by dsimp; omega) | exact step_inl_eq hc2_step (by dsimp; omega)
  · dsimp only [blueAlphaGe3, blueFunGe3]; simp only [Sum.map_inr, id_eq, fs (by omega)]
    split_ifs <;> first | omega | exact inr_ext (by dsimp; omega)
  · dsimp only [blueAlphaGe3, blueFunGe3]; simp only [Sum.map_inr, id_eq, fs (by omega), ← h2]
    split_ifs <;> first | omega | exact inr_ext (by dsimp; omega) | rfl
  · dsimp only [blueAlphaGe3, blueFunGe3]
    simp only [Sum.map_inl, fs (by omega), ← h1, ← h2, hc2.eq_iff, Fin.ext_iff]
    split_ifs <;> first | omega | exact inr_ext rfl
  · dsimp only [blueAlphaGe3, blueFunGe3]; simp only [Sum.map_inr, id_eq, fs (by omega)]
    split_ifs <;> first | omega | exact inr_ext rfl
  · dsimp only [blueAlphaGe3, blueFunGe3]; simp only [Sum.map_inr, id_eq, fs (by omega), ← h2]
    split_ifs <;> first | omega | exact step_inl_eq hc2_step (by dsimp; omega)
  · dsimp only [blueAlphaGe3, blueFunGe3]
    simp only [Sum.map_inl, finShift_val_ite (by omega : 0 < 11 + 2 * t) k,
      ← h1, ← h2, hc2.eq_iff, Fin.ext_iff]
    split_ifs <;> first | omega | exact step_inl_eq hc2_step (by dsimp; omega)

private def redAlphaGe4 (t : ℕ) (k : Fin (11 + 2 * t)) :
    Fin 11 ⊕ (Bool × Fin t) :=
  if hk1 : k.val < 11 then Sum.inl ⟨k.val, hk1⟩
  else if hk2 : k.val = 10 + 2 * t then Sum.inr (true, ⟨0, by omega⟩)
  else if heven : (k.val - 11) % 2 = 0 then Sum.inr (false, ⟨(k.val - 11) / 2, by omega⟩)
  else Sum.inr (true, ⟨(k.val - 11) / 2 + 1, by omega⟩)

private lemma redAlphaGe4_inj (t : ℕ) : Function.Injective (redAlphaGe4 t) := by
  intro k₁ k₂ h; dsimp only [redAlphaGe4] at h; split_ifs at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h <;>
    first | exact Fin.ext (by omega) | simp at h

private lemma red_step_ge4 {n : ℕ} (hn : 11 ≤ n) (f₁ : Equiv.Perm (Fin n)) (c₁ : Fin 11 → Fin n)
    (hc1 : Function.Injective c₁) (hc1_step : ∀ k : Fin 11, f₁ (c₁ k) = c₁ (finShift 11 k))
    (hc1_vals : c₁ 0 = vtx hn 2 ∧ c₁ 10 = vtx hn 10) (t : ℕ) (ht : 4 ≤ t)
    (k : Fin (11 + 2 * t)) : redFunGe4 hn f₁ t ht (Sum.map c₁ id (redAlphaGe4 t k)) =
      Sum.map c₁ id (redAlphaGe4 t (finShift (11 + 2 * t) k)) := by
  rcases hc1_vals with ⟨h0, h10⟩
  have fs := finShift_succ (by omega : 0 < 11 + 2 * t) k
  conv_lhs => dsimp only [redAlphaGe4]
  split_ifs with hk1 hk2 heven
  · dsimp only [redAlphaGe4, redFunGe4]
    simp only [Sum.map_inl, fs (by omega), ← h10, hc1.eq_iff, Fin.ext_iff]
    split_ifs <;> first
      | omega | exact inr_ext (by dsimp; omega) | exact step_inl_eq hc1_step (by dsimp; omega)
  · dsimp only [redAlphaGe4, redFunGe4]
    simp only [Sum.map_inr, id_eq, finShift_wrap (by omega : 0 < 11 + 2 * t) k (by omega), ← h0]
    split_ifs <;> first | omega | rfl
  · dsimp only [redAlphaGe4, redFunGe4]; simp only [Sum.map_inr, id_eq, fs (by omega)]
    split_ifs <;> first | omega | exact inr_ext rfl | exact inr_ext (by dsimp; omega)
  · dsimp only [redAlphaGe4, redFunGe4]; simp only [Sum.map_inr, id_eq, fs (by omega)]
    split_ifs <;> first | omega | (simp; omega)

private lemma blackFun_eq_inl {n t : ℕ} {hn : 11 ≤ n} {f₀ : Fin n → Fin n} {ht : 1 ≤ t}
    {z w : Fin n} (h : blackFun hn f₀ t ht (Sum.inl z) = Sum.inl w) : f₀ z = w := by
  dsimp only [blackFun] at h; split_ifs at h; simp_all

private lemma red1_eq_inl {n : ℕ} {hn : 11 ≤ n} {f₁ : Fin n → Fin n} {z w : Fin n}
    (h : redFun1 hn f₁ (Sum.inl z) = Sum.inl w) : (z = vtx hn 2 ∧ w = vtx hn 10) ∨ f₁ z = w := by
  dsimp only [redFun1] at h; split_ifs at h <;> simp_all [vtx_eq_iff]

private lemma disj_black_blueSmall {n : ℕ} (hn : 11 ≤ n) (f₀ f₂ : Equiv.Perm (Fin n))
    (h02 : (∀ x, f₀ x ≠ f₂ x) ∧ (∀ x, f₀ (f₂ x) ≠ x)) (hf20 : f₂ (vtx hn 0) ∉ badSet hn)
    (t : ℕ) (ht : 1 ≤ t) : (∀ x, blackFun hn f₀ t ht x ≠ blueFunSmall hn f₂ t ht x) ∧
      (∀ x, blackFun hn f₀ t ht (blueFunSmall hn f₂ t ht x) ≠ x) := by
  have hb20 := notMem_badSet_ne hn hf20
  refine ⟨?_, ?_⟩ <;> rintro (y | ⟨b, k⟩)
  · dsimp only [blackFun, blueFunSmall]; split_ifs <;> simp_all [vtx_eq_iff, h02.1]
  · cases b <;> dsimp only [blackFun, blueFunSmall] <;> split_ifs <;> simp [hb20.2.2.2.2.2.symm]
  · intro h; dsimp only [blueFunSmall] at h; split_ifs at h
    · dsimp only [blackFun] at h; split_ifs at h; simp_all [vtx_eq_iff]
    · exact h02.2 y (blackFun_eq_inl h)
  · cases b <;> dsimp only [blueFunSmall]
    · dsimp only [blackFun]; split_ifs <;> simp
    · split_ifs
      · dsimp only [blackFun]; split_ifs <;> simp
      · simp [blackFun, hb20.2.1, hb20.2.2.2.2.1]

private lemma disj_black_blueGe3 {n : ℕ} (hn : 11 ≤ n) (f₀ f₂ : Equiv.Perm (Fin n))
    (h02 : (∀ x, f₀ x ≠ f₂ x) ∧ (∀ x, f₀ (f₂ x) ≠ x)) (hf20 : f₂ (vtx hn 0) ∉ badSet hn)
    (t : ℕ) (ht : 3 ≤ t) : (∀ x, blackFun hn f₀ t (by omega) x ≠ blueFunGe3 hn f₂ t ht x) ∧
      (∀ x, blackFun hn f₀ t (by omega) (blueFunGe3 hn f₂ t ht x) ≠ x) := by
  have hb20 := notMem_badSet_ne hn hf20
  refine ⟨?_, ?_⟩ <;> rintro (y | ⟨b, k⟩)
  · dsimp only [blackFun, blueFunGe3]; split_ifs <;> simp_all [vtx_eq_iff, h02.1]
  · cases b <;> dsimp only [blackFun, blueFunGe3] <;> split_ifs <;>
      simp [vtx_eq_iff, hb20.2.2.2.2.2.symm]
  · intro h; dsimp only [blueFunGe3] at h; split_ifs at h <;> first
      | exact h02.2 y (blackFun_eq_inl h)
      | (dsimp only [blackFun] at h; split_ifs at h; simp_all [vtx_eq_iff])
  · cases b <;> dsimp only [blueFunGe3]
    · split_ifs <;> dsimp only [blackFun] <;> split_ifs <;>
        first | (simp; done) | simp_all [vtx_eq_iff]
    · split_ifs
      · simp [blackFun, hb20.2.1, hb20.2.2.2.2.1]
      · dsimp only [blackFun]; split_ifs <;> simp

private lemma disj_t1 {n : ℕ} (hn : 11 ≤ n) (f₀ f₁ f₂ : Equiv.Perm (Fin n))
    (h01 : (∀ x, f₀ x ≠ f₁ x) ∧ (∀ x, f₀ (f₁ x) ≠ x))
    (h12 : (∀ x, f₁ x ≠ f₂ x) ∧ (∀ x, f₁ (f₂ x) ≠ x))
    (hf09 : f₀ (vtx hn 9) = vtx hn 10) (hf010 : f₀ (vtx hn 10) = vtx hn 0)
    (hf29 : f₂ (vtx hn 9) = vtx hn 2) (hf22 : f₂ (vtx hn 2) = vtx hn 0)
    (hf12 : f₁ (vtx hn 2) ∉ badSet hn) (hf20 : f₂ (vtx hn 0) ∉ badSet hn) :
    ((∀ x, blackFun hn f₀ 1 (by omega) x ≠ redFun1 hn f₁ x) ∧
      (∀ x, blackFun hn f₀ 1 (by omega) (redFun1 hn f₁ x) ≠ x)) ∧
    ((∀ x, redFun1 hn f₁ x ≠ blueFunSmall hn f₂ 1 (by omega) x) ∧
      (∀ x, redFun1 hn f₁ (blueFunSmall hn f₂ 1 (by omega) x) ≠ x)) := by
  have hb12 := notMem_badSet_ne hn hf12; have hb20 := notMem_badSet_ne hn hf20
  have : f₀ (vtx hn 2) ≠ vtx hn 10 := fun h ↦
    absurd (f₀.injective (h.trans hf09.symm)) (by simp [vtx_eq_iff])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rintro (y | ⟨b, k⟩)
  · dsimp only [blackFun, redFun1]; split_ifs <;> simp_all [vtx_eq_iff, h01.1]
  · fin_cases b <;> fin_cases k <;> simp [blackFun, redFun1, hb12.2.2.1.symm, vtx_eq_iff]
  · intro h; dsimp only [redFun1] at h; split_ifs at h <;> first
      | exact h01.2 y (blackFun_eq_inl h) | simp_all [blackFun, vtx_eq_iff]
  · fin_cases b <;> fin_cases k <;> simp [blackFun, redFun1, vtx_eq_iff, hb12.2.1, hb12.2.2.2.2.1]
  · dsimp only [redFun1, blueFunSmall]; split_ifs <;> simp_all [vtx_eq_iff, h12.1]
  · fin_cases b <;> fin_cases k <;> simp [redFun1, blueFunSmall, hb20.2.2.1.symm]
  · intro h; dsimp only [blueFunSmall] at h; split_ifs at h
    · simp_all [redFun1, hb12.1]
    · rcases red1_eq_inl h with ⟨hfy, rfl⟩ | h'
      · exact absurd (f₂.injective (hfy.trans hf29.symm)) (by simp [vtx_eq_iff])
      · exact h12.2 y h'
  · fin_cases b <;> fin_cases k <;>
      simp [redFun1, blueFunSmall, hb20.2.2.2.1, hb20.2.2.1, hb20.2.2.2.2.2]

private lemma disj_t2 {n : ℕ} (hn : 11 ≤ n) (f₀ f₁ f₂ : Equiv.Perm (Fin n))
    (h01 : (∀ x, f₀ x ≠ f₁ x) ∧ (∀ x, f₀ (f₁ x) ≠ x))
    (h12 : (∀ x, f₁ x ≠ f₂ x) ∧ (∀ x, f₁ (f₂ x) ≠ x))
    (hf12_bad : f₁ (vtx hn 2) ∉ badSet hn) (hf11_bad : f₁ (vtx hn 1) ∉ badSet hn)
    (hf1s1_bad : f₁.symm (vtx hn 1) ∉ badSet hn) (hf20_bad : f₂ (vtx hn 0) ∉ badSet hn) :
    ((∀ x, blackFun hn f₀ 2 (by omega) x ≠ redFun2 hn f₁ x) ∧
      (∀ x, blackFun hn f₀ 2 (by omega) (redFun2 hn f₁ x) ≠ x)) ∧
    ((∀ x, redFun2 hn f₁ x ≠ blueFunSmall hn f₂ 2 (by omega) x) ∧
      (∀ x, redFun2 hn f₁ (blueFunSmall hn f₂ 2 (by omega) x) ≠ x)) := by
  have hb12 := notMem_badSet_ne hn hf12_bad; have hb11 := notMem_badSet_ne hn hf11_bad
  have hbs1 := notMem_badSet_ne hn hf1s1_bad; have hb20 := notMem_badSet_ne hn hf20_bad
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rintro (y | ⟨b, k⟩)
  · dsimp only [blackFun, redFun2]; split_ifs <;> simp_all [vtx_eq_iff, h01.1]
  · fin_cases b <;> fin_cases k <;> simp [blackFun, redFun2, hb11.2.2.1.symm, vtx_eq_iff]
  · intro h; dsimp only [redFun2] at h; split_ifs at h <;> first
      | exact h01.2 y (blackFun_eq_inl h)
      | (dsimp only [blackFun] at h; split_ifs at h; simp_all [vtx_eq_iff])
  · fin_cases b <;> fin_cases k <;>
      simp [blackFun, redFun2, vtx_eq_iff, hb12.2.1, hb12.2.2.2.2.1, hb11.2.1, hb11.2.2.2.2.1]
  · dsimp only [redFun2, blueFunSmall]; split_ifs <;> simp_all [vtx_eq_iff, h12.1]
  · fin_cases b <;> fin_cases k <;> simp [redFun2, blueFunSmall, hb20.2.1.symm]
  · intro h; dsimp only [blueFunSmall] at h; split_ifs at h
    · simp_all [redFun2, hb12.1]
    · exact h12.2 y (by dsimp only [redFun2] at h; split_ifs at h; simp_all)
  · fin_cases b <;> fin_cases k <;>
      (first
        | (simp [redFun2, blueFunSmall]; done)
        | (by_cases h : f₂ (vtx hn 0) = f₁.symm (vtx hn 1) <;>
            simp [redFun2, blueFunSmall, h, hb20.2.2.2.2.2, hb20.2.1, hb20.2.2.1,
              hbs1.2.1, hbs1.2.2.1, hbs1.2.2.2.2.2]))

private lemma disj_t3 {n : ℕ} (hn : 11 ≤ n) (f₀ f₁ f₂ : Equiv.Perm (Fin n))
    (h01 : (∀ x, f₀ x ≠ f₁ x) ∧ (∀ x, f₀ (f₁ x) ≠ x))
    (h12 : (∀ x, f₁ x ≠ f₂ x) ∧ (∀ x, f₁ (f₂ x) ≠ x))
    (hf11_bad : f₁ (vtx hn 1) ∉ badSet hn) (hf1s1_bad : f₁.symm (vtx hn 1) ∉ badSet hn)
    (hf20_bad : f₂ (vtx hn 0) ∉ badSet hn) :
    ((∀ x, blackFun hn f₀ 3 (by omega) x ≠ redFun3 hn f₁ x) ∧
      (∀ x, blackFun hn f₀ 3 (by omega) (redFun3 hn f₁ x) ≠ x)) ∧
    ((∀ x, redFun3 hn f₁ x ≠ blueFunGe3 hn f₂ 3 (by omega) x) ∧
      (∀ x, redFun3 hn f₁ (blueFunGe3 hn f₂ 3 (by omega) x) ≠ x)) := by
  have hb11 := notMem_badSet_ne hn hf11_bad; have hbs1 := notMem_badSet_ne hn hf1s1_bad
  have hb20 := notMem_badSet_ne hn hf20_bad
  have hk3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rintro (y | ⟨b, k⟩)
  · dsimp only [blackFun, redFun3]; split_ifs <;> simp_all [vtx_eq_iff, h01.1]
  · fin_cases b <;> fin_cases k <;> simp [blackFun, redFun3, hb11.2.2.1.symm, vtx_eq_iff]
  · intro h; dsimp only [redFun3] at h; split_ifs at h <;> first
      | exact h01.2 y (blackFun_eq_inl h)
      | (dsimp only [blackFun] at h; split_ifs at h; simp_all [vtx_eq_iff])
  · cases b <;> rcases hk3 k with rfl | rfl | rfl <;>
      simp [blackFun, redFun3, vtx_eq_iff, hb11.2.1, hb11.2.2.2.2.1]
  · dsimp only [redFun3, blueFunGe3]; split_ifs <;> simp_all [vtx_eq_iff, h12.1]
  · fin_cases b <;> fin_cases k <;> simp [redFun3, blueFunGe3, hb20.2.1.symm]
  · intro h; dsimp only [blueFunGe3] at h; split_ifs at h
    · simp_all [redFun3]
    · simp_all [redFun3]
    · exact h12.2 y (by dsimp only [redFun3] at h; split_ifs at h; simp_all)
  · fin_cases b <;> fin_cases k <;> first
      | (simp [redFun3, blueFunGe3]; done)
      | (simp [redFun3, blueFunGe3, vtx_eq_iff, hbs1.1.symm]; done)
      | (by_cases h : f₂ (vtx hn 0) = f₁.symm (vtx hn 1) <;>
          simp [redFun3, blueFunGe3, h, hb20.2.2.2.2.2, hb20.2.1, hbs1.2.1, hbs1.2.2.2.2.2])

private lemma disj_ge4 {n : ℕ} (hn : 11 ≤ n) (f₀ f₁ f₂ : Equiv.Perm (Fin n))
    (h01 : (∀ x, f₀ x ≠ f₁ x) ∧ (∀ x, f₀ (f₁ x) ≠ x))
    (h12 : (∀ x, f₁ x ≠ f₂ x) ∧ (∀ x, f₁ (f₂ x) ≠ x)) (hf20_bad : f₂ (vtx hn 0) ∉ badSet hn)
    (t : ℕ) (ht : 4 ≤ t) : ((∀ x, blackFun hn f₀ t (by omega) x ≠ redFunGe4 hn f₁ t ht x) ∧
      (∀ x, blackFun hn f₀ t (by omega) (redFunGe4 hn f₁ t ht x) ≠ x)) ∧
    ((∀ x, redFunGe4 hn f₁ t ht x ≠ blueFunGe3 hn f₂ t (by omega) x) ∧
      (∀ x, redFunGe4 hn f₁ t ht (blueFunGe3 hn f₂ t (by omega) x) ≠ x)) := by
  have hb20 := notMem_badSet_ne hn hf20_bad
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rintro (y | ⟨b, k⟩)
  · dsimp only [blackFun, redFunGe4]; split_ifs <;> simp_all [vtx_eq_iff, h01.1]
  · cases b <;> dsimp only [blackFun, redFunGe4] <;> split_ifs <;> simp [vtx_eq_iff]
  · intro h; dsimp only [redFunGe4] at h; split_ifs at h
    · dsimp only [blackFun] at h; split_ifs at h; simp_all [vtx_eq_iff]
    · exact h01.2 y (blackFun_eq_inl h)
  · cases b <;> dsimp only [redFunGe4] <;> split_ifs <;> dsimp only [blackFun] <;>
      split_ifs <;> simp [Fin.ext_iff]; omega
  · dsimp only [redFunGe4, blueFunGe3]; split_ifs <;> simp_all [vtx_eq_iff, h12.1]
  · cases b <;> dsimp only [redFunGe4, blueFunGe3] <;> split_ifs <;> simp [Fin.ext_iff] <;> omega
  · intro h; dsimp only [blueFunGe3] at h; split_ifs at h
    · dsimp only [redFunGe4] at h; split_ifs at h; omega
    · dsimp only [redFunGe4] at h; split_ifs at h
    · exact h12.2 y (by dsimp only [redFunGe4] at h; split_ifs at h; simp_all)
  · cases b <;> dsimp only [blueFunGe3]
    · split_ifs <;> dsimp only [redFunGe4] <;> split_ifs <;> simp [Fin.ext_iff] <;> omega
    · split_ifs
      · simp [redFunGe4, hb20.2.2.2.2.2]
      · dsimp only [redFunGe4]; split_ifs <;> simp [Fin.ext_iff] <;> omega

private lemma pairwise_of_fin3 {V : Type*} (B R L : Equiv.Perm V)
    (hBR : (∀ z, B z ≠ R z) ∧ (∀ z, B (R z) ≠ z)) (hBL : (∀ z, B z ≠ L z) ∧ (∀ z, B (L z) ≠ z))
    (hRL : (∀ z, R z ≠ L z) ∧ (∀ z, R (L z) ≠ z)) : let F : Fin 3 → Equiv.Perm V := ![B, R, L]
    (Pairwise fun i j ↦ ∀ z, F i z ≠ F j z) ∧ (Pairwise fun i j ↦ ∀ z, F i (F j z) ≠ z) := by
  have sym : ∀ {f g : Equiv.Perm V}, (∀ x, f x ≠ g x) ∧ (∀ x, f (g x) ≠ x) →
      (∀ x, g x ≠ f x) ∧ (∀ x, g (f x) ≠ x) :=
    fun h ↦ ⟨fun x e ↦ h.1 x e.symm, fun x e ↦ h.2 _ (congrArg _ e)⟩
  have hRB := sym hBR; have hLB := sym hBL; have hLR := sym hRL
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | exact hBR.1 | exact hBL.1 | exact hRL.1 | exact hRB.1 | exact hLB.1
    | exact hLR.1 | exact hBR.2 | exact hBL.2 | exact hRL.2 | exact hRB.2 | exact hLB.2
    | exact hLR.2

private lemma packing_inl_isNClique {n t : ℕ} (hn : 11 ≤ n)
    (f : Fin 3 → Equiv.Perm (Fin n)) (F : Fin 3 → Equiv.Perm (Fin n ⊕ (Bool × Fin t)))
    (hK5 : (packingGraph (fun i ↦ permGraph (f i))).IsNClique 5 (cliqueK5Set hn))
    (hpres : ∀ i : Fin 3, ∀ x ∈ cliqueK5Set hn, f i x ∈ cliqueK5Set hn →
      F i (Sum.inl x) = Sum.inl (f i x)) :
    (packingGraph (fun i ↦ permGraph (F i))).IsNClique 5
      ((cliqueK5Set hn).map ⟨Sum.inl, Sum.inl_injective⟩) := by
  refine ⟨?_, by simpa using hK5.card_eq⟩
  intro x hx y hy hne
  simp only [coe_map, Function.Embedding.coeFn_mk, Set.mem_image, mem_coe] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨i, hi⟩ := packingGraph_adj.mp (hK5.isClique ha hb fun h ↦ hne (congrArg Sum.inl h))
  refine packingGraph_adj.mpr ⟨i, ⟨hne, ?_⟩⟩
  rcases hi.2 with h | h
  · exact Or.inl (by rw [← h, hpres i a ha (h ▸ hb)])
  · exact Or.inr (by rw [← h, hpres i b hb (h ▸ ha)])

private lemma exists_k5_threePacking_of_base {n : ℕ} (hn : 11 ≤ n) (short : List ℕ)
    (hcard : n = short.sum + 11) (f : Fin 3 → Equiv.Perm (Fin n))
    (h1 : Pairwise fun i j ↦ ∀ x, f i x ≠ f j x) (h2 : Pairwise fun i j ↦ ∀ x, f i (f j x) ≠ x)
    (σ : Fin 3 → TwoFactorVertex short → Fin n) (c : Fin 3 → Fin 11 → Fin n)
    (hσ_inj : ∀ i, Function.Injective (σ i)) (hc_inj : ∀ i, Function.Injective (c i))
    (hσc_disj : ∀ i s k, σ i s ≠ c i k)
    (hσ_step : ∀ i s, f i (σ i s) = σ i (cycleShift short s))
    (hc_step : ∀ i k, f i (c i k) = c i (finShift 11 k))
    (hc0_vals : c 0 0 = vtx hn 2 ∧ c 0 7 = vtx hn 9 ∧ c 0 8 = vtx hn 10 ∧
      c 0 9 = vtx hn 0 ∧ c 0 10 = vtx hn 1)
    (hc1_vals : c 1 0 = vtx hn 2 ∧ c 1 7 = vtx hn 1 ∧ c 1 9 = vtx hn 7 ∧ c 1 10 = vtx hn 10)
    (hc2_vals : c 2 0 = vtx hn 9 ∧ c 2 1 = vtx hn 2 ∧ c 2 2 = vtx hn 0)
    (hf12_bad : f 1 (vtx hn 2) ∉ badSet hn) (hf11_bad : f 1 (vtx hn 1) ∉ badSet hn)
    (hf1s1_bad : (f 1).symm (vtx hn 1) ∉ badSet hn) (hf20_bad : f 2 (vtx hn 0) ∉ badSet hn)
    (hK5 : (packingGraph (fun i ↦ permGraph (f i))).IsNClique 5 (cliqueK5Set hn))
    {x : ℕ} (hx : 11 ≤ x) : ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor (short ++ [x])) H ∧ ¬ (packingGraph H).CliqueFree 5 := by
  have h01 := And.intro (@h1 0 1 (by decide)) (@h2 0 1 (by decide))
  have h12 := And.intro (@h1 1 2 (by decide)) (@h2 1 2 (by decide))
  have h02 := And.intro (@h1 0 2 (by decide)) (@h2 0 2 (by decide))
  have f_step : ∀ {i a b k₁ k₂} (hk₁ : k₁ < 11) (hk₂ : k₂ < 11), c i a = vtx hn k₁ hk₁ →
      c i b = vtx hn k₂ hk₂ → finShift 11 a = b → f i (vtx hn k₁ hk₁) = vtx hn k₂ hk₂ :=
    fun _ _ ha hb hs ↦ by rw [← ha, hc_step, hs, hb]
  have hf01 := f_step _ _ hc0_vals.2.2.2.1 hc0_vals.2.2.2.2 rfl
  have hf17 := f_step _ _ hc1_vals.2.2.1 hc1_vals.2.2.2 rfl
  have hf29 := f_step _ _ hc2_vals.1 hc2_vals.2.1 rfl
  have hdisj_ne : ∀ {y : Fin n}, y ∉ cliqueK5Set hn → ∀ z ∈ cliqueK5Set hn, z ≠ y :=
    fun hy z hz e ↦ hy (e ▸ hz)
  have hnotK5 : vtx hn 0 ∉ cliqueK5Set hn ∧ vtx hn 1 ∉ cliqueK5Set hn ∧
      vtx hn 2 ∉ cliqueK5Set hn ∧ vtx hn 9 ∉ cliqueK5Set hn ∧ vtx hn 10 ∉ cliqueK5Set hn := by
    simp [cliqueK5Set, vtx_eq_iff]
  have hc1_s1 : (f 1).symm (vtx hn 1) = c 1 6 := by
    rw [← hc1_vals.2.1]; exact (Equiv.symm_apply_eq (f 1)).mpr (hc_step 1 6).symm
  have hσ_ne : ∀ i a {k} (hk : k < 11), c i a = vtx hn k hk → ∀ s, σ i s ≠ vtx hn k hk :=
    fun i a _ _ heq s ↦ heq ▸ hσc_disj i s a
  have hf1_not_s1 : ∀ y, f 1 y ∈ cliqueK5Set hn → y ≠ (f 1).symm (vtx hn 1) :=
    fun y hy h ↦ hnotK5.2.1 (by simpa [h] using hy)
  have hL_small_short : ∀ t (ht : 1 ≤ t) s, blueFunSmall hn (f 2) t ht (Sum.inl (σ 2 s)) =
      Sum.inl (σ 2 (cycleShift short s)) :=
    fun t ht s ↦ by simp [blueFunSmall, hσ_ne 2 2 _ hc2_vals.2.2 s, hσ_step 2 s]
  have hL_ge3_short : ∀ t (ht : 3 ≤ t) s, blueFunGe3 hn (f 2) t ht (Sum.inl (σ 2 s)) =
      Sum.inl (σ 2 (cycleShift short s)) := fun t ht s ↦ by
    simp [blueFunGe3, hσ_ne 2 1 _ hc2_vals.2.1 s, hσ_ne 2 2 _ hc2_vals.2.2 s, hσ_step 2 s]
  have hL_small_pres : ∀ t (ht : 1 ≤ t), ∀ y ∈ cliqueK5Set hn, f 2 y ∈ cliqueK5Set hn →
      blueFunSmall hn (f 2) t ht (Sum.inl y) = Sum.inl (f 2 y) :=
    fun t ht y hy _ ↦ by simp [blueFunSmall, hdisj_ne hnotK5.1 y hy]
  have hL_ge3_pres : ∀ t (ht : 3 ≤ t), ∀ y ∈ cliqueK5Set hn, f 2 y ∈ cliqueK5Set hn →
      blueFunGe3 hn (f 2) t ht (Sum.inl y) = Sum.inl (f 2 y) :=
    fun t ht y hy _ ↦ by simp [blueFunGe3, hdisj_ne hnotK5.2.2.1 y hy, hdisj_ne hnotK5.1 y hy]
  let b : Bool := decide ((x - 11) % 2 = 1)
  have hx_eq : x = if b then (11 + 2 * ((x - 11) / 2)) + 1 else 11 + 2 * ((x - 11) / 2) := by
    dsimp only [b]; split_ifs with h <;> simp at h <;> omega
  rw [hx_eq]; generalize (x - 11) / 2 = t₀
  have liftU : ∀ {m₀ : ℕ} {W₀ : Type 0} {H₀ : Fin 3 → SimpleGraph W₀},
      IsThreePacking (twoFactor (short ++ [m₀])) H₀ → ¬ (packingGraph H₀).CliqueFree 5 →
      ∃ (W : Type u) (H : Fin 3 → SimpleGraph W),
        IsThreePacking (twoFactor (short ++ [m₀])) H ∧ ¬ (packingGraph H).CliqueFree 5 := by
    intro m₀ W₀ H₀ hH₀ hk5₀
    let e : W₀ ≃ ULift.{u, 0} W₀ := Equiv.ulift.symm
    refine ⟨ULift.{u, 0} W₀, fun i ↦ (H₀ i).map e.toEmbedding, hH₀.congr_right e,
      fun hcf ↦ hk5₀ fun S hS ↦ ?_⟩
    let φ := packingGraphMapIso H₀ e
    refine hcf (S.map φ.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simp [hS.card_eq]⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact φ.map_rel_iff.mpr (hS.1 ha' hb' fun h ↦ hab (congrArg φ h))
  have runOdd (t : ℕ) (ht : 1 ≤ t) (Rfun Lfun : Fin n ⊕ (Bool × Fin t) → Fin n ⊕ (Bool × Fin t))
      (αR αL : Fin (11 + 2 * t) → Fin 11 ⊕ (Bool × Fin t))
      (hαR_inj : Function.Injective αR) (hαL_inj : Function.Injective αL)
      (hR_short : ∀ s, Rfun (Sum.inl (σ 1 s)) = Sum.inl (σ 1 (cycleShift short s)))
      (hL_short : ∀ s, Lfun (Sum.inl (σ 2 s)) = Sum.inl (σ 2 (cycleShift short s)))
      (hαR_step : ∀ k, Rfun (Sum.map (c 1) id (αR k)) =
        Sum.map (c 1) id (αR (finShift (11 + 2 * t) k)))
      (hαL_step : ∀ k, Lfun (Sum.map (c 2) id (αL k)) =
        Sum.map (c 2) id (αL (finShift (11 + 2 * t) k)))
      (hBRRL : ((∀ z, blackFun hn (f 0) t ht z ≠ Rfun z) ∧
        (∀ z, blackFun hn (f 0) t ht (Rfun z) ≠ z)) ∧
        ((∀ z, Rfun z ≠ Lfun z) ∧ (∀ z, Rfun (Lfun z) ≠ z)))
      (hBL : (∀ z, blackFun hn (f 0) t ht z ≠ Lfun z) ∧
        (∀ z, blackFun hn (f 0) t ht (Lfun z) ≠ z))
      (aR : Fin (11 + 2 * t)) (hαR_a : αR aR = Sum.inl 10) (hαL_0 : αL 0 = Sum.inl 0)
      (pR : Bool × Fin t) (hpR : Rfun (Sum.inl (vtx hn 10)) = Sum.inr pR)
      (hL_9 : Lfun (Sum.inl (vtx hn 9)) = Sum.inl (vtx hn 2))
      (hR_pres : ∀ y ∈ cliqueK5Set hn, f 1 y ∈ cliqueK5Set hn → Rfun (Sum.inl y) = Sum.inl (f 1 y))
      (hL_pres : ∀ y ∈ cliqueK5Set hn, f 2 y ∈ cliqueK5Set hn →
        Lfun (Sum.inl y) = Sum.inl (f 2 y)) : ∃ (W : Type u) (H : Fin 3 → SimpleGraph W),
        IsThreePacking (twoFactor (short ++ [if b then (11 + 2 * t) + 1 else 11 + 2 * t])) H ∧
          ¬ (packingGraph H).CliqueFree 5 := by
    have hcard' : Fintype.card (Fin n ⊕ (Bool × Fin t)) = short.sum + (11 + 2 * t) := by
      simp [Fintype.card_sum, Fintype.card_prod, hcard]; omega
    let σ' : Fin 3 → TwoFactorVertex short → Fin n ⊕ (Bool × Fin t) := fun i s ↦ Sum.inl (σ i s)
    let mkC (i : Fin 3) (α : Fin (11 + 2 * t) → Fin 11 ⊕ (Bool × Fin t)) := Sum.map (c i) id ∘ α
    have mkC_inj : ∀ {i α}, Function.Injective α → Function.Injective (mkC i α) :=
      fun {i _} hα ↦ (Sum.map_injective.mpr ⟨hc_inj i, Function.injective_id⟩).comp hα
    have mkC_disj : ∀ i α s k, σ' i s ≠ mkC i α k := fun i α s k ↦ by
      dsimp only [mkC]; cases hα : α k <;> simp [σ', hα, hσc_disj]
    have hB_short : ∀ s, blackFun hn (f 0) t ht (σ' 0 s) = σ' 0 (cycleShift short s) := fun s ↦ by
      simp [σ', blackFun, hσ_ne 0 10 _ hc0_vals.2.2.2.2 s, hσ_ne 0 7 _ hc0_vals.2.1 s, hσ_step 0 s]
    have hB_long : ∀ k, blackFun hn (f 0) t ht (mkC 0 (blackAlpha t) k) =
        mkC 0 (blackAlpha t) (finShift (11 + 2 * t) k) :=
      black_step hn (f 0) (c 0) (hc_inj 0) (hc_step 0) hc0_vals t ht
    let cB := mkC 0 (blackAlpha t); let cR := mkC 1 αR; let cL := mkC 2 αL
    let B := permOfCycleMap hcard' (blackFun hn (f 0) t ht) (σ' 0) cB
      (Sum.inl_injective.comp (hσ_inj 0)) (mkC_inj (blackAlpha_inj t))
      (mkC_disj 0 (blackAlpha t)) hB_short hB_long
    let R := permOfCycleMap hcard' Rfun (σ' 1) cR (Sum.inl_injective.comp (hσ_inj 1))
      (mkC_inj hαR_inj) (mkC_disj 1 αR) hR_short hαR_step
    let L := permOfCycleMap hcard' Lfun (σ' 2) cL (Sum.inl_injective.comp (hσ_inj 2))
      (mkC_inj hαL_inj) (mkC_disj 2 αL) hL_short hαL_step
    let F : Fin 3 → Equiv.Perm (Fin n ⊕ (Bool × Fin t)) := ![B, R, L]
    obtain ⟨h1', h2'⟩ := pairwise_of_fin3 B R L hBRRL.1 hBL hBRRL.2
    have hc'0 : cB ⟨9 + t, by omega⟩ = Sum.inl (vtx hn 0) := by
      simp [cB, mkC, blackAlpha, show ¬ (9 + t < 8) by omega, show ¬ (9 + t < 8 + t) by omega,
        show 9 + t < 11 + t by omega, hc0_vals.2.2.2.1]
    have hc'1 : cR aR = Sum.inl (vtx hn 10) := by simp [cR, mkC, hαR_a, hc1_vals.2.2.2]
    have hc'2 : cL 0 = Sum.inl (vtx hn 9) := by simp [cL, mkC, hαL_0, hc2_vals.1]
    have hF0 : F 0 (Sum.inl (vtx hn 0)) = Sum.inl (vtx hn 1) := by
      change blackFun hn (f 0) t ht (Sum.inl (vtx hn 0)) = Sum.inl (vtx hn 1)
      simp [blackFun, vtx_eq_iff, hf01]
    have hF1 : F 1 (Sum.inl (vtx hn 10)) = Sum.inr pR := hpR
    have hF2 : F 2 (Sum.inl (vtx hn 9)) = Sum.inl (vtx hn 2) := hL_9
    obtain ⟨W₀, H₀, hH₀, hk5₀⟩ := packWithEvenSubdiv.{0} (by omega : 1 ≤ 11 + 2 * t) hcard' F
      h1' h2' σ' ![cB, cR, cL] (fun i ↦ Sum.inl_injective.comp (hσ_inj i)) (fun i ↦ by
        fin_cases i
        · exact mkC_inj (blackAlpha_inj t)
        · exact mkC_inj hαR_inj
        · exact mkC_inj hαL_inj)
      (fun i s k ↦ by fin_cases i <;> exact mkC_disj _ _ s k)
      (fun i s ↦ by fin_cases i <;> [exact hB_short s; exact hR_short s; exact hL_short s])
      (fun i k ↦ by fin_cases i <;> [exact hB_long k; exact hαR_step k; exact hαL_step k])
      ![⟨9 + t, by omega⟩, aR, 0] (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | simp [hc'0, hc'1, hc'2, hF0, hF1, hF2, vtx_eq_iff])
      ((cliqueK5Set hn).map ⟨Sum.inl, Sum.inl_injective⟩)
      (packing_inl_isNClique hn f F hK5 fun i y hy hfy ↦ by
        fin_cases i
        · change blackFun hn (f 0) t ht (Sum.inl y) = Sum.inl (f 0 y)
          simp [blackFun, hdisj_ne hnotK5.2.1 y hy, hdisj_ne hnotK5.2.2.2.1 y hy]
        · exact hR_pres y hy hfy
        · exact hL_pres y hy hfy)
      (fun i ↦ by
        fin_cases i
        · exact Or.inl (by simp [hc'0, cliqueK5Set, vtx_eq_iff])
        · exact Or.inl (by simp [hc'1, cliqueK5Set, vtx_eq_iff])
        · exact Or.inl (by simp [hc'2, cliqueK5Set, vtx_eq_iff])) b
    exact liftU hH₀ hk5₀
  rcases (show t₀ = 0 ∨ t₀ = 1 ∨ t₀ = 2 ∨ t₀ = 3 ∨ 4 ≤ t₀ by omega) with
    rfl | rfl | rfl | rfl | ht4
  · obtain ⟨W₀, H₀, hH₀, hk5₀⟩ := packWithEvenSubdiv.{0} (by omega : 1 ≤ 11) (by simpa using hcard)
      f h1 h2 σ c hσ_inj hc_inj hσc_disj hσ_step hc_step ![9, 9, 0] (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
          simp [hc0_vals.2.2.2.1, hc1_vals.2.2.1, hc2_vals.1, hf01, hf17, hf29, vtx_eq_iff])
      (cliqueK5Set hn) hK5 (fun i ↦ by
        fin_cases i
        · exact Or.inl (by simp [hc0_vals.2.2.2.1, cliqueK5Set, vtx_eq_iff])
        · exact Or.inr (by simp [hc1_vals.2.2.1, hf17, cliqueK5Set, vtx_eq_iff])
        · exact Or.inl (by simp [hc2_vals.1, cliqueK5Set, vtx_eq_iff])) b
    exact liftU hH₀ hk5₀
  · exact runOdd 1 (by omega) (redFun1 hn (f 1)) (blueFunSmall hn (f 2) 1 (by omega)) redAlpha1
      (blueAlphaSmall 1) redAlpha1_inj (blueAlphaSmall_inj 1)
      (fun s ↦ by simp [redFun1, hσ_ne 1 9 _ hc1_vals.2.2.1 s, hσ_ne 1 0 _ hc1_vals.1 s,
        hσ_ne 1 10 _ hc1_vals.2.2.2 s, hσ_step 1 s]) (hL_small_short 1 (by omega))
      (red_step1 hn (f 1) (c 1) (hc_inj 1) (hc_step 1) hc1_vals)
      (blue_step_small hn (f 2) (c 2) (hc_inj 2) (hc_step 2) hc2_vals 1 (by omega))
      (disj_t1 hn (f 0) (f 1) (f 2) h01 h12 (f_step _ _ hc0_vals.2.1 hc0_vals.2.2.1 rfl)
        (f_step _ _ hc0_vals.2.2.1 hc0_vals.2.2.2.1 rfl) hf29
        (f_step _ _ hc2_vals.2.1 hc2_vals.2.2 rfl) hf12_bad hf20_bad)
      (disj_black_blueSmall hn (f 0) (f 2) h02 hf20_bad 1 (by omega)) 1 rfl rfl (false, 0)
      (by simp [redFun1, vtx_eq_iff]) (by simp [blueFunSmall, vtx_eq_iff, hf29]) (fun y hy hfy ↦ by
        have h7 : y ≠ vtx hn 7 := fun h ↦ hnotK5.2.2.2.2 (by simpa [h, hf17] using hfy)
        simp [redFun1, h7, hdisj_ne hnotK5.2.2.1 y hy, hdisj_ne hnotK5.2.2.2.2 y hy])
      (hL_small_pres 1 (by omega))
  · exact runOdd 2 (by omega) (redFun2 hn (f 1)) (blueFunSmall hn (f 2) 2 (by omega)) redAlpha2
      (blueAlphaSmall 2) redAlpha2_inj (blueAlphaSmall_inj 2)
      (fun s ↦ by simp [redFun2, hσ_ne 1 10 _ hc1_vals.2.2.2 s, hσ_ne 1 7 _ hc1_vals.2.1 s,
        hσ_ne 1 0 _ hc1_vals.1 s,
        show σ 1 s ≠ (f 1).symm (vtx hn 1) by rw [hc1_s1]; exact hσc_disj 1 s 6, hσ_step 1 s])
      (hL_small_short 2 (by omega)) (red_step2 hn (f 1) (c 1) (hc_inj 1) (hc_step 1) hc1_vals)
      (blue_step_small hn (f 2) (c 2) (hc_inj 2) (hc_step 2) hc2_vals 2 (by omega))
      (disj_t2 hn (f 0) (f 1) (f 2) h01 h12 hf12_bad hf11_bad hf1s1_bad hf20_bad)
      (disj_black_blueSmall hn (f 0) (f 2) h02 hf20_bad 2 (by omega)) 11 (by decide) rfl (true, 1)
      (by simp [redFun2]) (by simp [blueFunSmall, vtx_eq_iff, hf29]) (fun y hy hfy ↦ by
        simp [redFun2, hf1_not_s1 y hfy, hdisj_ne hnotK5.2.2.2.2 y hy,
          hdisj_ne hnotK5.2.1 y hy, hdisj_ne hnotK5.2.2.1 y hy]) (hL_small_pres 2 (by omega))
  · exact runOdd 3 (by omega) (redFun3 hn (f 1)) (blueFunGe3 hn (f 2) 3 (by omega)) redAlpha3
      (blueAlphaGe3 3 (by omega)) redAlpha3_inj (blueAlphaGe3_inj 3 (by omega))
      (fun s ↦ by simp [redFun3, hσ_ne 1 10 _ hc1_vals.2.2.2 s, hσ_ne 1 7 _ hc1_vals.2.1 s,
        show σ 1 s ≠ (f 1).symm (vtx hn 1) by rw [hc1_s1]; exact hσc_disj 1 s 6, hσ_step 1 s])
      (hL_ge3_short 3 (by omega)) (red_step3 hn (f 1) (c 1) (hc_inj 1) (hc_step 1) hc1_vals)
      (blue_step_ge3 hn (f 2) (c 2) (hc_inj 2) (hc_step 2) hc2_vals 3 (by omega))
      (disj_t3 hn (f 0) (f 1) (f 2) h01 h12 hf11_bad hf1s1_bad hf20_bad)
      (disj_black_blueGe3 hn (f 0) (f 2) h02 hf20_bad 3 (by omega)) 10 (by decide) rfl (false, 0)
      (by simp [redFun3]) (by simp [blueFunGe3, vtx_eq_iff, hf29]) (fun y hy hfy ↦ by
        simp [redFun3, hf1_not_s1 y hfy, hdisj_ne hnotK5.2.2.2.2 y hy, hdisj_ne hnotK5.2.1 y hy])
      (hL_ge3_pres 3 (by omega))
  · exact runOdd t₀ (by omega) (redFunGe4 hn (f 1) t₀ ht4) (blueFunGe3 hn (f 2) t₀ (by omega))
      (redAlphaGe4 t₀) (blueAlphaGe3 t₀ (by omega)) (redAlphaGe4_inj t₀)
      (blueAlphaGe3_inj t₀ (by omega))
      (fun s ↦ by simp [redFunGe4, hσ_ne 1 10 _ hc1_vals.2.2.2 s, hσ_step 1 s])
      (hL_ge3_short t₀ (by omega))
      (red_step_ge4 hn (f 1) (c 1) (hc_inj 1) (hc_step 1) ⟨hc1_vals.1, hc1_vals.2.2.2⟩ t₀ ht4)
      (blue_step_ge3 hn (f 2) (c 2) (hc_inj 2) (hc_step 2) hc2_vals t₀ (by omega))
      (disj_ge4 hn (f 0) (f 1) (f 2) h01 h12 hf20_bad t₀ ht4)
      (disj_black_blueGe3 hn (f 0) (f 2) h02 hf20_bad t₀ (by omega)) ⟨10, by omega⟩
      (by simp [redAlphaGe4]) (by simp [blueAlphaGe3]) (false, ⟨0, by omega⟩)
      (by simp [redFunGe4]) (by simp [blueFunGe3, vtx_eq_iff, hf29])
      (fun y hy _ ↦ by simp [redFunGe4, hdisj_ne hnotK5.2.2.2.2 y hy]) (hL_ge3_pres t₀ (by omega))

end OddExtensions

section FiveFamilies

private def nextInAux {n : ℕ} (head x : Fin n) : List (Fin n) → Option (Fin n)
  | [] => none
  | [a] => if a = x then some head else none
  | a :: b :: rest => if a = x then some b else nextInAux head x (b :: rest)

private def nextInCycle {n : ℕ} : List (Fin n) → Fin n → Option (Fin n)
  | [] => fun _ ↦ none
  | a :: rest => fun x ↦ nextInAux a x (a :: rest)

private def nextInCycles {n : ℕ} : List (List (Fin n)) → Fin n → Fin n
  | [] => id
  | c :: cs => fun x ↦ (nextInCycle c x).getD (nextInCycles cs x)

private def cyclesEmb {n : ℕ} : (cs : List (List (Fin n))) →
    TwoFactorVertex (cs.map List.length) → Fin n
  | [] => fun x ↦ x.elim
  | c :: cs => fun x ↦ match x with
    | Sum.inl i => c[i.val]'(i.isLt)
    | Sum.inr y => cyclesEmb cs y

private def nthVtx {n : ℕ} (hn : 11 ≤ n) (L : List (Fin n)) (k : ℕ) : Fin n :=
  L.getD k ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩

private def nodupFinBool {n : ℕ} : List (Fin n) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupFinBool xs

private lemma nodupFinBool_iff {n : ℕ} (l : List (Fin n)) :
    nodupFinBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupFinBool]
  | cons x xs ih => simp [nodupFinBool, List.nodup_cons, ih]

private lemma injOn_of_nodup_map {α β : Type*} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, ha, _, _, _ => by simp at ha
  | _ :: _, h, a, ha, b, hb, hab => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> [rfl;
      exact absurd ⟨b, hb, hab.symm⟩ h.1; exact absurd ⟨a, ha, hab⟩ h.1;
      exact injOn_of_nodup_map f h.2 a ha b hb hab]

private def allTwoFactor : (L : List ℕ) → List (TwoFactorVertex L)
  | [] => []
  | m :: ms => (List.finRange m).map Sum.inl ++ (allTwoFactor ms).map Sum.inr

private lemma mem_allTwoFactor : ∀ (L : List ℕ) (x : TwoFactorVertex L), x ∈ allTwoFactor L
  | [], x => x.elim
  | _ :: _, Sum.inl i => List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  | _ :: ms, Sum.inr y =>
    List.mem_append_right _ (List.mem_map.mpr ⟨y, mem_allTwoFactor ms y, rfl⟩)

private lemma cyclesEmb_props {n : ℕ} {c : List (List (Fin n))} {short : List ℕ}
    (h : c.map List.length = short) {f : Fin n → Fin n} {g : Fin 11 → Fin n}
    (hnodup : ((allTwoFactor (c.map List.length)).map (cyclesEmb c)).Nodup)
    (hdisj : ∀ s ∈ allTwoFactor (c.map List.length), ∀ k : Fin 11, cyclesEmb c s ≠ g k)
    (hstep : ∀ s ∈ allTwoFactor (c.map List.length),
      f (cyclesEmb c s) = cyclesEmb c (cycleShift (c.map List.length) s)) :
    let σ : TwoFactorVertex short → Fin n := fun s ↦
      cyclesEmb c (cast (congrArg TwoFactorVertex h.symm) s)
    Function.Injective σ ∧ (∀ s k, σ s ≠ g k) ∧ ∀ s, f (σ s) = σ (cycleShift short s) := by
  subst h; exact ⟨fun s₁ s₂ ↦ injOn_of_nodup_map _ hnodup s₁ (mem_allTwoFactor _ s₁) s₂
    (mem_allTwoFactor _ s₂), fun s ↦ hdisj s (mem_allTwoFactor _ s),
    fun s ↦ hstep s (mem_allTwoFactor _ s)⟩

private def validBaseBool {n : ℕ} (hn : 11 ≤ n) (short : List ℕ)
    (cs : Fin 3 → List (List (Fin n))) (long : Fin 3 → List (Fin n)) : Bool :=
  let fin3 := List.finRange 3; let fin11 := List.finRange 11
  let finN := List.finRange n; let fin5 := List.finRange 5
  let notBad (x : Fin n) : Bool := ([0, 1, 2, 7, 9, 10] : List ℕ).all fun k ↦ x.val != k
  n == short.sum + 11 && fin3.all (fun i ↦ (cs i).map List.length == short) &&
  fin3.all (fun i ↦ finN.all fun x ↦
    nextInCycles ((long i :: cs i).map List.reverse) (nextInCycles (long i :: cs i) x) == x &&
    nextInCycles (long i :: cs i)
      (nextInCycles ((long i :: cs i).map List.reverse) x) == x) &&
  fin3.all (fun i ↦ fin3.all fun j ↦ i == j || finN.all fun x ↦
    nextInCycles (long i :: cs i) x != nextInCycles (long j :: cs j) x &&
    nextInCycles (long i :: cs i) (nextInCycles (long j :: cs j) x) != x) &&
  fin3.all (fun i ↦
    let verts := allTwoFactor ((cs i).map List.length)
    nodupFinBool (verts.map (cyclesEmb (cs i))) &&
    nodupFinBool (fin11.map fun k ↦ nthVtx hn (long i) k.val) &&
    verts.all (fun s ↦ fin11.all fun k ↦ cyclesEmb (cs i) s != nthVtx hn (long i) k.val) &&
    verts.all (fun s ↦ nextInCycles (long i :: cs i) (cyclesEmb (cs i) s) ==
      cyclesEmb (cs i) (cycleShift ((cs i).map List.length) s)) &&
    fin11.all (fun k ↦ nextInCycles (long i :: cs i) (nthVtx hn (long i) k.val) ==
      nthVtx hn (long i) (finShift 11 k).val)) &&
  (nthVtx hn (long 0) 0 == vtx hn 2 && (nthVtx hn (long 0) 7 == vtx hn 9 &&
    (nthVtx hn (long 0) 8 == vtx hn 10 &&
      (nthVtx hn (long 0) 9 == vtx hn 0 && nthVtx hn (long 0) 10 == vtx hn 1)))) &&
  (nthVtx hn (long 1) 0 == vtx hn 2 && (nthVtx hn (long 1) 7 == vtx hn 1 &&
    (nthVtx hn (long 1) 9 == vtx hn 7 && nthVtx hn (long 1) 10 == vtx hn 10))) &&
  (nthVtx hn (long 2) 0 == vtx hn 9 &&
    (nthVtx hn (long 2) 1 == vtx hn 2 && nthVtx hn (long 2) 2 == vtx hn 0)) &&
  (notBad (nextInCycles (long 1 :: cs 1) (vtx hn 2)) &&
    (notBad (nextInCycles (long 1 :: cs 1) (vtx hn 1)) &&
      (notBad (nextInCycles ((long 1 :: cs 1).map List.reverse) (vtx hn 1)) &&
        notBad (nextInCycles (long 2 :: cs 2) (vtx hn 0))))) &&
  fin5.all (fun a ↦ fin5.all fun b ↦ a == b || fin3.any fun i ↦
    let va : Fin n := ⟨a.val + 4, by omega⟩; let vb : Fin n := ⟨b.val + 4, by omega⟩
    nextInCycles (long i :: cs i) va == vb || nextInCycles (long i :: cs i) vb == va)

private lemma exists_k5_threePacking_of_cycles {n : ℕ} (hn : 11 ≤ n) (short : List ℕ)
    (cs : Fin 3 → List (List (Fin n))) (long : Fin 3 → List (Fin n))
    (hvalid : validBaseBool hn short cs long = true) {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor (short ++ [x])) H ∧ ¬ (packingGraph H).CliqueFree 5 := by
  simp only [validBaseBool, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, true_and, beq_iff_eq, bne_iff_ne,
    nodupFinBool_iff] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcard, hlen⟩, hinv⟩, h12⟩, hmaps⟩, hc0⟩, hc1⟩, hc2⟩, hbad⟩, hK5⟩
  let f : Fin 3 → Equiv.Perm (Fin n) := fun i ↦
    ⟨nextInCycles (long i :: cs i), nextInCycles ((long i :: cs i).map List.reverse),
      fun y ↦ (hinv i y).1, fun y ↦ (hinv i y).2⟩
  let σ : Fin 3 → TwoFactorVertex short → Fin n := fun i s ↦
    cyclesEmb (cs i) (cast (congrArg TwoFactorVertex (hlen i).symm) s)
  have hp := fun i ↦ cyclesEmb_props (hlen i) (f := f i) (g := fun k ↦ nthVtx hn (long i) k.val)
    (hmaps i).1.1.1.1 (hmaps i).1.1.2 (hmaps i).1.2
  have toBad : ∀ {y : Fin n},
      (∀ k ∈ ([0, 1, 2, 7, 9, 10] : List ℕ), y.val ≠ k) → y ∉ badSet hn := fun hy hm ↦ by
    simp only [badSet, mem_insert, mem_singleton, vtx, Fin.ext_iff] at hm
    rcases hm with h | h | h | h | h | h <;> simp [h] at hy
  have hmemK5 : ∀ z ∈ cliqueK5Set hn, ∃ a : Fin 5, z = ⟨a.val + 4, by omega⟩ := fun z hz ↦ by
    simp only [cliqueK5Set, mem_insert, mem_singleton, vtx] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]
  refine exists_k5_threePacking_of_base.{u} hn short hcard f
    (fun i j hij y ↦ ((h12 i j).resolve_left hij y).1)
    (fun i j hij y ↦ ((h12 i j).resolve_left hij y).2) σ (fun i k ↦ nthVtx hn (long i) k.val)
    (fun i ↦ (hp i).1) (fun i k₁ k₂ ↦ injOn_of_nodup_map (fun k : Fin 11 ↦ nthVtx hn (long i) k.val)
      (hmaps i).1.1.1.2 k₁ (List.mem_finRange k₁) k₂ (List.mem_finRange k₂))
    (fun i ↦ (hp i).2.1) (fun i ↦ (hp i).2.2) (fun i ↦ (hmaps i).2) hc0 hc1 hc2 (toBad hbad.1)
    (toBad hbad.2.1) (toBad hbad.2.2.1) (toBad hbad.2.2.2) ⟨fun a ha b hb hab ↦ by
      obtain ⟨a', rfl⟩ := hmemK5 a ha; obtain ⟨b', rfl⟩ := hmemK5 b hb
      obtain ⟨i, hi⟩ := (hK5 a' b').resolve_left (fun h ↦ hab (by subst h; rfl))
      exact packingGraph_adj.mpr ⟨i, hab, hi⟩,
     by rw [cliqueK5Set, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_insert_of_notMem, card_singleton] <;> simp [vtx_eq_iff]⟩ hx

public section

/-- `K_5`-containing three-packing for `C_3 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5_threePacking_C3_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [3, x]) H ∧ ¬ (packingGraph H).CliqueFree 5 :=
  exists_k5_threePacking_of_cycles (n := 14) (by decide) [3]
    ![[[11, 12, 13]], [[0, 3, 9]], [[1, 11, 10]]]
    ![[2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1], [2, 12, 4, 8, 5, 11, 6, 1, 13, 7, 10],
      [9, 2, 0, 12, 3, 5, 7, 4, 6, 8, 13]] (by decide) hx

/-- `K_5`-containing three-packing for `C_4 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5_threePacking_C4_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [4, x]) H ∧ ¬ (packingGraph H).CliqueFree 5 :=
  exists_k5_threePacking_of_cycles (n := 15) (by decide) [4]
    ![[[11, 12, 13, 14]], [[0, 3, 6, 9]], [[1, 11, 13, 10]]]
    ![[2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1], [2, 11, 4, 8, 5, 14, 12, 1, 13, 7, 10],
      [9, 2, 0, 12, 3, 5, 7, 4, 6, 8, 14]] (by decide) hx

/-- `K_5`-containing three-packing for `C_5 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5_threePacking_C5_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [5, x]) H ∧ ¬ (packingGraph H).CliqueFree 5 :=
  exists_k5_threePacking_of_cycles (n := 16) (by decide) [5]
    ![[[11, 15, 14, 13, 12]], [[0, 3, 12, 6, 9]], [[1, 15, 12, 14, 10]]]
    ![[2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1], [2, 15, 4, 8, 5, 11, 13, 1, 14, 7, 10],
      [9, 2, 0, 13, 3, 5, 7, 4, 6, 8, 11]] (by decide) hx

/-- `K_5`-containing three-packing for `C_6 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5_threePacking_C6_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [6, x]) H ∧ ¬ (packingGraph H).CliqueFree 5 :=
  exists_k5_threePacking_of_cycles (n := 17) (by decide) [6]
    ![[[11, 16, 15, 14, 13, 12]], [[0, 3, 12, 15, 6, 9]], [[1, 15, 13, 11, 14, 10]]]
    ![[2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1], [2, 11, 4, 8, 5, 16, 13, 1, 14, 7, 10],
      [9, 2, 0, 16, 3, 5, 7, 4, 6, 8, 12]] (by decide) hx

/-- `K_5`-containing three-packing for `2C_3 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5_threePacking_two_C3_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [3, 3, x]) H ∧ ¬ (packingGraph H).CliqueFree 5 :=
  exists_k5_threePacking_of_cycles (n := 17) (by decide) [3, 3]
    ![[[11, 12, 13], [14, 16, 15]], [[0, 3, 9], [6, 12, 14]], [[1, 13, 14], [10, 15, 12]]]
    ![[2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1], [2, 11, 4, 8, 5, 13, 16, 1, 15, 7, 10],
      [9, 2, 0, 11, 3, 5, 7, 4, 6, 8, 16]] (by decide) hx

end

end FiveFamilies

end Papers.arxiv_2403_11721
