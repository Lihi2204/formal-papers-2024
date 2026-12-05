module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DensityRestoring

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol Preprocessing into `γ`-Subcube-Like Protocols

This module formalizes Section 5.3 (Algorithm 1 `alg:main`, Lemma `lem: fixed equal cc`, and
Corollary `cor:preproc`, `main.tex:793-874`) of *Quantum Communication Advantage in TFNP*
(`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.SubcubeLikeTree.truncateCost`: cost truncation replacing branches
  exceeding a remaining communication budget `rem` with `abort` (`⊥`), preserving Kraft validity.

## Main results

* `Papers.arxiv_2411_03296.exists_subcubeLikeTree_of_protocol`: Algorithm 1 (`alg:main`) with
  exact potential bound `(1 - γ) * E[bitCost(T)] ≤ Φ(X, Y, I, J) + (3 + 2 / ln 2) * p.depth`.
* `Papers.arxiv_2411_03296.protocol_preprocessing`: Corollary `cor:preproc` converting any
  deterministic protocol into a Kraft-valid `γ`-subcube-like protocol of worst-case cost
  `⌈((3 + 2 / ln 2) / (1 - γ)) * p.depth / ε⌉₊` with error increase at most `ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal

/-! ### 3. Cost truncation and Algorithm 1 (`alg:main`, `lem: fixed equal cc`, `cor:preproc`) -/

section ProtocolPreprocessing

variable {ιA ιB O : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] {γ : ℝ}

/-- Transport a `SubcubeLikeTree` across an equality of its `X`-set. -/
def SubcubeLikeTree.castX {X₁ X₂ : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (hX : X₁ = X₂) (T : SubcubeLikeTree γ O X₁ Y I J) :
    SubcubeLikeTree γ O X₂ Y I J :=
  hX ▸ T

/-- Transport a `SubcubeLikeTree` across an equality of its `Y`-set. -/
def SubcubeLikeTree.castY {X : Finset (ιA → Bool)} {Y₁ Y₂ : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (hY : Y₁ = Y₂) (T : SubcubeLikeTree γ O X Y₁ I J) :
    SubcubeLikeTree γ O X Y₂ I J :=
  hY ▸ T

@[simp]
theorem SubcubeLikeTree.run_castX {X₁ X₂ : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (hX : X₁ = X₂) (T : SubcubeLikeTree γ O X₁ Y I J)
    (x : ιA → Bool) (y : ιB → Bool) :
    (T.castX hX).run x y = T.run x y := by
  subst hX; rfl

@[simp]
theorem SubcubeLikeTree.run_castY {X : Finset (ιA → Bool)} {Y₁ Y₂ : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (hY : Y₁ = Y₂) (T : SubcubeLikeTree γ O X Y₁ I J)
    (x : ιA → Bool) (y : ιB → Bool) :
    (T.castY hY).run x y = T.run x y := by
  subst hY; rfl

@[simp]
theorem SubcubeLikeTree.toVarProtocol_castX {X₁ X₂ : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (hX : X₁ = X₂) (T : SubcubeLikeTree γ O X₁ Y I J) :
    (T.castX hX).toVarProtocol = T.toVarProtocol := by
  subst hX; rfl

@[simp]
theorem SubcubeLikeTree.toVarProtocol_castY {X : Finset (ιA → Bool)} {Y₁ Y₂ : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (hY : Y₁ = Y₂) (T : SubcubeLikeTree γ O X Y₁ I J) :
    (T.castY hY).toVarProtocol = T.toVarProtocol := by
  subst hY; rfl

private theorem kraft_truncate_sum_le {k : ℕ} (len : Fin k → ℕ) (rem : ℕ)
    (hK : ∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ)) ≤ 1)
    (hnot : ¬∀ m : Fin k, len m ≤ rem) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin k => len m ≤ rem),
        (2 : ℝ) ^ (-(len m : ℝ))) + (2 : ℝ) ^ (-(rem : ℝ)) ≤ 1 := by
  set S : Finset (Fin k) := Finset.univ.filter fun m => len m ≤ rem
  push Not at hnot
  obtain ⟨m₀, hm₀⟩ := hnot
  have hm₀_not : m₀ ∉ S := by simp [S]; omega
  have hstrict : ∑ m ∈ S, (2 : ℝ) ^ (-(len m : ℝ)) < 1 := by
    have hadd :
        (∑ m ∈ S, (2 : ℝ) ^ (-(len m : ℝ))) + (2 : ℝ) ^ (-(len m₀ : ℝ)) ≤
          ∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ)) := by
      rw [add_comm, ← Finset.sum_insert (f := fun m : Fin k => (2 : ℝ) ^ (-(len m : ℝ))) hm₀_not]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(len m₀ : ℝ)) := by positivity
    linarith
  have h2rem : (0 : ℝ) < (2 : ℝ) ^ rem := by positivity
  have hnat_eq :
      (∑ m ∈ S, (2 : ℝ) ^ (-(len m : ℝ))) * (2 : ℝ) ^ rem =
        ((∑ m ∈ S, 2 ^ (rem - len m) : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle : len m ≤ rem := (Finset.mem_filter.mp hm).2
    rw [← Real.rpow_natCast (2 : ℝ) rem, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ), Nat.cast_sub hle]
    congr 1; ring
  have hlt_nat : ∑ m ∈ S, 2 ^ (rem - len m) < 2 ^ rem := by
    have h1 : ((∑ m ∈ S, 2 ^ (rem - len m) : ℕ) : ℝ) < ((2 ^ rem : ℕ) : ℝ) := by
      rw [← hnat_eq, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith
    exact Nat.cast_lt.mp h1
  have hle_real : ((∑ m ∈ S, 2 ^ (rem - len m) : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ rem := by
    exact_mod_cast (show (∑ m ∈ S, 2 ^ (rem - len m)) + 1 ≤ 2 ^ rem by omega)
  have hinv : (2 : ℝ) ^ (-(rem : ℝ)) * (2 : ℝ) ^ rem = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) rem, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      neg_add_cancel, Real.rpow_zero]
  nlinarith

private def SubcubeLikeTree.castI {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I I' : Finset ιA} {J : Finset ιB} (h : I = I')
    (T : SubcubeLikeTree γ O X Y I J) : SubcubeLikeTree γ O X Y I' J :=
  h ▸ T

private def SubcubeLikeTree.castJ {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J J' : Finset ιB} (h : J = J')
    (T : SubcubeLikeTree γ O X Y I J) : SubcubeLikeTree γ O X Y I J' :=
  h ▸ T

@[simp]
private theorem SubcubeLikeTree.toVarProtocol_castI {X : Finset (ιA → Bool)}
    {Y : Finset (ιB → Bool)} {I I' : Finset ιA} {J : Finset ιB} (h : I = I')
    (T : SubcubeLikeTree γ O X Y I J) :
    (T.castI h).toVarProtocol = T.toVarProtocol := by
  subst h; rfl

@[simp]
private theorem SubcubeLikeTree.toVarProtocol_castJ {X : Finset (ιA → Bool)}
    {Y : Finset (ιB → Bool)} {I : Finset ιA} {J J' : Finset ιB} (h : J = J')
    (T : SubcubeLikeTree γ O X Y I J) :
    (T.castJ h).toVarProtocol = T.toVarProtocol := by
  subst h; rfl

@[simp]
private theorem SubcubeLikeTree.run_castI {X : Finset (ιA → Bool)}
    {Y : Finset (ιB → Bool)} {I I' : Finset ιA} {J : Finset ιB} (h : I = I')
    (T : SubcubeLikeTree γ O X Y I J) (x : ιA → Bool) (y : ιB → Bool) :
    (T.castI h).run x y = T.run x y := by
  subst h; rfl

@[simp]
private theorem SubcubeLikeTree.run_castJ {X : Finset (ιA → Bool)}
    {Y : Finset (ιB → Bool)} {I : Finset ιA} {J J' : Finset ιB} (h : J = J')
    (T : SubcubeLikeTree γ O X Y I J) (x : ιA → Bool) (y : ιB → Bool) :
    (T.castJ h).run x y = T.run x y := by
  subst h; rfl

/-- Truncate a `SubcubeLikeTree` to worst-case communication cost at most `rem` by collapsing all
branches that would exceed the remaining budget `rem` into an `abort` (`⊥`) branch of length `rem`,
preserving Kraft validity (`cor:preproc`). -/
def SubcubeLikeTree.truncateCost (rem : ℕ) {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} :
    SubcubeLikeTree γ O X Y I J → SubcubeLikeTree γ O X Y I J
  | .abort => .abort
  | .output z h => .output z h
  | .alice msg len hnode I' hmono next =>
      if ∀ m, len m ≤ rem then
        .alice msg len hnode I' hmono fun m => (next m).truncateCost (rem - len m)
      else
        let S : Finset (Fin _) := Finset.univ.filter fun m => len m ≤ rem
        let e : Fin S.card ≃ {m // m ∈ S} := S.equivFin.symm
        let msg' : (ιA → Bool) → Fin (S.card + 1) := fun x =>
          if h : msg x ∈ S then (e.symm ⟨msg x, h⟩).castSucc else Fin.last S.card
        let len' : Fin (S.card + 1) → ℕ := Fin.lastCases rem fun i => len (e i).1
        let I'' : Fin (S.card + 1) → Finset ιA := Fin.lastCases I fun i => I' (e i).1
        .alice msg' len' hnode I''
          (Fin.lastCases (motive := fun j => I ⊆ I'' j)
            (by simp only [I'', Fin.lastCases_last]; exact Finset.Subset.refl I)
            (fun i => by simp only [I'', Fin.lastCases_castSucc]; exact hmono (e i).1))
          (Fin.lastCases
            (motive := fun j => SubcubeLikeTree γ O (X.filter fun x => msg' x = j) Y (I'' j) J)
            .abort
            (fun i =>
              (((next (e i).1).truncateCost (rem - len (e i).1)).castX (by
                ext x
                simp only [Finset.mem_filter, msg']
                constructor
                · rintro ⟨hx, h⟩
                  have hs : msg x ∈ S := h ▸ (e i).2
                  simp only [hs, ↓reduceDIte]
                  have hsub : (⟨msg x, hs⟩ : {m // m ∈ S}) = e i := Subtype.ext h
                  rw [hsub, e.symm_apply_apply]
                  exact ⟨hx, rfl⟩
                · rintro ⟨hx, h⟩
                  refine ⟨hx, ?_⟩
                  split_ifs at h with hs
                  · have h1 := Fin.castSucc_injective _ h
                    exact congrArg Subtype.val (e.symm_apply_eq.mp h1)
                  · exact absurd h (Fin.castSucc_ne_last _).symm)).castI
                (by simp [I''])))
  | .bob msg len hnode J' hmono next =>
      if ∀ m, len m ≤ rem then
        .bob msg len hnode J' hmono fun m => (next m).truncateCost (rem - len m)
      else
        let S : Finset (Fin _) := Finset.univ.filter fun m => len m ≤ rem
        let e : Fin S.card ≃ {m // m ∈ S} := S.equivFin.symm
        let msg' : (ιB → Bool) → Fin (S.card + 1) := fun y =>
          if h : msg y ∈ S then (e.symm ⟨msg y, h⟩).castSucc else Fin.last S.card
        let len' : Fin (S.card + 1) → ℕ := Fin.lastCases rem fun i => len (e i).1
        let J'' : Fin (S.card + 1) → Finset ιB := Fin.lastCases J fun i => J' (e i).1
        .bob msg' len' hnode J''
          (Fin.lastCases (motive := fun j => J ⊆ J'' j)
            (by simp only [J'', Fin.lastCases_last]; exact Finset.Subset.refl J)
            (fun i => by simp only [J'', Fin.lastCases_castSucc]; exact hmono (e i).1))
          (Fin.lastCases
            (motive := fun j => SubcubeLikeTree γ O X (Y.filter fun y => msg' y = j) I (J'' j))
            .abort
            (fun i =>
              (((next (e i).1).truncateCost (rem - len (e i).1)).castY (by
                ext y
                simp only [Finset.mem_filter, msg']
                constructor
                · rintro ⟨hy, h⟩
                  have hs : msg y ∈ S := h ▸ (e i).2
                  simp only [hs, ↓reduceDIte]
                  have hsub : (⟨msg y, hs⟩ : {m // m ∈ S}) = e i := Subtype.ext h
                  rw [hsub, e.symm_apply_apply]
                  exact ⟨hy, rfl⟩
                · rintro ⟨hy, h⟩
                  refine ⟨hy, ?_⟩
                  split_ifs at h with hs
                  · have h1 := Fin.castSucc_injective _ h
                    exact congrArg Subtype.val (e.symm_apply_eq.mp h1)
                  · exact absurd h (Fin.castSucc_ne_last _).symm)).castJ
                (by simp [J''])))

theorem SubcubeLikeTree.maxCost_truncateCost_le {X : Finset (ιA → Bool)}
    {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB}
    (T : SubcubeLikeTree γ O X Y I J) (rem : ℕ) :
    (T.truncateCost rem).toVarProtocol.maxCost ≤ rem := by
  induction T generalizing rem with
  | abort => simp [truncateCost]
  | output _ _ => simp [truncateCost]
  | alice msg len hnode I' hmono next ih =>
    unfold truncateCost
    split_ifs with hfull
    · simp only [toVarProtocol_alice, VarProtocol.maxCost_alice]
      refine Finset.sup_le fun m _ => ?_
      have h1 := hfull m
      have h2 := ih m (rem - len m)
      omega
    · simp only [toVarProtocol_alice, VarProtocol.maxCost_alice]
      refine Finset.sup_le fun j _ => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp only [Fin.lastCases_castSucc, toVarProtocol_castI, toVarProtocol_castX]
        set m₀ := (((Finset.univ.filter fun m => len m ≤ rem).equivFin.symm) i).1
        have h1 : len m₀ ≤ rem :=
          (Finset.mem_filter.mp (((Finset.univ.filter fun m => len m ≤ rem).equivFin.symm) i).2).2
        have h2 := ih m₀ (rem - len m₀)
        omega
  | bob msg len hnode J' hmono next ih =>
    unfold truncateCost
    split_ifs with hfull
    · simp only [toVarProtocol_bob, VarProtocol.maxCost_bob]
      refine Finset.sup_le fun m _ => ?_
      have h1 := hfull m
      have h2 := ih m (rem - len m)
      omega
    · simp only [toVarProtocol_bob, VarProtocol.maxCost_bob]
      refine Finset.sup_le fun j _ => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp only [Fin.lastCases_castSucc, toVarProtocol_castJ, toVarProtocol_castY]
        set m₀ := (((Finset.univ.filter fun m => len m ≤ rem).equivFin.symm) i).1
        have h1 : len m₀ ≤ rem :=
          (Finset.mem_filter.mp (((Finset.univ.filter fun m => len m ≤ rem).equivFin.symm) i).2).2
        have h2 := ih m₀ (rem - len m₀)
        omega

theorem SubcubeLikeTree.isKraft_truncateCost {X : Finset (ιA → Bool)}
    {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB}
    (T : SubcubeLikeTree γ O X Y I J) (hK : T.toVarProtocol.IsKraft) (rem : ℕ) :
    (T.truncateCost rem).toVarProtocol.IsKraft := by
  induction T generalizing rem with
  | abort => trivial
  | output _ _ => trivial
  | alice msg len hnode I' hmono next ih =>
    unfold truncateCost
    split_ifs with hfull
    · exact ⟨hK.1, fun m => ih m (hK.2 m) (rem - len m)⟩
    · refine ⟨?_, fun j => ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        set S := Finset.univ.filter fun m => len m ≤ rem
        have hsum :
            ∑ i : Fin S.card, (2 : ℝ) ^ (-(len ((S.equivFin.symm i).1) : ℝ)) =
              ∑ m ∈ S, (2 : ℝ) ^ (-(len m : ℝ)) := by
          rw [← Finset.sum_coe_sort S]
          exact Fintype.sum_equiv S.equivFin.symm _ _ fun _ => rfl
        rw [hsum]
        exact kraft_truncate_sum_le len rem hK.1 hfull
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp
        · simp only [Fin.lastCases_castSucc, toVarProtocol_castI, toVarProtocol_castX]
          exact ih _ (hK.2 _) _
  | bob msg len hnode J' hmono next ih =>
    unfold truncateCost
    split_ifs with hfull
    · exact ⟨hK.1, fun m => ih m (hK.2 m) (rem - len m)⟩
    · refine ⟨?_, fun j => ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        set S := Finset.univ.filter fun m => len m ≤ rem
        have hsum :
            ∑ i : Fin S.card, (2 : ℝ) ^ (-(len ((S.equivFin.symm i).1) : ℝ)) =
              ∑ m ∈ S, (2 : ℝ) ^ (-(len m : ℝ)) := by
          rw [← Finset.sum_coe_sort S]
          exact Fintype.sum_equiv S.equivFin.symm _ _ fun _ => rfl
        rw [hsum]
        exact kraft_truncate_sum_le len rem hK.1 hfull
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp
        · simp only [Fin.lastCases_castSucc, toVarProtocol_castJ, toVarProtocol_castY]
          exact ih _ (hK.2 _) _

private theorem SubcubeLikeTree.run_fin_lastCases_alice {k : ℕ}
    {X_of : Fin (k + 1) → Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I_of : Fin (k + 1) → Finset ιA} {J : Finset ιB}
    (Tlast : SubcubeLikeTree γ O (X_of (Fin.last k)) Y (I_of (Fin.last k)) J)
    (Tcast : ∀ i : Fin k, SubcubeLikeTree γ O (X_of i.castSucc) Y (I_of i.castSucc) J)
    (j : Fin (k + 1)) (x : ιA → Bool) (y : ιB → Bool) :
    (Fin.lastCases (motive := fun idx => SubcubeLikeTree γ O (X_of idx) Y (I_of idx) J)
      Tlast Tcast j).run x y =
      Fin.lastCases (Tlast.run x y) (fun i => (Tcast i).run x y) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

private theorem SubcubeLikeTree.run_fin_lastCases_bob {k : ℕ}
    {X : Finset (ιA → Bool)} {Y_of : Fin (k + 1) → Finset (ιB → Bool)}
    {I : Finset ιA} {J_of : Fin (k + 1) → Finset ιB}
    (Tlast : SubcubeLikeTree γ O X (Y_of (Fin.last k)) I (J_of (Fin.last k)))
    (Tcast : ∀ i : Fin k, SubcubeLikeTree γ O X (Y_of i.castSucc) I (J_of i.castSucc))
    (j : Fin (k + 1)) (x : ιA → Bool) (y : ιB → Bool) :
    (Fin.lastCases (motive := fun idx => SubcubeLikeTree γ O X (Y_of idx) I (J_of idx))
      Tlast Tcast j).run x y =
      Fin.lastCases (Tlast.run x y) (fun i => (Tcast i).run x y) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

theorem SubcubeLikeTree.run_truncateCost_eq_of_le :
    ∀ {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB}
      (T : SubcubeLikeTree γ O X Y I J) {x : ιA → Bool} {y : ιB → Bool} {rem : ℕ},
      T.toVarProtocol.bitCost x y ≤ rem → (T.truncateCost rem).run x y = T.run x y
  | _, _, _, _, .abort, _, _, _, _ => rfl
  | _, _, _, _, .output _ _, _, _, _, _ => rfl
  | X, Y, I, J, .alice msg len hnode I' hmono next, x, y, rem, hcost => by
    simp only [toVarProtocol_alice, VarProtocol.bitCost_alice] at hcost
    unfold truncateCost
    split_ifs with hfull
    · exact run_truncateCost_eq_of_le (next (msg x)) (by omega)
    · simp only [run]
      let S := Finset.univ.filter fun m => len m ≤ rem
      let e := S.equivFin.symm
      let msg' : (ιA → Bool) → Fin (S.card + 1) := fun x' =>
        if h : msg x' ∈ S then (e.symm ⟨msg x', h⟩).castSucc else Fin.last S.card
      let I'' : Fin (S.card + 1) → Finset ιA := Fin.lastCases I fun i => I' (e i).1
      have hs : msg x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      refine (run_fin_lastCases_alice (X_of := fun j => X.filter fun x' => msg' x' = j)
        (I_of := I'') .abort _ (msg' x) x y).trans ?_
      simp only [msg', hs, ↓reduceDIte, Fin.lastCases_castSucc, run_castI, run_castX]
      have heq_m : (e (e.symm ⟨msg x, hs⟩)).1 = msg x := congrArg Subtype.val (e.apply_symm_apply _)
      have hstep : ∀ m, m = msg x →
          ((next m).truncateCost (rem - len m)).run x y = (next (msg x)).run x y := by
        rintro _ rfl; exact run_truncateCost_eq_of_le (next (msg x)) (by omega)
      exact hstep _ heq_m
  | X, Y, I, J, .bob msg len hnode J' hmono next, x, y, rem, hcost => by
    simp only [toVarProtocol_bob, VarProtocol.bitCost_bob] at hcost
    unfold truncateCost
    split_ifs with hfull
    · exact run_truncateCost_eq_of_le (next (msg y)) (by omega)
    · simp only [run]
      let S := Finset.univ.filter fun m => len m ≤ rem
      let e := S.equivFin.symm
      let msg' : (ιB → Bool) → Fin (S.card + 1) := fun y' =>
        if h : msg y' ∈ S then (e.symm ⟨msg y', h⟩).castSucc else Fin.last S.card
      let J'' : Fin (S.card + 1) → Finset ιB := Fin.lastCases J fun i => J' (e i).1
      have hs : msg y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      refine (run_fin_lastCases_bob (Y_of := fun j => Y.filter fun y' => msg' y' = j)
        (J_of := J'') .abort _ (msg' y) x y).trans ?_
      simp only [msg', hs, ↓reduceDIte, Fin.lastCases_castSucc, run_castJ, run_castY]
      have heq_m : (e (e.symm ⟨msg y, hs⟩)).1 = msg y := congrArg Subtype.val (e.apply_symm_apply _)
      have hstep : ∀ m, m = msg y →
          ((next m).truncateCost (rem - len m)).run x y = (next (msg y)).run x y := by
        rintro _ rfl; exact run_truncateCost_eq_of_le (next (msg y)) (by omega)
      exact hstep _ heq_m

/-- Binary entropy bound `a * log₂(c / a) + b * log₂(c / b) ≤ c` for `a, b > 0`, `a + b = c`. -/
private theorem binary_entropy_sum_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) :
    a * Real.logb 2 (c / a) + b * Real.logb 2 (c / b) ≤ c := by
  have hc : 0 < c := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (c / (2 * a)) ≤ c / (2 * a) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (c / (2 * b)) ≤ c / (2 * b) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h1' : a * Real.log (c / (2 * a)) ≤ c / 2 - a := by
    have hm := mul_le_mul_of_nonneg_left h1 ha.le
    have hcancel : a * (c / (2 * a) - 1) = c / 2 - a := by field_simp
    linarith
  have h2' : b * Real.log (c / (2 * b)) ≤ c / 2 - b := by
    have hm := mul_le_mul_of_nonneg_left h2 hb.le
    have hcancel : b * (c / (2 * b) - 1) = c / 2 - b := by field_simp
    linarith
  have hl1 : Real.log (c / (2 * a)) = Real.log (c / a) - Real.log 2 := by
    rw [mul_comm 2 a, div_mul_eq_div_div, Real.log_div (by positivity) (by norm_num)]
  have hl2 : Real.log (c / (2 * b)) = Real.log (c / b) - Real.log 2 := by
    rw [mul_comm 2 b, div_mul_eq_div_div, Real.log_div (by positivity) (by norm_num)]
  rw [hl1] at h1'
  rw [hl2] at h2'
  have hsum : a * Real.log (c / a) + b * Real.log (c / b) ≤ c * Real.log 2 := by nlinarith
  have heq : (a * Real.logb 2 (c / a) + b * Real.logb 2 (c / b)) * Real.log 2 =
      a * Real.log (c / a) + b * Real.log (c / b) := by
    simp only [Real.logb]
    field_simp
  rw [← mul_le_mul_iff_left₀ hlog2, heq]
  exact hsum

/-- Combined density-restoring partition + Huffman coding step on one nonempty fixed subset
`R ⊆ {0, 1}^ι`: produces a Kraft-tight encoding `len : Fin k → ℕ` whose combined communication and
potential drift satisfies the exact `-(1 - γ)^2 * Δ` cancellation. -/
private theorem density_restoring_huffman_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Finset (ι → Bool)} (hR : R.Nonempty) {I₀ : Finset ι} (hfix : IsFixedOn R I₀)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (k : ℕ) (msg : (ι → Bool) → Fin k) (len : Fin k → ℕ) (I' : Fin k → Finset ι),
      (∑ m : Fin k, (2 : ℝ) ^ (-(len m : ℝ))) = 1 ∧
      (∀ m : Fin k, I₀ ⊆ I' m) ∧
      (∀ m : Fin k,
        let Rm := R.filter fun x => msg x = m
        Rm.Nonempty ∧ IsFixedOn Rm (I' m) ∧ IsGammaDense γ Rm (I' m)ᶜ) ∧
      (1 - γ) * (∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) * (len m : ℝ)) +
        (∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) *
          (Real.logb 2 ((R.card : ℝ) / ((R.filter fun x => msg x = m).card : ℝ)) -
            (((I' m).card - I₀.card : ℕ) : ℝ))) ≤
        (1 - γ + 2 / Real.log 2) * (R.card : ℝ) := by
  obtain ⟨k, msg, I', hk, hsub, hpieces, hent⟩ := exists_density_restoring_partition hR hfix γ
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  have hsum_card : ∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) = (R.card : ℝ) := by
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter R Finset.univ msg).trans (by simp)
  let w : Fin k → ℝ := fun m => ((R.filter fun x => msg x = m).card : ℝ) / (R.card : ℝ)
  have hw_pos : ∀ m : Fin k, 0 < w m := fun m =>
    div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (hpieces m).1)) hRpos
  have hw_sum : ∑ m : Fin k, w m = 1 := by
    simp only [w, ← Finset.sum_div, hsum_card, div_self hRpos.ne']
  obtain ⟨_, len, _, hkraft, _, hhuff⟩ := huffman_expected_length_le w hw_pos hw_sum
  refine ⟨k, msg, len, I', hkraft, hsub, hpieces, ?_⟩
  set H : ℝ := ∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) *
      Real.logb 2 ((R.card : ℝ) / ((R.filter fun x => msg x = m).card : ℝ))
  set Δ : ℝ := ∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) *
      (((I' m).card - I₀.card : ℕ) : ℝ)
  have hshannon : (R.card : ℝ) * shannonEntropy w = H := by
    rw [shannonEntropy_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hw_pos m, ↓reduceIte, w]
    have hmpos : (0 : ℝ) < ((R.filter fun x => msg x = m).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hpieces m).1)
    rw [Real.logb_div hmpos.ne' hRpos.ne', Real.logb_div hRpos.ne' hmpos.ne']
    field_simp
    ring
  have hhuff_scaled :
      ∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) * (len m : ℝ) ≤ H + (R.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hhuff hRpos.le
    have hlhs : (R.card : ℝ) * ∑ m : Fin k, w m * (len m : ℝ) =
        ∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) * (len m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by simp only [w]; field_simp
    rw [hlhs, mul_add, mul_one, hshannon] at hmul
    exact hmul
  have hsplit_sum :
      ∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) *
          (Real.logb 2 ((R.card : ℝ) / ((R.filter fun x => msg x = m).card : ℝ)) -
            (((I' m).card - I₀.card : ℕ) : ℝ)) = H - Δ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rfl
  have hΔ_nonneg : 0 ≤ Δ := Finset.sum_nonneg fun m _ => by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcancel : (2 - γ) * H - Δ ≤ 2 * (R.card : ℝ) / Real.log 2 := by
    have h2γ : 0 ≤ 2 - γ := by linarith
    have h1 := mul_le_mul_of_nonneg_left hent h2γ
    have hsq : 0 ≤ (1 - γ) ^ 2 * Δ := mul_nonneg (sq_nonneg _) hΔ_nonneg
    have hdiv : (2 - γ) * ((R.card : ℝ) / Real.log 2) ≤ 2 * (R.card : ℝ) / Real.log 2 := by
      have hnonneg : 0 ≤ (R.card : ℝ) / Real.log 2 := by positivity
      calc (2 - γ) * ((R.card : ℝ) / Real.log 2)
          ≤ 2 * ((R.card : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_right (by linarith) hnonneg
        _ = 2 * (R.card : ℝ) / Real.log 2 := by ring
    nlinarith
  rw [hsplit_sum]
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hbound1 :
      (1 - γ) * (∑ m : Fin k, ((R.filter fun x => msg x = m).card : ℝ) * (len m : ℝ)) ≤
        (1 - γ) * (H + (R.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hhuff_scaled h1γ
  have hfinal :
      (1 - γ) * (R.card : ℝ) + 2 * (R.card : ℝ) / Real.log 2 =
        (1 - γ + 2 / Real.log 2) * (R.card : ℝ) := by ring
  linarith

/-- Potential function `Φ(X, Y, I, J) = N_A + N_B - |I| - |J| - log₂(|X| |Y|)` tracking the
remaining entropy deficit in Algorithm 1 (`alg:main`). -/
def prepPotential
    (X : Finset (ιA → Bool)) (Y : Finset (ιB → Bool)) (I : Finset ιA) (J : Finset ιB) : ℝ :=
  ((Fintype.card ιA + Fintype.card ιB : ℕ) : ℝ) - ((I.card + J.card : ℕ) : ℝ) -
    Real.logb 2 ((X.card : ℝ) * (Y.card : ℝ))

private theorem prepPotential_nonneg {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)}
    {I : Finset ιA} {J : Finset ιB} (h : IsGammaSubcubeLike γ X Y I J) :
    0 ≤ prepPotential X Y I J := by
  unfold prepPotential
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h.denseX.1)
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h.denseY.1)
  have hXle : (X.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ιA - I.card) := by
    exact_mod_cast card_le_of_isFixedOn h.fixedX
  have hYle : (Y.card : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ιB - J.card) := by
    exact_mod_cast card_le_of_isFixedOn h.fixedY
  have hprod : (X.card : ℝ) * (Y.card : ℝ) ≤
      (2 : ℝ) ^ ((Fintype.card ιA - I.card) + (Fintype.card ιB - J.card)) := by
    rw [pow_add]
    exact mul_le_mul hXle hYle hYpos.le (by positivity)
  have hlog : Real.logb 2 ((X.card : ℝ) * (Y.card : ℝ)) ≤
      Real.logb 2 ((2 : ℝ) ^ ((Fintype.card ιA - I.card) + (Fintype.card ιB - J.card))) :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos hXpos hYpos) hprod
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add,
    Nat.cast_sub (Finset.card_le_univ I), Nat.cast_sub (Finset.card_le_univ J)] at hlog
  push_cast
  linarith

/-- Shared algebraic half-step aggregation for both Alice and Bob steps of Algorithm 1. -/
private theorem prep_half_bound {k : ℕ} {γ c_fixed szTot pot C₀ : ℝ} {d : ℕ}
    (hγ0 : 0 ≤ γ) (hc_pos : 0 < c_fixed) (hszTot_pos : 0 < szTot)
    (sz : Fin k → ℝ) (lenR : Fin k → ℕ) (drift : Fin k → ℝ) (cost : Fin k → ℝ)
    (hsum_sz : ∑ m : Fin k, sz m = szTot)
    (hstep : (1 - γ) * (∑ m : Fin k, sz m * (lenR m : ℝ)) +
      (∑ m : Fin k, sz m * drift m) ≤ (1 - γ + 2 / Real.log 2) * szTot)
    (hcost : ∀ m : Fin k, (1 - γ) * cost m ≤
      (sz m * c_fixed) * (pot + drift m + (d : ℝ) * C₀)) :
    (1 - γ) * (∑ m : Fin k, (sz m * c_fixed * (1 + (lenR m : ℝ)) + cost m)) ≤
      szTot * c_fixed * (pot + (d : ℝ) * C₀ + (2 + 2 / Real.log 2)) := by
  have hsplit :
      (1 - γ) * (∑ m : Fin k, (sz m * c_fixed * (1 + (lenR m : ℝ)) + cost m)) =
        c_fixed * ((1 - γ) * szTot + (1 - γ) * ∑ m : Fin k, sz m * (lenR m : ℝ)) +
        ∑ m : Fin k, (1 - γ) * cost m := by
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    rw [mul_add, ← hsum_sz, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hsum_cost :
      ∑ m : Fin k, (1 - γ) * cost m ≤
        c_fixed * (szTot * (pot + (d : ℝ) * C₀) + ∑ m : Fin k, sz m * drift m) := by
    calc ∑ m : Fin k, (1 - γ) * cost m
        ≤ ∑ m : Fin k, (sz m * c_fixed) * (pot + drift m + (d : ℝ) * C₀) :=
          Finset.sum_le_sum fun m _ => hcost m
      _ = c_fixed * (szTot * (pot + (d : ℝ) * C₀) + ∑ m : Fin k, sz m * drift m) := by
          rw [mul_add c_fixed, ← hsum_sz, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
  have h2γ : 2 * (1 - γ) + 2 / Real.log 2 ≤ 2 + 2 / Real.log 2 := by linarith
  rw [hsplit]
  calc _ ≤ c_fixed * ((1 - γ) * szTot + (1 - γ) * ∑ m : Fin k, sz m * (lenR m : ℝ)) +
            c_fixed * (szTot * (pot + (d : ℝ) * C₀) + ∑ m : Fin k, sz m * drift m) :=
          add_le_add_right hsum_cost _
    _ = c_fixed * (szTot * (pot + (d : ℝ) * C₀) + (1 - γ) * szTot +
          ((1 - γ) * (∑ m : Fin k, sz m * (lenR m : ℝ)) +
            ∑ m : Fin k, sz m * drift m)) := by ring
    _ ≤ c_fixed * (szTot * (pot + (d : ℝ) * C₀) + (1 - γ) * szTot +
          (1 - γ + 2 / Real.log 2) * szTot) :=
        mul_le_mul_of_nonneg_left (by linarith [hstep]) hc_pos.le
    _ = szTot * c_fixed * (pot + (d : ℝ) * C₀ + (2 * (1 - γ) + 2 / Real.log 2)) := by ring
    _ ≤ szTot * c_fixed * (pot + (d : ℝ) * C₀ + (2 + 2 / Real.log 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Alice inductive step of Algorithm 1 (`exists_subcubeLikeTree_of_protocol`). -/
private theorem exists_subcubeLikeTree_alice_step {s : (ιA → Bool) → Bool}
    {p₀ p₁ : Protocol (ιA → Bool) (ιB → Bool) O} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ih₀ : ∀ {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB},
      IsGammaSubcubeLike γ X Y I J →
      ∃ T : SubcubeLikeTree γ O X Y I J,
        T.toVarProtocol.IsKraft ∧
        (∀ x ∈ X, ∀ y ∈ Y, T.run x y = some (p₀.run x y)) ∧
        (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) ≤
          ((X.card : ℝ) * (Y.card : ℝ)) *
            (prepPotential X Y I J + (p₀.depth : ℝ) * (3 + 2 / Real.log 2)))
    (ih₁ : ∀ {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB},
      IsGammaSubcubeLike γ X Y I J →
      ∃ T : SubcubeLikeTree γ O X Y I J,
        T.toVarProtocol.IsKraft ∧
        (∀ x ∈ X, ∀ y ∈ Y, T.run x y = some (p₁.run x y)) ∧
        (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) ≤
          ((X.card : ℝ) * (Y.card : ℝ)) *
            (prepPotential X Y I J + (p₁.depth : ℝ) * (3 + 2 / Real.log 2)))
    {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB}
    (hnode : IsGammaSubcubeLike γ X Y I J) :
    ∃ T : SubcubeLikeTree γ O X Y I J,
      T.toVarProtocol.IsKraft ∧
      (∀ x ∈ X, ∀ y ∈ Y, T.run x y = some ((Protocol.alice s p₀ p₁).run x y)) ∧
      (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) ≤
        ((X.card : ℝ) * (Y.card : ℝ)) *
          (prepPotential X Y I J +
            ((Protocol.alice s p₀ p₁).depth : ℝ) * (3 + 2 / Real.log 2)) := by
  classical
  set C₀ : ℝ := 3 + 2 / Real.log 2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  set X₀ : Finset (ιA → Bool) := X.filter fun x => s x = false
  set X₁ : Finset (ιA → Bool) := X.filter fun x => s x = true
  have hXdisj : Disjoint X₀ X₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 =>
    Bool.false_ne_true (h0.symm.trans h1)
  have hXunion : X₀ ∪ X₁ = X := by
    ext x; simp only [X₀, X₁, Finset.mem_union, Finset.mem_filter]
    cases s x <;> simp
  by_cases hX₀e : X₀ = ∅
  · obtain ⟨T, hK, hrun, hcost⟩ := ih₁ hnode
    refine ⟨T, hK, fun x hx y hy => ?_, ?_⟩
    · have hs : s x = true := by
        cases h : s x
        · exact absurd (Finset.mem_filter.mpr ⟨hx, h⟩) (hX₀e ▸ Finset.notMem_empty x)
        · rfl
      simp [Protocol.run, hs, hrun x hx y hy]
    · refine hcost.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hd : (p₁.depth : ℝ) ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by
        exact_mod_cast (show p₁.depth ≤ max p₀.depth p₁.depth + 1 by omega)
      nlinarith
  · by_cases hX₁e : X₁ = ∅
    · obtain ⟨T, hK, hrun, hcost⟩ := ih₀ hnode
      refine ⟨T, hK, fun x hx y hy => ?_, ?_⟩
      · have hs : s x = false := by
          cases h : s x
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨hx, h⟩) (hX₁e ▸ Finset.notMem_empty x)
        simp [Protocol.run, hs, hrun x hx y hy]
      · refine hcost.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hd : (p₀.depth : ℝ) ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by
          exact_mod_cast (show p₀.depth ≤ max p₀.depth p₁.depth + 1 by omega)
        nlinarith
    · have hX₀ne : X₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX₀e
      have hX₁ne : X₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX₁e
      have hfix₀ : IsFixedOn X₀ I := by
        obtain ⟨a, ha⟩ := hnode.fixedX
        exact ⟨a, fun x hx => ha x (Finset.mem_filter.mp hx).1⟩
      have hfix₁ : IsFixedOn X₁ I := by
        obtain ⟨a, ha⟩ := hnode.fixedX
        exact ⟨a, fun x hx => ha x (Finset.mem_filter.mp hx).1⟩
      obtain ⟨k₀, msg₀, len₀, I₀, hkraft₀, hsub₀, hpieces₀, hstep₀⟩ :=
        density_restoring_huffman_step hX₀ne hfix₀ hγ0 hγ1
      obtain ⟨k₁, msg₁, len₁, I₁, hkraft₁, hsub₁, hpieces₁, hstep₁⟩ :=
        density_restoring_huffman_step hX₁ne hfix₁ hγ0 hγ1
      have hsubT₀ : ∀ m : Fin k₀,
          ∃ T : SubcubeLikeTree γ O (X₀.filter fun x => msg₀ x = m) Y (I₀ m) J,
            T.toVarProtocol.IsKraft ∧
            (∀ x ∈ X₀.filter (fun x => msg₀ x = m), ∀ y ∈ Y, T.run x y = some (p₀.run x y)) ∧
            (1 - γ) * (∑ x ∈ X₀.filter (fun x => msg₀ x = m), ∑ y ∈ Y,
                (T.toVarProtocol.bitCost x y : ℝ)) ≤
              (((X₀.filter fun x => msg₀ x = m).card : ℝ) * (Y.card : ℝ)) *
                (prepPotential (X₀.filter fun x => msg₀ x = m) Y (I₀ m) J +
                  (p₀.depth : ℝ) * C₀) := fun m =>
        ih₀ ⟨(hpieces₀ m).2.1, (hpieces₀ m).2.2, hnode.fixedY, hnode.denseY⟩
      have hsubT₁ : ∀ m : Fin k₁,
          ∃ T : SubcubeLikeTree γ O (X₁.filter fun x => msg₁ x = m) Y (I₁ m) J,
            T.toVarProtocol.IsKraft ∧
            (∀ x ∈ X₁.filter (fun x => msg₁ x = m), ∀ y ∈ Y, T.run x y = some (p₁.run x y)) ∧
            (1 - γ) * (∑ x ∈ X₁.filter (fun x => msg₁ x = m), ∑ y ∈ Y,
                (T.toVarProtocol.bitCost x y : ℝ)) ≤
              (((X₁.filter fun x => msg₁ x = m).card : ℝ) * (Y.card : ℝ)) *
                (prepPotential (X₁.filter fun x => msg₁ x = m) Y (I₁ m) J +
                  (p₁.depth : ℝ) * C₀) := fun m =>
        ih₁ ⟨(hpieces₁ m).2.1, (hpieces₁ m).2.2, hnode.fixedY, hnode.denseY⟩
      choose T₀ hT₀ using hsubT₀
      choose T₁ hT₁ using hsubT₁
      let msg : (ιA → Bool) → Fin (k₀ + k₁) := fun x =>
        if s x = false then finSumFinEquiv (Sum.inl (msg₀ x))
        else finSumFinEquiv (Sum.inr (msg₁ x))
      let len : Fin (k₀ + k₁) → ℕ := fun idx =>
        match finSumFinEquiv.symm idx with
        | Sum.inl m => 1 + len₀ m
        | Sum.inr m => 1 + len₁ m
      let I' : Fin (k₀ + k₁) → Finset ιA := fun idx =>
        match finSumFinEquiv.symm idx with
        | Sum.inl m => I₀ m
        | Sum.inr m => I₁ m
      have hfilt_l : ∀ m : Fin k₀,
          X₀.filter (fun x => msg₀ x = m) =
            X.filter (fun x => msg x = finSumFinEquiv (Sum.inl m)) := by
        intro m; ext x; simp only [X₀, msg, Finset.mem_filter]
        cases hs : s x with
        | false => simp
        | true =>
          simp only [Bool.true_eq_false, and_false, false_and, ↓reduceIte, false_iff, not_and]
          intro _ h
          have hval := congrArg Fin.val h
          simp at hval
          omega
      have hfilt_r : ∀ m : Fin k₁,
          X₁.filter (fun x => msg₁ x = m) =
            X.filter (fun x => msg x = finSumFinEquiv (Sum.inr m)) := by
        intro m; ext x; simp only [X₁, msg, Finset.mem_filter]
        cases hs : s x with
        | false =>
          simp only [Bool.false_eq_true, and_false, false_and, ↓reduceIte, false_iff, not_and]
          intro _ h
          have hval := congrArg Fin.val h
          simp at hval
          omega
        | true => simp
      let next : ∀ idx : Fin (k₀ + k₁),
          SubcubeLikeTree γ O (X.filter fun x => msg x = idx) Y (I' idx) J := fun idx =>
        match h : finSumFinEquiv.symm idx with
        | Sum.inl m =>
          ((T₀ m).castX ((hfilt_l m).trans (by rw [← h, finSumFinEquiv.apply_symm_apply]))).castI
            (by simp [I', h])
        | Sum.inr m =>
          ((T₁ m).castX ((hfilt_r m).trans (by rw [← h, finSumFinEquiv.apply_symm_apply]))).castI
            (by simp [I', h])
      let T : SubcubeLikeTree γ O X Y I J :=
        .alice msg len hnode I' (fun idx => by
          dsimp only [I']
          cases finSumFinEquiv.symm idx with
          | inl m => exact hsub₀ m
          | inr m => exact hsub₁ m) next
      have hnext_l : ∀ m : Fin k₀,
          (next (finSumFinEquiv (Sum.inl m))).run = (T₀ m).run ∧
          (next (finSumFinEquiv (Sum.inl m))).toVarProtocol = (T₀ m).toVarProtocol := by
        intro m
        dsimp only [next]
        split
        · rename_i m' h'
          have hm : m' = m := Sum.inl.inj
            (((finSumFinEquiv.symm_apply_apply (Sum.inl m : Fin k₀ ⊕ Fin k₁)).symm.trans h').symm)
          subst hm
          exact ⟨by funext x y; rw [SubcubeLikeTree.run_castI, SubcubeLikeTree.run_castX],
            by rw [SubcubeLikeTree.toVarProtocol_castI, SubcubeLikeTree.toVarProtocol_castX]⟩
        · rename_i m' h'
          have hbad :=
            (finSumFinEquiv.symm_apply_apply (Sum.inl m : Fin k₀ ⊕ Fin k₁)).symm.trans h'
          cases hbad
      have hnext_r : ∀ m : Fin k₁,
          (next (finSumFinEquiv (Sum.inr m))).run = (T₁ m).run ∧
          (next (finSumFinEquiv (Sum.inr m))).toVarProtocol = (T₁ m).toVarProtocol := by
        intro m
        dsimp only [next]
        split
        · rename_i m' h'
          have hbad :=
            (finSumFinEquiv.symm_apply_apply (Sum.inr m : Fin k₀ ⊕ Fin k₁)).symm.trans h'
          cases hbad
        · rename_i m' h'
          have hm : m' = m := Sum.inr.inj
            (((finSumFinEquiv.symm_apply_apply (Sum.inr m : Fin k₀ ⊕ Fin k₁)).symm.trans h').symm)
          subst hm
          exact ⟨by funext x y; rw [SubcubeLikeTree.run_castI, SubcubeLikeTree.run_castX],
            by rw [SubcubeLikeTree.toVarProtocol_castI, SubcubeLikeTree.toVarProtocol_castX]⟩
      have hnext_run_eq : ∀ {i₁ i₂ : Fin (k₀ + k₁)}, i₁ = i₂ →
          (next i₁).run = (next i₂).run := by rintro _ _ rfl; rfl
      have hnext_vp_eq : ∀ {i₁ i₂ : Fin (k₀ + k₁)}, i₁ = i₂ →
          (next i₁).toVarProtocol = (next i₂).toVarProtocol := by rintro _ _ rfl; rfl
      refine ⟨T, ?_, ?_, ?_⟩
      · refine ⟨?_, fun idx => ?_⟩
        · rw [Fintype.sum_equiv finSumFinEquiv.symm _
            (fun z => (2 : ℝ) ^ (-(len (finSumFinEquiv z) : ℝ)))
            (fun idx => by simp), Fintype.sum_sum_type]
          have hhalf : ∀ n : ℕ, (2 : ℝ) ^ (-((1 + n : ℕ) : ℝ)) =
              (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
            intro n
            rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              Real.rpow_neg_one]
            norm_num
          simp only [len, Equiv.symm_apply_apply, hhalf, ← Finset.mul_sum, hkraft₀, hkraft₁]
          norm_num
        · cases h : finSumFinEquiv.symm idx with
          | inl m =>
            have hidx : idx = finSumFinEquiv (Sum.inl m) := by
              rw [← finSumFinEquiv.apply_symm_apply idx, h]
            dsimp only
            rw [hidx, (hnext_l m).2]
            exact (hT₀ m).1
          | inr m =>
            have hidx : idx = finSumFinEquiv (Sum.inr m) := by
              rw [← finSumFinEquiv.apply_symm_apply idx, h]
            dsimp only
            rw [hidx, (hnext_r m).2]
            exact (hT₁ m).1
      · intro x hx y hy
        simp only [T, SubcubeLikeTree.run_alice, Protocol.run]
        by_cases hs : s x = false
        · have hmsg : msg x = finSumFinEquiv (Sum.inl (msg₀ x)) := by simp [msg, hs]
          rw [hnext_run_eq hmsg, (hnext_l (msg₀ x)).1, hs]
          exact (hT₀ (msg₀ x)).2.1 x (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, hs⟩, rfl⟩)
            y hy
        · have hst : s x = true := Bool.eq_true_of_not_eq_false hs
          have hmsg : msg x = finSumFinEquiv (Sum.inr (msg₁ x)) := by simp [msg, hst]
          rw [hnext_run_eq hmsg, (hnext_r (msg₁ x)).1, hst]
          exact (hT₁ (msg₁ x)).2.1 x
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, hst⟩, rfl⟩) y hy
      · have hYpos : (0 : ℝ) < (Y.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hnode.denseY.1)
        have hX₀pos : (0 : ℝ) < (X₀.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hX₀ne)
        have hX₁pos : (0 : ℝ) < (X₁.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hX₁ne)
        have hXcard_add : (X₀.card : ℝ) + (X₁.card : ℝ) = (X.card : ℝ) := by
          have : X₀.card + X₁.card = X.card := by
            rw [← Finset.card_union_of_disjoint hXdisj, hXunion]
          exact_mod_cast this
        have hXpos : (0 : ℝ) < (X.card : ℝ) := by linarith
        have hpot_diff : ∀ {R : Finset (ιA → Bool)} (hRpos : (0 : ℝ) < (R.card : ℝ))
            {k : ℕ} {msgR : (ιA → Bool) → Fin k} {IR : Fin k → Finset ιA}
            (hsubR : ∀ m, I ⊆ IR m) (hpiecesR : ∀ m, (R.filter fun x => msgR x = m).Nonempty)
            (m : Fin k),
            prepPotential (R.filter fun x => msgR x = m) Y (IR m) J =
              prepPotential R Y I J +
                (Real.logb 2 ((R.card : ℝ) / ((R.filter fun x => msgR x = m).card : ℝ)) -
                  (((IR m).card - I.card : ℕ) : ℝ)) := by
          intro R hRpos k msgR IR hsubR hpiecesR m
          have hmpos : (0 : ℝ) < ((R.filter fun x => msgR x = m).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr (hpiecesR m))
          unfold prepPotential
          rw [Nat.cast_sub (Finset.card_le_card (hsubR m)),
            Real.logb_mul hmpos.ne' hYpos.ne', Real.logb_mul hRpos.ne' hYpos.ne',
            Real.logb_div hRpos.ne' hmpos.ne']
          push_cast; ring
        have hsum_X₀ :
            ∑ m : Fin k₀, ((X₀.filter fun x => msg₀ x = m).card : ℝ) = (X₀.card : ℝ) := by
          exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter X₀ Finset.univ msg₀).trans
            (by simp)
        have hsum_X₁ :
            ∑ m : Fin k₁, ((X₁.filter fun x => msg₁ x = m).card : ℝ) = (X₁.card : ℝ) := by
          exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter X₁ Finset.univ msg₁).trans
            (by simp)
        have hb0 := prep_half_bound (C₀ := C₀) (d := p₀.depth) hγ0 hYpos hX₀pos
          (fun m => ((X₀.filter fun x => msg₀ x = m).card : ℝ)) len₀
          (fun m => Real.logb 2 ((X₀.card : ℝ) / ((X₀.filter fun x => msg₀ x = m).card : ℝ)) -
            (((I₀ m).card - I.card : ℕ) : ℝ))
          (fun m => ∑ x ∈ X₀.filter (fun x => msg₀ x = m), ∑ y ∈ Y,
            ((T₀ m).toVarProtocol.bitCost x y : ℝ))
          hsum_X₀ hstep₀ (fun m => by
            rw [← hpot_diff hX₀pos hsub₀ (fun m' => (hpieces₀ m').1) m]
            exact (hT₀ m).2.2)
        have hb1 := prep_half_bound (C₀ := C₀) (d := p₁.depth) hγ0 hYpos hX₁pos
          (fun m => ((X₁.filter fun x => msg₁ x = m).card : ℝ)) len₁
          (fun m => Real.logb 2 ((X₁.card : ℝ) / ((X₁.filter fun x => msg₁ x = m).card : ℝ)) -
            (((I₁ m).card - I.card : ℕ) : ℝ))
          (fun m => ∑ x ∈ X₁.filter (fun x => msg₁ x = m), ∑ y ∈ Y,
            ((T₁ m).toVarProtocol.bitCost x y : ℝ))
          hsum_X₁ hstep₁ (fun m => by
            rw [← hpot_diff hX₁pos hsub₁ (fun m' => (hpieces₁ m').1) m]
            exact (hT₁ m).2.2)
        have hsplit_T :
            ∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ) =
              (∑ m : Fin k₀, (((X₀.filter fun x => msg₀ x = m).card : ℝ) * (Y.card : ℝ) *
                (1 + (len₀ m : ℝ)) +
                ∑ x ∈ X₀.filter (fun x => msg₀ x = m), ∑ y ∈ Y,
                  ((T₀ m).toVarProtocol.bitCost x y : ℝ))) +
              (∑ m : Fin k₁, (((X₁.filter fun x => msg₁ x = m).card : ℝ) * (Y.card : ℝ) *
                (1 + (len₁ m : ℝ)) +
                ∑ x ∈ X₁.filter (fun x => msg₁ x = m), ∑ y ∈ Y,
                  ((T₁ m).toVarProtocol.bitCost x y : ℝ))) := by
          have hXsplit :
              ∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ) =
                (∑ x ∈ X₀, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) +
                (∑ x ∈ X₁, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) := by
            rw [← Finset.sum_union hXdisj]
            exact congrArg (fun S => ∑ x ∈ S, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ))
              hXunion.symm
          rw [hXsplit]
          congr 1
          · rw [← Finset.sum_fiberwise_of_maps_to (g := msg₀) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun m _ => ?_
            have heq : ∑ x ∈ X₀.filter (fun x => msg₀ x = m), ∑ y ∈ Y,
                  (T.toVarProtocol.bitCost x y : ℝ) =
                ∑ x ∈ X₀.filter (fun x => msg₀ x = m), ∑ y ∈ Y,
                  ((1 + len₀ m + (T₀ m).toVarProtocol.bitCost x y : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
              have hx0 : s x = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
              have hmx : msg₀ x = m := (Finset.mem_filter.mp hx).2
              have hmsg : msg x = finSumFinEquiv (Sum.inl m) := by simp [msg, hx0, hmx]
              simp only [T, SubcubeLikeTree.toVarProtocol_alice, VarProtocol.bitCost_alice]
              rw [hnext_vp_eq hmsg, (hnext_l m).2, hmsg]
              simp [len]
            rw [heq]
            simp_rw [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul]
            ring
          · rw [← Finset.sum_fiberwise_of_maps_to (g := msg₁) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun m _ => ?_
            have heq : ∑ x ∈ X₁.filter (fun x => msg₁ x = m), ∑ y ∈ Y,
                  (T.toVarProtocol.bitCost x y : ℝ) =
                ∑ x ∈ X₁.filter (fun x => msg₁ x = m), ∑ y ∈ Y,
                  ((1 + len₁ m + (T₁ m).toVarProtocol.bitCost x y : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
              have hx1 : s x = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
              have hmx : msg₁ x = m := (Finset.mem_filter.mp hx).2
              have hmsg : msg x = finSumFinEquiv (Sum.inr m) := by simp [msg, hx1, hmx]
              simp only [T, SubcubeLikeTree.toVarProtocol_alice, VarProtocol.bitCost_alice]
              rw [hnext_vp_eq hmsg, (hnext_r m).2, hmsg]
              simp [len]
            rw [heq]
            simp_rw [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul]
            ring
        have hpot0 : prepPotential X₀ Y I J =
            prepPotential X Y I J + Real.logb 2 ((X.card : ℝ) / (X₀.card : ℝ)) := by
          unfold prepPotential
          rw [Real.logb_mul hX₀pos.ne' hYpos.ne', Real.logb_mul hXpos.ne' hYpos.ne',
            Real.logb_div hXpos.ne' hX₀pos.ne']
          ring
        have hpot1 : prepPotential X₁ Y I J =
            prepPotential X Y I J + Real.logb 2 ((X.card : ℝ) / (X₁.card : ℝ)) := by
          unfold prepPotential
          rw [Real.logb_mul hX₁pos.ne' hYpos.ne', Real.logb_mul hXpos.ne' hYpos.ne',
            Real.logb_div hXpos.ne' hX₁pos.ne']
          ring
        have hbin := binary_entropy_sum_le hX₀pos hX₁pos hXcard_add
        have hd0 : (p₀.depth : ℝ) * C₀ ≤ (((Protocol.alice s p₀ p₁).depth : ℝ) - 1) * C₀ :=
          mul_le_mul_of_nonneg_right (by
            have : (p₀.depth : ℝ) + 1 ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by
              exact_mod_cast (show p₀.depth + 1 ≤ max p₀.depth p₁.depth + 1 by omega)
            linarith) hC₀_nonneg
        have hd1 : (p₁.depth : ℝ) * C₀ ≤ (((Protocol.alice s p₀ p₁).depth : ℝ) - 1) * C₀ :=
          mul_le_mul_of_nonneg_right (by
            have : (p₁.depth : ℝ) + 1 ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by
              exact_mod_cast (show p₁.depth + 1 ≤ max p₀.depth p₁.depth + 1 by omega)
            linarith) hC₀_nonneg
        rw [hsplit_T, mul_add]
        calc _ ≤ (X₀.card : ℝ) * (Y.card : ℝ) *
                  (prepPotential X₀ Y I J + (p₀.depth : ℝ) * C₀ + (2 + 2 / Real.log 2)) +
                (X₁.card : ℝ) * (Y.card : ℝ) *
                  (prepPotential X₁ Y I J + (p₁.depth : ℝ) * C₀ + (2 + 2 / Real.log 2)) :=
              add_le_add hb0 hb1
          _ ≤ (X₀.card : ℝ) * (Y.card : ℝ) *
                  (prepPotential X₀ Y I J +
                    (((Protocol.alice s p₀ p₁).depth : ℝ) - 1) * C₀ + (2 + 2 / Real.log 2)) +
                (X₁.card : ℝ) * (Y.card : ℝ) *
                  (prepPotential X₁ Y I J +
                    (((Protocol.alice s p₀ p₁).depth : ℝ) - 1) * C₀ + (2 + 2 / Real.log 2)) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (by linarith [hd0]) (by positivity))
                (mul_le_mul_of_nonneg_left (by linarith [hd1]) (by positivity))
          _ = (Y.card : ℝ) *
                ((X.card : ℝ) * (prepPotential X Y I J +
                  (((Protocol.alice s p₀ p₁).depth : ℝ) - 1) * C₀ + (2 + 2 / Real.log 2)) +
                ((X₀.card : ℝ) * Real.logb 2 ((X.card : ℝ) / (X₀.card : ℝ)) +
                  (X₁.card : ℝ) * Real.logb 2 ((X.card : ℝ) / (X₁.card : ℝ)))) := by
              rw [hpot0, hpot1, ← hXcard_add]; ring
          _ ≤ (Y.card : ℝ) *
                ((X.card : ℝ) * (prepPotential X Y I J +
                  (((Protocol.alice s p₀ p₁).depth : ℝ) - 1) * C₀ + (2 + 2 / Real.log 2)) +
                (X.card : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith [hbin]) hYpos.le
          _ = ((X.card : ℝ) * (Y.card : ℝ)) *
                (prepPotential X Y I J + ((Protocol.alice s p₀ p₁).depth : ℝ) * C₀) := by
              dsimp only [C₀]; ring

/-- Bob inductive step of Algorithm 1 (`exists_subcubeLikeTree_of_protocol`). -/
private theorem exists_subcubeLikeTree_bob_step {s : (ιB → Bool) → Bool}
    {p₀ p₁ : Protocol (ιA → Bool) (ιB → Bool) O} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ih₀ : ∀ {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB},
      IsGammaSubcubeLike γ X Y I J →
      ∃ T : SubcubeLikeTree γ O X Y I J,
        T.toVarProtocol.IsKraft ∧
        (∀ x ∈ X, ∀ y ∈ Y, T.run x y = some (p₀.run x y)) ∧
        (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) ≤
          ((X.card : ℝ) * (Y.card : ℝ)) *
            (prepPotential X Y I J + (p₀.depth : ℝ) * (3 + 2 / Real.log 2)))
    (ih₁ : ∀ {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB},
      IsGammaSubcubeLike γ X Y I J →
      ∃ T : SubcubeLikeTree γ O X Y I J,
        T.toVarProtocol.IsKraft ∧
        (∀ x ∈ X, ∀ y ∈ Y, T.run x y = some (p₁.run x y)) ∧
        (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) ≤
          ((X.card : ℝ) * (Y.card : ℝ)) *
            (prepPotential X Y I J + (p₁.depth : ℝ) * (3 + 2 / Real.log 2)))
    {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB}
    (hnode : IsGammaSubcubeLike γ X Y I J) :
    ∃ T : SubcubeLikeTree γ O X Y I J,
      T.toVarProtocol.IsKraft ∧
      (∀ x ∈ X, ∀ y ∈ Y, T.run x y = some ((Protocol.bob s p₀ p₁).run x y)) ∧
      (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) ≤
        ((X.card : ℝ) * (Y.card : ℝ)) *
          (prepPotential X Y I J +
            ((Protocol.bob s p₀ p₁).depth : ℝ) * (3 + 2 / Real.log 2)) := by
  classical
  set C₀ : ℝ := 3 + 2 / Real.log 2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  set Y₀ : Finset (ιB → Bool) := Y.filter fun y => s y = false
  set Y₁ : Finset (ιB → Bool) := Y.filter fun y => s y = true
  have hYdisj : Disjoint Y₀ Y₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 =>
    Bool.false_ne_true (h0.symm.trans h1)
  have hYunion : Y₀ ∪ Y₁ = Y := by
    ext y; simp only [Y₀, Y₁, Finset.mem_union, Finset.mem_filter]
    cases s y <;> simp
  by_cases hY₀e : Y₀ = ∅
  · obtain ⟨T, hK, hrun, hcost⟩ := ih₁ hnode
    refine ⟨T, hK, fun x hx y hy => ?_, ?_⟩
    · have hs : s y = true := by
        cases h : s y
        · exact absurd (Finset.mem_filter.mpr ⟨hy, h⟩) (hY₀e ▸ Finset.notMem_empty y)
        · rfl
      simp [Protocol.run, hs, hrun x hx y hy]
    · refine hcost.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hd : (p₁.depth : ℝ) ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by
        exact_mod_cast (show p₁.depth ≤ max p₀.depth p₁.depth + 1 by omega)
      nlinarith
  · by_cases hY₁e : Y₁ = ∅
    · obtain ⟨T, hK, hrun, hcost⟩ := ih₀ hnode
      refine ⟨T, hK, fun x hx y hy => ?_, ?_⟩
      · have hs : s y = false := by
          cases h : s y
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨hy, h⟩) (hY₁e ▸ Finset.notMem_empty y)
        simp [Protocol.run, hs, hrun x hx y hy]
      · refine hcost.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hd : (p₀.depth : ℝ) ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by
          exact_mod_cast (show p₀.depth ≤ max p₀.depth p₁.depth + 1 by omega)
        nlinarith
    · have hY₀ne : Y₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY₀e
      have hY₁ne : Y₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY₁e
      have hfix₀ : IsFixedOn Y₀ J := by
        obtain ⟨b, hb⟩ := hnode.fixedY
        exact ⟨b, fun y hy => hb y (Finset.mem_filter.mp hy).1⟩
      have hfix₁ : IsFixedOn Y₁ J := by
        obtain ⟨b, hb⟩ := hnode.fixedY
        exact ⟨b, fun y hy => hb y (Finset.mem_filter.mp hy).1⟩
      obtain ⟨k₀, msg₀, len₀, J₀, hkraft₀, hsub₀, hpieces₀, hstep₀⟩ :=
        density_restoring_huffman_step hY₀ne hfix₀ hγ0 hγ1
      obtain ⟨k₁, msg₁, len₁, J₁, hkraft₁, hsub₁, hpieces₁, hstep₁⟩ :=
        density_restoring_huffman_step hY₁ne hfix₁ hγ0 hγ1
      have hsubT₀ : ∀ m : Fin k₀,
          ∃ T : SubcubeLikeTree γ O X (Y₀.filter fun y => msg₀ y = m) I (J₀ m),
            T.toVarProtocol.IsKraft ∧
            (∀ x ∈ X, ∀ y ∈ Y₀.filter (fun y => msg₀ y = m), T.run x y = some (p₀.run x y)) ∧
            (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y₀.filter (fun y => msg₀ y = m),
                (T.toVarProtocol.bitCost x y : ℝ)) ≤
              ((X.card : ℝ) * ((Y₀.filter fun y => msg₀ y = m).card : ℝ)) *
                (prepPotential X (Y₀.filter fun y => msg₀ y = m) I (J₀ m) +
                  (p₀.depth : ℝ) * C₀) := fun m =>
        ih₀ ⟨hnode.fixedX, hnode.denseX, (hpieces₀ m).2.1, (hpieces₀ m).2.2⟩
      have hsubT₁ : ∀ m : Fin k₁,
          ∃ T : SubcubeLikeTree γ O X (Y₁.filter fun y => msg₁ y = m) I (J₁ m),
            T.toVarProtocol.IsKraft ∧
            (∀ x ∈ X, ∀ y ∈ Y₁.filter (fun y => msg₁ y = m), T.run x y = some (p₁.run x y)) ∧
            (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y₁.filter (fun y => msg₁ y = m),
                (T.toVarProtocol.bitCost x y : ℝ)) ≤
              ((X.card : ℝ) * ((Y₁.filter fun y => msg₁ y = m).card : ℝ)) *
                (prepPotential X (Y₁.filter fun y => msg₁ y = m) I (J₁ m) +
                  (p₁.depth : ℝ) * C₀) := fun m =>
        ih₁ ⟨hnode.fixedX, hnode.denseX, (hpieces₁ m).2.1, (hpieces₁ m).2.2⟩
      choose T₀ hT₀ using hsubT₀
      choose T₁ hT₁ using hsubT₁
      let msg : (ιB → Bool) → Fin (k₀ + k₁) := fun y =>
        if s y = false then finSumFinEquiv (Sum.inl (msg₀ y))
        else finSumFinEquiv (Sum.inr (msg₁ y))
      let len : Fin (k₀ + k₁) → ℕ := fun idx =>
        match finSumFinEquiv.symm idx with
        | Sum.inl m => 1 + len₀ m
        | Sum.inr m => 1 + len₁ m
      let J' : Fin (k₀ + k₁) → Finset ιB := fun idx =>
        match finSumFinEquiv.symm idx with
        | Sum.inl m => J₀ m
        | Sum.inr m => J₁ m
      have hfilt_l : ∀ m : Fin k₀,
          Y₀.filter (fun y => msg₀ y = m) =
            Y.filter (fun y => msg y = finSumFinEquiv (Sum.inl m)) := by
        intro m; ext y; simp only [Y₀, msg, Finset.mem_filter]
        cases hs : s y with
        | false => simp
        | true =>
          simp only [Bool.true_eq_false, and_false, false_and, ↓reduceIte, false_iff, not_and]
          intro _ h
          have hval := congrArg Fin.val h
          simp at hval
          omega
      have hfilt_r : ∀ m : Fin k₁,
          Y₁.filter (fun y => msg₁ y = m) =
            Y.filter (fun y => msg y = finSumFinEquiv (Sum.inr m)) := by
        intro m; ext y; simp only [Y₁, msg, Finset.mem_filter]
        cases hs : s y with
        | false =>
          simp only [Bool.false_eq_true, and_false, false_and, ↓reduceIte, false_iff, not_and]
          intro _ h
          have hval := congrArg Fin.val h
          simp at hval
          omega
        | true => simp
      let next : ∀ idx : Fin (k₀ + k₁),
          SubcubeLikeTree γ O X (Y.filter fun y => msg y = idx) I (J' idx) := fun idx =>
        match h : finSumFinEquiv.symm idx with
        | Sum.inl m =>
          ((T₀ m).castY ((hfilt_l m).trans (by rw [← h, finSumFinEquiv.apply_symm_apply]))).castJ
            (by simp [J', h])
        | Sum.inr m =>
          ((T₁ m).castY ((hfilt_r m).trans (by rw [← h, finSumFinEquiv.apply_symm_apply]))).castJ
            (by simp [J', h])
      let T : SubcubeLikeTree γ O X Y I J :=
        .bob msg len hnode J' (fun idx => by
          dsimp only [J']
          cases finSumFinEquiv.symm idx with
          | inl m => exact hsub₀ m
          | inr m => exact hsub₁ m) next
      have hnext_l : ∀ m : Fin k₀,
          (next (finSumFinEquiv (Sum.inl m))).run = (T₀ m).run ∧
          (next (finSumFinEquiv (Sum.inl m))).toVarProtocol = (T₀ m).toVarProtocol := by
        intro m
        dsimp only [next]
        split
        · rename_i m' h'
          have hm : m' = m := Sum.inl.inj
            (((finSumFinEquiv.symm_apply_apply (Sum.inl m : Fin k₀ ⊕ Fin k₁)).symm.trans h').symm)
          subst hm
          exact ⟨by funext x y; rw [SubcubeLikeTree.run_castJ, SubcubeLikeTree.run_castY],
            by rw [SubcubeLikeTree.toVarProtocol_castJ, SubcubeLikeTree.toVarProtocol_castY]⟩
        · rename_i m' h'
          have hbad :=
            (finSumFinEquiv.symm_apply_apply (Sum.inl m : Fin k₀ ⊕ Fin k₁)).symm.trans h'
          cases hbad
      have hnext_r : ∀ m : Fin k₁,
          (next (finSumFinEquiv (Sum.inr m))).run = (T₁ m).run ∧
          (next (finSumFinEquiv (Sum.inr m))).toVarProtocol = (T₁ m).toVarProtocol := by
        intro m
        dsimp only [next]
        split
        · rename_i m' h'
          have hbad :=
            (finSumFinEquiv.symm_apply_apply (Sum.inr m : Fin k₀ ⊕ Fin k₁)).symm.trans h'
          cases hbad
        · rename_i m' h'
          have hm : m' = m := Sum.inr.inj
            (((finSumFinEquiv.symm_apply_apply (Sum.inr m : Fin k₀ ⊕ Fin k₁)).symm.trans h').symm)
          subst hm
          exact ⟨by funext x y; rw [SubcubeLikeTree.run_castJ, SubcubeLikeTree.run_castY],
            by rw [SubcubeLikeTree.toVarProtocol_castJ, SubcubeLikeTree.toVarProtocol_castY]⟩
      have hnext_run_eq : ∀ {i₁ i₂ : Fin (k₀ + k₁)}, i₁ = i₂ →
          (next i₁).run = (next i₂).run := by rintro _ _ rfl; rfl
      have hnext_vp_eq : ∀ {i₁ i₂ : Fin (k₀ + k₁)}, i₁ = i₂ →
          (next i₁).toVarProtocol = (next i₂).toVarProtocol := by rintro _ _ rfl; rfl
      refine ⟨T, ?_, ?_, ?_⟩
      · refine ⟨?_, fun idx => ?_⟩
        · rw [Fintype.sum_equiv finSumFinEquiv.symm _
            (fun z => (2 : ℝ) ^ (-(len (finSumFinEquiv z) : ℝ)))
            (fun idx => by simp), Fintype.sum_sum_type]
          have hhalf : ∀ n : ℕ, (2 : ℝ) ^ (-((1 + n : ℕ) : ℝ)) =
              (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
            intro n
            rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              Real.rpow_neg_one]
            norm_num
          simp only [len, Equiv.symm_apply_apply, hhalf, ← Finset.mul_sum, hkraft₀, hkraft₁]
          norm_num
        · cases h : finSumFinEquiv.symm idx with
          | inl m =>
            have hidx : idx = finSumFinEquiv (Sum.inl m) := by
              rw [← finSumFinEquiv.apply_symm_apply idx, h]
            dsimp only
            rw [hidx, (hnext_l m).2]
            exact (hT₀ m).1
          | inr m =>
            have hidx : idx = finSumFinEquiv (Sum.inr m) := by
              rw [← finSumFinEquiv.apply_symm_apply idx, h]
            dsimp only
            rw [hidx, (hnext_r m).2]
            exact (hT₁ m).1
      · intro x hx y hy
        simp only [T, SubcubeLikeTree.run_bob, Protocol.run]
        by_cases hs : s y = false
        · have hmsg : msg y = finSumFinEquiv (Sum.inl (msg₀ y)) := by simp [msg, hs]
          rw [hnext_run_eq hmsg, (hnext_l (msg₀ y)).1, hs]
          exact (hT₀ (msg₀ y)).2.1 x hx y
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy, hs⟩, rfl⟩)
        · have hst : s y = true := Bool.eq_true_of_not_eq_false hs
          have hmsg : msg y = finSumFinEquiv (Sum.inr (msg₁ y)) := by simp [msg, hst]
          rw [hnext_run_eq hmsg, (hnext_r (msg₁ y)).1, hst]
          exact (hT₁ (msg₁ y)).2.1 x hx y
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy, hst⟩, rfl⟩)
      · have hXpos : (0 : ℝ) < (X.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hnode.denseX.1)
        have hY₀pos : (0 : ℝ) < (Y₀.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hY₀ne)
        have hY₁pos : (0 : ℝ) < (Y₁.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hY₁ne)
        have hYcard_add : (Y₀.card : ℝ) + (Y₁.card : ℝ) = (Y.card : ℝ) := by
          have : Y₀.card + Y₁.card = Y.card := by
            rw [← Finset.card_union_of_disjoint hYdisj, hYunion]
          exact_mod_cast this
        have hYpos : (0 : ℝ) < (Y.card : ℝ) := by linarith
        have hpot_diff : ∀ {R : Finset (ιB → Bool)} (hRpos : (0 : ℝ) < (R.card : ℝ))
            {k : ℕ} {msgR : (ιB → Bool) → Fin k} {JR : Fin k → Finset ιB}
            (hsubR : ∀ m, J ⊆ JR m) (hpiecesR : ∀ m, (R.filter fun y => msgR y = m).Nonempty)
            (m : Fin k),
            prepPotential X (R.filter fun y => msgR y = m) I (JR m) =
              prepPotential X R I J +
                (Real.logb 2 ((R.card : ℝ) / ((R.filter fun y => msgR y = m).card : ℝ)) -
                  (((JR m).card - J.card : ℕ) : ℝ)) := by
          intro R hRpos k msgR JR hsubR hpiecesR m
          have hmpos : (0 : ℝ) < ((R.filter fun y => msgR y = m).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr (hpiecesR m))
          unfold prepPotential
          rw [Nat.cast_sub (Finset.card_le_card (hsubR m)),
            Real.logb_mul hXpos.ne' hmpos.ne', Real.logb_mul hXpos.ne' hRpos.ne',
            Real.logb_div hRpos.ne' hmpos.ne']
          push_cast; ring
        have hsum_Y₀ :
            ∑ m : Fin k₀, ((Y₀.filter fun y => msg₀ y = m).card : ℝ) = (Y₀.card : ℝ) := by
          exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter Y₀ Finset.univ msg₀).trans
            (by simp)
        have hsum_Y₁ :
            ∑ m : Fin k₁, ((Y₁.filter fun y => msg₁ y = m).card : ℝ) = (Y₁.card : ℝ) := by
          exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter Y₁ Finset.univ msg₁).trans
            (by simp)
        have hb0 := prep_half_bound (C₀ := C₀) (d := p₀.depth) hγ0 hXpos hY₀pos
          (fun m => ((Y₀.filter fun y => msg₀ y = m).card : ℝ)) len₀
          (fun m => Real.logb 2 ((Y₀.card : ℝ) / ((Y₀.filter fun y => msg₀ y = m).card : ℝ)) -
            (((J₀ m).card - J.card : ℕ) : ℝ))
          (fun m => ∑ x ∈ X, ∑ y ∈ Y₀.filter (fun y => msg₀ y = m),
            ((T₀ m).toVarProtocol.bitCost x y : ℝ))
          hsum_Y₀ hstep₀ (fun m => by
            rw [← hpot_diff hY₀pos hsub₀ (fun m' => (hpieces₀ m').1) m, mul_comm _ (X.card : ℝ)]
            exact (hT₀ m).2.2)
        have hb1 := prep_half_bound (C₀ := C₀) (d := p₁.depth) hγ0 hXpos hY₁pos
          (fun m => ((Y₁.filter fun y => msg₁ y = m).card : ℝ)) len₁
          (fun m => Real.logb 2 ((Y₁.card : ℝ) / ((Y₁.filter fun y => msg₁ y = m).card : ℝ)) -
            (((J₁ m).card - J.card : ℕ) : ℝ))
          (fun m => ∑ x ∈ X, ∑ y ∈ Y₁.filter (fun y => msg₁ y = m),
            ((T₁ m).toVarProtocol.bitCost x y : ℝ))
          hsum_Y₁ hstep₁ (fun m => by
            rw [← hpot_diff hY₁pos hsub₁ (fun m' => (hpieces₁ m').1) m, mul_comm _ (X.card : ℝ)]
            exact (hT₁ m).2.2)
        have hsplit_T :
            ∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ) =
              (∑ m : Fin k₀, (((Y₀.filter fun y => msg₀ y = m).card : ℝ) * (X.card : ℝ) *
                (1 + (len₀ m : ℝ)) +
                ∑ x ∈ X, ∑ y ∈ Y₀.filter (fun y => msg₀ y = m),
                  ((T₀ m).toVarProtocol.bitCost x y : ℝ))) +
              (∑ m : Fin k₁, (((Y₁.filter fun y => msg₁ y = m).card : ℝ) * (X.card : ℝ) *
                (1 + (len₁ m : ℝ)) +
                ∑ x ∈ X, ∑ y ∈ Y₁.filter (fun y => msg₁ y = m),
                  ((T₁ m).toVarProtocol.bitCost x y : ℝ))) := by
          have h1 :
              ∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ) =
                (∑ x ∈ X, ∑ y ∈ Y₀, (T.toVarProtocol.bitCost x y : ℝ)) +
                (∑ x ∈ X, ∑ y ∈ Y₁, (T.toVarProtocol.bitCost x y : ℝ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by
              rw [← Finset.sum_union hYdisj]
              exact congrArg (fun S => ∑ y ∈ S, (T.toVarProtocol.bitCost x y : ℝ)) hYunion.symm
          rw [h1]
          congr 1
          · have h2 : ∑ x ∈ X, ∑ y ∈ Y₀, (T.toVarProtocol.bitCost x y : ℝ) =
                ∑ m : Fin k₀, ∑ x ∈ X, ∑ y ∈ Y₀.filter (fun y => msg₀ y = m),
                  ((1 + len₀ m + (T₀ m).toVarProtocol.bitCost x y : ℕ) : ℝ) := by
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_fiberwise_of_maps_to (g := msg₀) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y hy => ?_
              have hy0 : s y = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
              have hmy : msg₀ y = m := (Finset.mem_filter.mp hy).2
              have hmsg : msg y = finSumFinEquiv (Sum.inl m) := by simp [msg, hy0, hmy]
              simp only [T, SubcubeLikeTree.toVarProtocol_bob, VarProtocol.bitCost_bob]
              rw [hnext_vp_eq hmsg, (hnext_l m).2, hmsg]
              simp [len]
            rw [h2]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp_rw [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul]
            ring
          · have h2 : ∑ x ∈ X, ∑ y ∈ Y₁, (T.toVarProtocol.bitCost x y : ℝ) =
                ∑ m : Fin k₁, ∑ x ∈ X, ∑ y ∈ Y₁.filter (fun y => msg₁ y = m),
                  ((1 + len₁ m + (T₁ m).toVarProtocol.bitCost x y : ℕ) : ℝ) := by
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_fiberwise_of_maps_to (g := msg₁) (t := Finset.univ)
                (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y hy => ?_
              have hy1 : s y = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
              have hmy : msg₁ y = m := (Finset.mem_filter.mp hy).2
              have hmsg : msg y = finSumFinEquiv (Sum.inr m) := by simp [msg, hy1, hmy]
              simp only [T, SubcubeLikeTree.toVarProtocol_bob, VarProtocol.bitCost_bob]
              rw [hnext_vp_eq hmsg, (hnext_r m).2, hmsg]
              simp [len]
            rw [h2]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp_rw [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul]
            ring
        have hpot0 : prepPotential X Y₀ I J =
            prepPotential X Y I J + Real.logb 2 ((Y.card : ℝ) / (Y₀.card : ℝ)) := by
          unfold prepPotential
          rw [Real.logb_mul hXpos.ne' hY₀pos.ne', Real.logb_mul hXpos.ne' hYpos.ne',
            Real.logb_div hYpos.ne' hY₀pos.ne']
          ring
        have hpot1 : prepPotential X Y₁ I J =
            prepPotential X Y I J + Real.logb 2 ((Y.card : ℝ) / (Y₁.card : ℝ)) := by
          unfold prepPotential
          rw [Real.logb_mul hXpos.ne' hY₁pos.ne', Real.logb_mul hXpos.ne' hYpos.ne',
            Real.logb_div hYpos.ne' hY₁pos.ne']
          ring
        have hbin := binary_entropy_sum_le hY₀pos hY₁pos hYcard_add
        have hd0 : (p₀.depth : ℝ) * C₀ ≤ (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * C₀ :=
          mul_le_mul_of_nonneg_right (by
            have : (p₀.depth : ℝ) + 1 ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by
              exact_mod_cast (show p₀.depth + 1 ≤ max p₀.depth p₁.depth + 1 by omega)
            linarith) hC₀_nonneg
        have hd1 : (p₁.depth : ℝ) * C₀ ≤ (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * C₀ :=
          mul_le_mul_of_nonneg_right (by
            have : (p₁.depth : ℝ) + 1 ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by
              exact_mod_cast (show p₁.depth + 1 ≤ max p₀.depth p₁.depth + 1 by omega)
            linarith) hC₀_nonneg
        rw [hsplit_T, mul_add]
        calc _ ≤ (Y₀.card : ℝ) * (X.card : ℝ) *
                  (prepPotential X Y₀ I J + (p₀.depth : ℝ) * C₀ + (2 + 2 / Real.log 2)) +
                (Y₁.card : ℝ) * (X.card : ℝ) *
                  (prepPotential X Y₁ I J + (p₁.depth : ℝ) * C₀ + (2 + 2 / Real.log 2)) :=
              add_le_add hb0 hb1
          _ ≤ (Y₀.card : ℝ) * (X.card : ℝ) *
                  (prepPotential X Y₀ I J +
                    (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * C₀ + (2 + 2 / Real.log 2)) +
                (Y₁.card : ℝ) * (X.card : ℝ) *
                  (prepPotential X Y₁ I J +
                    (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * C₀ + (2 + 2 / Real.log 2)) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (by linarith [hd0]) (by positivity))
                (mul_le_mul_of_nonneg_left (by linarith [hd1]) (by positivity))
          _ = (X.card : ℝ) *
                ((Y.card : ℝ) * (prepPotential X Y I J +
                  (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * C₀ + (2 + 2 / Real.log 2)) +
                ((Y₀.card : ℝ) * Real.logb 2 ((Y.card : ℝ) / (Y₀.card : ℝ)) +
                  (Y₁.card : ℝ) * Real.logb 2 ((Y.card : ℝ) / (Y₁.card : ℝ)))) := by
              rw [hpot0, hpot1, ← hYcard_add]; ring
          _ ≤ (X.card : ℝ) *
                ((Y.card : ℝ) * (prepPotential X Y I J +
                  (((Protocol.bob s p₀ p₁).depth : ℝ) - 1) * C₀ + (2 + 2 / Real.log 2)) +
                (Y.card : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith [hbin]) hXpos.le
          _ = ((X.card : ℝ) * (Y.card : ℝ)) *
                (prepPotential X Y I J + ((Protocol.bob s p₀ p₁).depth : ℝ) * C₀) := by
              dsimp only [C₀]; ring

/-- **Algorithm 1 (`alg:main`, `lem: fixed equal cc`, `main.tex:831-874`)**: any deterministic
communication protocol `p` on `{0, 1}^{ιA} × {0, 1}^{ιB}` can be simulated identically on any
`γ`-subcube-like rectangle `(X, Y, I, J)` by a Kraft-valid `γ`-subcube-like tree `T` whose expected
communication cost satisfies
`(1 - γ) * E_{X×Y}[bitCost(T)] ≤ Φ(X, Y, I, J) + (3 + 2 / ln 2) * p.depth`. -/
theorem exists_subcubeLikeTree_of_protocol (p : Protocol (ιA → Bool) (ιB → Bool) O)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {X : Finset (ιA → Bool)} {Y : Finset (ιB → Bool)} {I : Finset ιA} {J : Finset ιB}
    (hnode : IsGammaSubcubeLike γ X Y I J) :
    ∃ T : SubcubeLikeTree γ O X Y I J,
      T.toVarProtocol.IsKraft ∧
      (∀ x ∈ X, ∀ y ∈ Y, T.run x y = some (p.run x y)) ∧
      (1 - γ) * (∑ x ∈ X, ∑ y ∈ Y, (T.toVarProtocol.bitCost x y : ℝ)) ≤
        ((X.card : ℝ) * (Y.card : ℝ)) *
          (prepPotential X Y I J + (p.depth : ℝ) * (3 + 2 / Real.log 2)) := by
  induction p generalizing X Y I J with
  | output z =>
    refine ⟨.output z hnode, trivial, fun _ _ _ _ => rfl, ?_⟩
    simp only [SubcubeLikeTree.toVarProtocol_output, VarProtocol.bitCost_output, Nat.cast_zero,
      Finset.sum_const_zero, mul_zero, Protocol.depth, zero_mul, add_zero]
    exact mul_nonneg (by positivity) (prepPotential_nonneg hnode)
  | alice s p₀ p₁ ih₀ ih₁ =>
    exact exists_subcubeLikeTree_alice_step hγ0 hγ1 ih₀ ih₁ hnode
  | bob s p₀ p₁ ih₀ ih₁ =>
    exact exists_subcubeLikeTree_bob_step hγ0 hγ1 ih₀ ih₁ hnode

/-- **Protocol preprocessing (`cor:preproc`, `main.tex:793-801, 871-874`)**: for every deterministic
communication protocol `p` on `{0, 1}^{ιA} × {0, 1}^{ιB}`, density `0 ≤ γ < 1`, and error tolerance
`ε > 0`, there exists a Kraft-valid `γ`-subcube-like protocol `T'` of worst-case communication cost
at most `⌈((3 + 2 / ln 2) / (1 - γ)) * p.depth / ε⌉₊` that agrees with `some (p.run x y)` on all
but at most an `ε`-fraction of uniform inputs `(x, y)`. -/
theorem protocol_preprocessing [DecidableEq O] (p : Protocol (ιA → Bool) (ιB → Bool) O)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ε : ℝ} (hε : 0 < ε) :
    let B : ℕ := ⌈(((3 + 2 / Real.log 2) / (1 - γ)) * (p.depth : ℝ)) / ε⌉₊
    ∃ T' : SubcubeLikeTree γ O Finset.univ Finset.univ ∅ ∅,
      T'.toVarProtocol.IsKraft ∧
      T'.toVarProtocol.maxCost ≤ B ∧
      ((Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
          T'.run xy.1 xy.2 ≠ some (p.run xy.1 xy.2)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card ιA + Fintype.card ιB) ≤ ε := by
  intro B
  have hroot : IsGammaSubcubeLike γ (Finset.univ : Finset (ιA → Bool))
      (Finset.univ : Finset (ιB → Bool)) ∅ ∅ :=
    isGammaSubcubeLike_of_subcube
      ⟨fun _ => false, by ext x; simp⟩ ⟨fun _ => false, by ext y; simp⟩ hγ1.le
  obtain ⟨T, hK, hrun, hcost⟩ := exists_subcubeLikeTree_of_protocol p hγ0 hγ1 hroot
  refine ⟨T.truncateCost B, T.isKraft_truncateCost hK B, T.maxCost_truncateCost_le B, ?_⟩
  set N := Fintype.card ιA + Fintype.card ιB
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h1γ : 0 < 1 - γ := by linarith
  have hcards :
      ((Finset.univ : Finset (ιA → Bool)).card : ℝ) *
        ((Finset.univ : Finset (ιB → Bool)).card : ℝ) = (2 : ℝ) ^ N := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, N, pow_add]
    push_cast; ring
  have hpot0 : prepPotential (Finset.univ : Finset (ιA → Bool))
      (Finset.univ : Finset (ιB → Bool)) ∅ ∅ = 0 := by
    unfold prepPotential
    simp only [Finset.card_empty, add_zero, Nat.cast_zero, sub_zero]
    rw [hcards, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, sub_self]
  rw [hcards, hpot0, zero_add] at hcost
  have hexp :
      (∑ x : ιA → Bool, ∑ y : ιB → Bool, (T.toVarProtocol.bitCost x y : ℝ)) / (2 : ℝ) ^ N ≤
        ((3 + 2 / Real.log 2) / (1 - γ)) * (p.depth : ℝ) := by
    rw [div_le_iff₀ h2N]
    have hmul : (1 - γ) * (∑ x : ιA → Bool, ∑ y : ιB → Bool, (T.toVarProtocol.bitCost x y : ℝ)) ≤
        (1 - γ) * (((3 + 2 / Real.log 2) / (1 - γ)) * (p.depth : ℝ) * (2 : ℝ) ^ N) := by
      have hrhs : (1 - γ) * (((3 + 2 / Real.log 2) / (1 - γ)) * (p.depth : ℝ) * (2 : ℝ) ^ N) =
          (2 : ℝ) ^ N * ((p.depth : ℝ) * (3 + 2 / Real.log 2)) := by
        field_simp
      rw [hrhs]
      exact hcost
    exact le_of_mul_le_mul_left hmul h1γ
  by_cases hB0 : B = 0
  · have hdp0 : p.depth = 0 := by
      by_contra hne
      have : (0 : ℝ) < (p.depth : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 < B := Nat.ceil_pos.mpr (by positivity)
      omega
    rw [hdp0, Nat.cast_zero, mul_zero] at hexp
    have hsum0 : ∑ x : ιA → Bool, ∑ y : ιB → Bool, (T.toVarProtocol.bitCost x y : ℝ) = 0 :=
      le_antisymm (by simpa using (div_le_iff₀ h2N).mp hexp)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have hzero_all : ∀ x y, T.toVarProtocol.bitCost x y = 0 := fun x y => by
      have hle : (T.toVarProtocol.bitCost x y : ℝ) ≤ 0 :=
        (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ y)).trans
          ((Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
            (Finset.mem_univ x)).trans_eq hsum0)
      exact Nat.cast_eq_zero.mp (le_antisymm hle (Nat.cast_nonneg _))
    have hempty : (Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
        (T.truncateCost B).run xy.1 xy.2 ≠ some (p.run xy.1 xy.2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro xy _
      push Not
      rw [T.run_truncateCost_eq_of_le (by rw [hzero_all]; exact Nat.zero_le _)]
      exact hrun xy.1 (Finset.mem_univ _) xy.2 (Finset.mem_univ _)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hε.le
  · have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
    have hBge : (((3 + 2 / Real.log 2) / (1 - γ)) * (p.depth : ℝ)) / ε ≤ (B : ℝ) :=
      Nat.le_ceil _
    have hmarkov :
        (B : ℝ) * ((Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
            (T.truncateCost B).run xy.1 xy.2 ≠ some (p.run xy.1 xy.2)).card : ℝ) ≤
          ∑ x : ιA → Bool, ∑ y : ιB → Bool, (T.toVarProtocol.bitCost x y : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter,
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs with hne
      · have hgt : B < T.toVarProtocol.bitCost x y := by
          by_contra hle
          push Not at hle
          apply hne
          rw [T.run_truncateCost_eq_of_le hle]
          exact hrun x (Finset.mem_univ _) y (Finset.mem_univ _)
        have : (B : ℝ) ≤ (T.toVarProtocol.bitCost x y : ℝ) := Nat.cast_le.mpr hgt.le
        simpa using this
      · positivity
    calc ((Finset.univ.filter fun xy : (ιA → Bool) × (ιB → Bool) =>
            (T.truncateCost B).run xy.1 xy.2 ≠ some (p.run xy.1 xy.2)).card : ℝ) / (2 : ℝ) ^ N
        ≤ ((∑ x : ιA → Bool, ∑ y : ιB → Bool, (T.toVarProtocol.bitCost x y : ℝ)) / (2 : ℝ) ^ N) /
            (B : ℝ) := by
          rw [le_div_iff₀ hBpos, div_mul_eq_mul_div, mul_comm _ (B : ℝ)]
          exact div_le_div_of_nonneg_right hmarkov h2N.le
      _ ≤ (((3 + 2 / Real.log 2) / (1 - γ)) * (p.depth : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right hexp hBpos.le
      _ ≤ ε := by
          rw [div_le_iff₀ hBpos]
          exact ((div_le_iff₀ hε).mp hBge).trans_eq (mul_comm _ _)

end ProtocolPreprocessing

end Papers.arxiv_2411_03296
