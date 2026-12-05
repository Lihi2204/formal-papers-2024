module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs
public import Papers.arxiv_2409_16173.PopularBasics
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Claim 3 (`claim:aux`) and Canonical Alternating Walk Extraction

Provides Claim 3 (`claim_aux`, `main.tex:477-479`), the four canonical alternating walk types
(`ClosedAltWalk`, `MMAltWalk`, `NNAltWalk`, `MNAltWalk`, `AltWalk`), and the extraction of a
canonical `AltWalk` from any injective cyclic alternating walk in the auxiliary graph `H^k`
(`walk_of_step_cycle`, used by `PairingDecomposition.lean`).
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

/-! ### Claim 3 (`claim:aux`, `main.tex:477-479`) -/

section ClaimAux

/-- **Claim 3 (`claim:aux`, `main.tex:477-479`)**: given a finite vertex set `W`, an almost-perfect
matching `F` covering `W \ {v₀}` encoded by its involution `mate` (`mate v₀ = v₀`,
`∀ w, mate (mate w) = w`), and a nonempty symmetric edge relation `E` in which every `w ≠ v₀` has
degree at least `1`, there exists `L ≥ 1` and an injective cyclic sequence `w : ZMod L → W` with
`E (mate (w t)) (w (t + 1))` for all `t : ZMod L`. -/
theorem claim_aux {W : Type u} [Finite W] (v₀ : W) (mate : W → W)
    (hmate_v0 : mate v₀ = v₀)
    (hmate_inv : ∀ w, mate (mate w) = w)
    (E : W → W → Prop)
    (hEsym : ∀ x y, E x y → E y x)
    (hEne : ∃ x y, E x y)
    (hEdeg : ∀ w, w ≠ v₀ → ∃ u, E w u) :
    ∃ (L : ℕ) (_ : 0 < L) (w : ZMod L → W),
      Function.Injective w ∧
      ∀ t : ZMod L, E (mate (w t)) (w (t + 1)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let S := {x : W // ∃ y, E (mate x) y}
  have hmem_of_ne : ∀ x : W, x ≠ v₀ → ∃ y, E (mate x) y := by
    intro x hx
    have hmx : mate x ≠ v₀ := fun h => hx (by rw [← hmate_inv x, h, hmate_v0])
    exact hEdeg (mate x) hmx
  have hSne : Nonempty S := by
    obtain ⟨x, y, hxy⟩ := hEne
    exact ⟨⟨mate x, y, by rwa [hmate_inv]⟩⟩
  let nextS : S → S := fun x =>
    let y := x.2.choose
    have hxy : E (mate x.1) y := x.2.choose_spec
    ⟨y, if hy : y = v₀ then ⟨mate x.1, by rw [hy, hmate_v0]; exact hEsym _ _ (hy ▸ hxy)⟩
        else hmem_of_ne y hy⟩
  have hnext_E : ∀ x : S, E (mate x.1) (nextS x).1 := fun x => x.2.choose_spec
  let s₀ : S := Classical.choice hSne
  let seq : ℕ → S := fun k => nextS^[k] s₀
  have hseq_step : ∀ k, seq (k + 1) = nextS (seq k) := fun k =>
    Function.iterate_succ_apply' nextS k s₀
  have hrepeat : ∃ p q, p < q ∧ seq p = seq q := by
    have hnotinj : ¬ Function.Injective (fun k : Fin (Fintype.card S + 1) => seq k.val) := by
      intro hinj
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ⟨i.val, j.val, h, hij⟩
    · exact absurd (Fin.ext h) hne
    · exact ⟨j.val, i.val, h, hij.symm⟩
  let P : ℕ → Prop := fun q => ∃ p < q, seq p = seq q
  have hP : ∃ q, P q := by obtain ⟨p, q, h, he⟩ := hrepeat; exact ⟨q, p, h, he⟩
  let q₀ := Nat.find hP
  obtain ⟨p₀, hp₀_lt, hpq_eq⟩ := Nat.find_spec hP
  have hmin : ∀ i j, i < j → j < q₀ → seq i ≠ seq j := fun i j hij hjq heq =>
    Nat.find_min hP hjq ⟨i, hij, heq⟩
  let L : ℕ := q₀ - p₀
  have hL : 0 < L := by omega
  have : NeZero L := ⟨Nat.ne_of_gt hL⟩
  have hperiod : ∀ k, seq (p₀ + k + L) = seq (p₀ + k) := by
    intro k; induction k with
    | zero => rw [show p₀ + 0 + L = q₀ by omega, add_zero]; exact hpq_eq.symm
    | succ k ih =>
      rw [show p₀ + (k + 1) + L = (p₀ + k + L) + 1 by omega,
        show p₀ + (k + 1) = (p₀ + k) + 1 by omega, hseq_step, hseq_step, ih]
  have hsucc : ∀ t : ZMod L, nextS (seq (p₀ + t.val)) = seq (p₀ + (t + 1).val) := by
    intro t; rw [← hseq_step]
    have hlt : t.val < L := ZMod.val_lt t
    by_cases hlast : t.val + 1 = L
    · have ht1 : t + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add, hlast, ZMod.natCast_self]
      rw [ht1, ZMod.val_zero, add_zero, show p₀ + t.val + 1 = p₀ + 0 + L by omega,
        hperiod 0, add_zero]
    · have hval : (t + 1).val = t.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < L),
          Nat.mod_eq_of_lt (by omega : t.val + 1 < L)]
      rw [hval, add_assoc]
  refine ⟨L, hL, fun t => (seq (p₀ + t.val)).1, fun s t hst => ?_, fun t => ?_⟩
  · have hseq_eq : seq (p₀ + s.val) = seq (p₀ + t.val) := Subtype.ext hst
    have hs_lt : p₀ + s.val < q₀ := by have := ZMod.val_lt s; omega
    have ht_lt : p₀ + t.val < q₀ := by have := ZMod.val_lt t; omega
    refine ZMod.val_injective L ?_
    rcases lt_trichotomy s.val t.val with h | h | h
    · exact absurd hseq_eq (hmin _ _ (by omega) ht_lt)
    · exact h
    · exact absurd hseq_eq.symm (hmin _ _ (by omega) hs_lt)
  · have hE := hnext_E (seq (p₀ + t.val)); rwa [hsucc t] at hE

end ClaimAux

/-! ### Canonical Alternating Walk Types & Auxiliary Graph `H^k` -/

section WalkTypes

variable {V : Type u} {E : Type v}

/-- A closed alternating walk `e_0, f_0, ..., e_{m-1}, f_{m-1}` (`m ≥ 1`) in `G` supported on
`M`, `N`, and off-diagonal `φ` (`main.tex:515-522`). -/
structure ClosedAltWalk (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ) where
  /-- Number of `(M, N)` edge pairs (`m ≥ 1`). -/
  m : ℕ
  /-- Positivity `0 < m`. -/
  hm : 0 < m
  /-- `M`-edges along the closed walk. -/
  e : ZMod m → E
  /-- `N`-edges along the closed walk. -/
  f : ZMod m → E
  /-- Entry vertices `u_i` of `e_i = (u_i, v_i)`. -/
  u : ZMod m → V
  /-- Exit vertices `v_i` of `e_i = (u_i, v_i)`. -/
  v : ZMod m → V
  /-- Incidence of `e_i = (u_i, v_i)`. -/
  e_link : ∀ i, G.IsLink (e i) (u i) (v i)
  /-- Incidence of `f_i = (v_i, u_{i+1})`. -/
  f_link : ∀ i, G.IsLink (f i) (v i) (u (i + 1))
  /-- Positive `M`-weight on every `e_i`. -/
  e_pos : ∀ i, 0 < M (e i)
  /-- Positive `N`-weight on every `f_i`. -/
  f_pos : ∀ i, 0 < N (f i)
  /-- Adjacent edges at `v_i` are distinct (`e_i ≠ f_i`). -/
  e_ne_f_left : ∀ i, e i ≠ f i
  /-- Adjacent edges at `u_{i+1}` are distinct (`e_{i+1} ≠ f_i`). -/
  e_ne_f_right : ∀ i, e (i + 1) ≠ f i
  /-- Positive pairing mass at `v_i`. -/
  phi_left : ∀ i, 0 < φ (v i) (some (e i)) (some (f i))
  /-- Positive pairing mass at `u_{i+1}`. -/
  phi_right : ∀ i, 0 < φ (u (i + 1)) (some (e (i + 1))) (some (f i))

/-- An `M`-`M` open alternating walk `e_0, f_0, ..., f_{m-1}, e_m` (`m ≥ 0`). -/
structure MMAltWalk (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ) where
  /-- Number of `N`-edges (`m ≥ 0`; there are `m + 1` `M`-edges). -/
  m : ℕ
  /-- `M`-edges `e_0, ..., e_m`. -/
  e : Fin (m + 1) → E
  /-- `N`-edges `f_0, ..., f_{m-1}`. -/
  f : Fin m → E
  /-- Entry vertices `u_0, ..., u_m` of `e_i = (u_i, v_i)`. -/
  u : Fin (m + 1) → V
  /-- Exit vertices `v_0, ..., v_m` of `e_i = (u_i, v_i)`. -/
  v : Fin (m + 1) → V
  /-- Incidence of `e_i = (u_i, v_i)`. -/
  e_link : ∀ i, G.IsLink (e i) (u i) (v i)
  /-- Incidence of `f_i = (v_i, u_{i+1})`. -/
  f_link : ∀ i : Fin m, G.IsLink (f i) (v i.castSucc) (u i.succ)
  /-- Positive `M`-weight on every `e_i`. -/
  e_pos : ∀ i, 0 < M (e i)
  /-- Positive `N`-weight on every `f_i`. -/
  f_pos : ∀ i, 0 < N (f i)
  /-- Distinct adjacent edges at `v_i`. -/
  e_ne_f_left : ∀ i : Fin m, e i.castSucc ≠ f i
  /-- Distinct adjacent edges at `u_{i+1}`. -/
  e_ne_f_right : ∀ i : Fin m, e i.succ ≠ f i
  /-- Positive pairing mass `(e_0, ∅)` at `u_0`. -/
  phi_start : 0 < φ (u 0) (some (e 0)) none
  /-- Positive pairing mass `(e_m, ∅)` at `v_m`. -/
  phi_end : 0 < φ (v (Fin.last m)) (some (e (Fin.last m))) none
  /-- Positive pairing mass at `v_i`. -/
  phi_left : ∀ i : Fin m, 0 < φ (v i.castSucc) (some (e i.castSucc)) (some (f i))
  /-- Positive pairing mass at `u_{i+1}`. -/
  phi_right : ∀ i : Fin m, 0 < φ (u i.succ) (some (e i.succ)) (some (f i))

/-- An `N`-`N` open alternating walk `f_0, e_0, ..., e_{m-1}, f_m` (`m ≥ 0`). -/
structure NNAltWalk (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ) where
  /-- Number of `M`-edges (`m ≥ 0`; there are `m + 1` `N`-edges). -/
  m : ℕ
  /-- `N`-edges `f_0, ..., f_m`. -/
  f : Fin (m + 1) → E
  /-- `M`-edges `e_0, ..., e_{m-1}`. -/
  e : Fin m → E
  /-- Start vertices `v_0, ..., v_m` of `f_i = (v_i, u_i)`. -/
  v : Fin (m + 1) → V
  /-- End vertices `u_0, ..., u_m` of `f_i = (v_i, u_i)`. -/
  u : Fin (m + 1) → V
  /-- Incidence of `f_i = (v_i, u_i)`. -/
  f_link : ∀ i, G.IsLink (f i) (v i) (u i)
  /-- Incidence of `e_i = (u_i, v_{i+1})`. -/
  e_link : ∀ i : Fin m, G.IsLink (e i) (u i.castSucc) (v i.succ)
  /-- Positive `N`-weight on every `f_i`. -/
  f_pos : ∀ i, 0 < N (f i)
  /-- Positive `M`-weight on every `e_i`. -/
  e_pos : ∀ i, 0 < M (e i)
  /-- Distinct adjacent edges at `u_i`. -/
  e_ne_f_left : ∀ i : Fin m, e i ≠ f i.castSucc
  /-- Distinct adjacent edges at `v_{i+1}`. -/
  e_ne_f_right : ∀ i : Fin m, e i ≠ f i.succ
  /-- Positive pairing mass `(∅, f_0)` at `v_0`. -/
  phi_start : 0 < φ (v 0) none (some (f 0))
  /-- Positive pairing mass `(∅, f_m)` at `u_m`. -/
  phi_end : 0 < φ (u (Fin.last m)) none (some (f (Fin.last m)))
  /-- Positive pairing mass at `u_i`. -/
  phi_left : ∀ i : Fin m, 0 < φ (u i.castSucc) (some (e i)) (some (f i.castSucc))
  /-- Positive pairing mass at `v_{i+1}`. -/
  phi_right : ∀ i : Fin m, 0 < φ (v i.succ) (some (e i)) (some (f i.succ))

/-- An `M`-`N` open alternating walk `e_0, f_0, ..., e_{m-1}, f_{m-1}` (`m ≥ 1`). -/
structure MNAltWalk (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ) where
  /-- Number of `(M, N)` edge pairs (`m ≥ 1`). -/
  m : ℕ
  /-- Positivity `0 < m`. -/
  hm : 0 < m
  /-- `M`-edges `e_0, ..., e_{m-1}`. -/
  e : Fin m → E
  /-- `N`-edges `f_0, ..., f_{m-1}`. -/
  f : Fin m → E
  /-- Entry vertices `u_0, ..., u_{m-1}` of `e_i = (u_i, v_i)`. -/
  u : Fin m → V
  /-- Exit vertices `v_0, ..., v_{m-1}` of `e_i = (u_i, v_i)`. -/
  v : Fin m → V
  /-- Terminal vertex `wEnd` of `f_{m-1} = (v_{m-1}, wEnd)`. -/
  wEnd : V
  /-- Incidence of `e_i = (u_i, v_i)`. -/
  e_link : ∀ i, G.IsLink (e i) (u i) (v i)
  /-- Incidence of `f_i = (v_i, u_{i+1})` for `i + 1 < m`. -/
  f_link_mid : ∀ i : Fin (m - 1),
    G.IsLink (f ⟨i.val, by omega⟩) (v ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)
  /-- Incidence of the last `N`-edge `f_{m-1} = (v_{m-1}, wEnd)`. -/
  f_link_last : G.IsLink (f ⟨m - 1, by omega⟩) (v ⟨m - 1, by omega⟩) wEnd
  /-- Positive `M`-weight on every `e_i`. -/
  e_pos : ∀ i, 0 < M (e i)
  /-- Positive `N`-weight on every `f_i`. -/
  f_pos : ∀ i, 0 < N (f i)
  /-- Distinct adjacent edges at `v_i`. -/
  e_ne_f_left : ∀ i, e i ≠ f i
  /-- Distinct adjacent edges at `u_{i+1}`. -/
  e_ne_f_right : ∀ i : Fin (m - 1), e ⟨i.val + 1, by omega⟩ ≠ f ⟨i.val, by omega⟩
  /-- Positive pairing mass `(e_0, ∅)` at `u_0`. -/
  phi_start : 0 < φ (u ⟨0, hm⟩) (some (e ⟨0, hm⟩)) none
  /-- Positive pairing mass `(∅, f_{m-1})` at `wEnd`. -/
  phi_end : 0 < φ wEnd none (some (f ⟨m - 1, by omega⟩))
  /-- Positive pairing mass at `v_i`. -/
  phi_left : ∀ i, 0 < φ (v i) (some (e i)) (some (f i))
  /-- Positive pairing mass at `u_{i+1}`. -/
  phi_right : ∀ i : Fin (m - 1),
    0 < φ (u ⟨i.val + 1, by omega⟩) (some (e ⟨i.val + 1, by omega⟩)) (some (f ⟨i.val, by omega⟩))

/-- The four canonical alternating walk types arising from Claim 3 on `H^k`. -/
inductive AltWalk (G : Multigraph V E) (M N : E → ℝ) (φ : V → Option E → Option E → ℝ) where
  /-- Closed alternating walk (`#N - #M = 0`). -/
  | closed (P : ClosedAltWalk G M N φ)
  /-- `M`-`M` open alternating walk (`#N - #M = -1`). -/
  | mm (P : MMAltWalk G M N φ)
  /-- `N`-`N` open alternating walk (`#N - #M = +1`). -/
  | nn (P : NNAltWalk G M N φ)
  /-- `M`-`N` open alternating walk (`#N - #M = 0`). -/
  | mn (P : MNAltWalk G M N φ)

/-- Total vote sum along a closed alternating walk. -/
noncomputable def ClosedAltWalk.voteSum {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : ClosedAltWalk I.graph M N φ) : ℝ :=
  have : NeZero P.m := ⟨Nat.ne_of_gt P.hm⟩
  ∑ i : ZMod P.m,
    (I.vote (P.v i) (some (P.e i)) (some (P.f i)) +
     I.vote (P.u (i + 1)) (some (P.e (i + 1))) (some (P.f i)))

/-- Semantic equation for `ClosedAltWalk.voteSum`. -/
theorem ClosedAltWalk.voteSum_eq {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : ClosedAltWalk I.graph M N φ) [NeZero P.m] :
    P.voteSum (I := I) = ∑ i : ZMod P.m,
      (I.vote (P.v i) (some (P.e i)) (some (P.f i)) +
       I.vote (P.u (i + 1)) (some (P.e (i + 1))) (some (P.f i))) := by
  unfold ClosedAltWalk.voteSum; congr

/-- Total vote sum along an `M`-`M` alternating walk. -/
noncomputable def MMAltWalk.voteSum {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : MMAltWalk I.graph M N φ) : ℝ :=
  2 + ∑ i : Fin P.m,
    (I.vote (P.v i.castSucc) (some (P.e i.castSucc)) (some (P.f i)) +
     I.vote (P.u i.succ) (some (P.e i.succ)) (some (P.f i)))

/-- Semantic equation for `MMAltWalk.voteSum`. -/
theorem MMAltWalk.voteSum_eq {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : MMAltWalk I.graph M N φ) :
    P.voteSum (I := I) = 2 + ∑ i : Fin P.m,
      (I.vote (P.v i.castSucc) (some (P.e i.castSucc)) (some (P.f i)) +
       I.vote (P.u i.succ) (some (P.e i.succ)) (some (P.f i))) := by rfl

/-- Total vote sum along an `N`-`N` alternating walk. -/
noncomputable def NNAltWalk.voteSum {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : NNAltWalk I.graph M N φ) : ℝ :=
  -2 + ∑ i : Fin P.m,
    (I.vote (P.u i.castSucc) (some (P.e i)) (some (P.f i.castSucc)) +
     I.vote (P.v i.succ) (some (P.e i)) (some (P.f i.succ)))

/-- Semantic equation for `NNAltWalk.voteSum`. -/
theorem NNAltWalk.voteSum_eq {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : NNAltWalk I.graph M N φ) :
    P.voteSum (I := I) = -2 + ∑ i : Fin P.m,
      (I.vote (P.u i.castSucc) (some (P.e i)) (some (P.f i.castSucc)) +
       I.vote (P.v i.succ) (some (P.e i)) (some (P.f i.succ))) := by rfl

/-- Total vote sum along an `M`-`N` alternating walk. -/
noncomputable def MNAltWalk.voteSum {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : MNAltWalk I.graph M N φ) : ℝ :=
  (∑ i : Fin P.m, I.vote (P.v i) (some (P.e i)) (some (P.f i))) +
  (∑ i : Fin (P.m - 1),
    I.vote (P.u ⟨i.val + 1, by have := P.hm; omega⟩)
      (some (P.e ⟨i.val + 1, by have := P.hm; omega⟩))
      (some (P.f ⟨i.val, by have := P.hm; omega⟩)))

/-- Semantic equation for `MNAltWalk.voteSum`. -/
theorem MNAltWalk.voteSum_eq {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : MNAltWalk I.graph M N φ) :
    P.voteSum (I := I) =
      (∑ i : Fin P.m, I.vote (P.v i) (some (P.e i)) (some (P.f i))) +
      (∑ i : Fin (P.m - 1),
        I.vote (P.u ⟨i.val + 1, by have := P.hm; omega⟩)
          (some (P.e ⟨i.val + 1, by have := P.hm; omega⟩))
          (some (P.f ⟨i.val, by have := P.hm; omega⟩))) := by rfl

/-- Total vote sum of a canonical alternating walk (`main.tex:521, 625`). -/
@[expose] noncomputable def AltWalk.voteSum {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} : AltWalk I.graph M N φ → ℝ
  | .closed P => P.voteSum
  | .mm P => P.voteSum
  | .nn P => P.voteSum
  | .mn P => P.voteSum

/-- Vote sum of an `N`-`N` alternating walk wrapper. -/
theorem AltWalk.voteSum_nn {I : StrictRoommatesInstance V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : NNAltWalk I.graph M N φ) :
    (AltWalk.nn P).voteSum (I := I) = P.voteSum (I := I) := by rfl

/-- Net edge count difference `#N - #M ∈ {-1, 0, +1}` of a canonical alternating walk. -/
@[expose] def AltWalk.sizeDiff {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} : AltWalk G M N φ → ℝ
  | .closed _ => 0
  | .mm _ => -1
  | .nn _ => 1
  | .mn _ => 0

/-- Net size difference of a closed alternating walk is `0`. -/
theorem AltWalk.sizeDiff_closed {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : ClosedAltWalk G M N φ) :
    (AltWalk.closed P).sizeDiff = 0 := by rfl

/-- Net size difference of an `M`-`M` alternating walk is `-1`. -/
theorem AltWalk.sizeDiff_mm {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : MMAltWalk G M N φ) :
    (AltWalk.mm P).sizeDiff = -1 := by rfl

/-- Net size difference of an `M`-`N` alternating walk is `0`. -/
theorem AltWalk.sizeDiff_mn {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} (P : MNAltWalk G M N φ) :
    (AltWalk.mn P).sizeDiff = 0 := by rfl

/-- Half-edge `(side, e, v)` of `G` (`false` = `M`-side `e_M^v`, `true` = `N`-side `e_N^v`). -/
abbrev HalfEdge (G : Multigraph V E) := { p : Bool × E × V // G.Inc p.2.1 p.2.2 }

/-- Involution `mate` on `Option (HalfEdge G)`: fixes `none` (`v^∅`) and swaps endpoints of each
half-edge. -/
@[expose] noncomputable def halfMate (G : Multigraph V E) :
    Option (HalfEdge G) → Option (HalfEdge G)
  | none => none
  | some ⟨(side, e, v), hv⟩ => some ⟨(side, e, otherEnd G e v), inc_otherEnd hv⟩

theorem halfMate_inv (G : Multigraph V E) (x : Option (HalfEdge G)) :
    halfMate G (halfMate G x) = x := by
  cases x with
  | none => rfl
  | some h =>
    rcases h with ⟨⟨side, e, v⟩, hv⟩
    dsimp only [halfMate]
    congr 1; apply Subtype.ext; dsimp only
    rw [otherEnd_otherEnd hv]

/-- Maps an `E`-edge `{a, b}` of `H^k` to its underlying pairing triple `(v, x, y)`. -/
@[expose] def pairTriple {G : Multigraph V E} :
    Option (HalfEdge G) → Option (HalfEdge G) → Option (V × Option E × Option E)
  | some ⟨(false, e, v), _⟩, some ⟨(true, f, _), _⟩ => some (v, some e, some f)
  | some ⟨(true, f, v), _⟩, some ⟨(false, e, _), _⟩ => some (v, some e, some f)
  | some ⟨(false, e, v), _⟩, none => some (v, some e, none)
  | none, some ⟨(false, e, v), _⟩ => some (v, some e, none)
  | some ⟨(true, f, v), _⟩, none => some (v, none, some f)
  | none, some ⟨(true, f, v), _⟩ => some (v, none, some f)
  | _, _ => none

/-- Symmetric `E`-adjacency in `H^k` induced by an off-diagonal pairing `ψ`. -/
@[expose] def pairAdj {G : Multigraph V E} (ψ : V → Option E → Option E → ℝ) :
    Option (HalfEdge G) → Option (HalfEdge G) → Prop
  | some ⟨(false, e, v), _⟩, some ⟨(true, f, w), _⟩ => v = w ∧ 0 < ψ v (some e) (some f)
  | some ⟨(true, f, w), _⟩, some ⟨(false, e, v), _⟩ => v = w ∧ 0 < ψ v (some e) (some f)
  | some ⟨(false, e, v), _⟩, none => 0 < ψ v (some e) none
  | none, some ⟨(false, e, v), _⟩ => 0 < ψ v (some e) none
  | some ⟨(true, f, v), _⟩, none => 0 < ψ v none (some f)
  | none, some ⟨(true, f, v), _⟩ => 0 < ψ v none (some f)
  | _, _ => False

theorem pairAdj_symm {G : Multigraph V E} (ψ : V → Option E → Option E → ℝ)
    {a b : Option (HalfEdge G)} (h : pairAdj ψ a b) : pairAdj ψ b a := by
  rcases a with _ | ⟨⟨sa, _, _⟩, _⟩ <;> rcases b with _ | ⟨⟨sb, _, _⟩, _⟩
  · exact h
  · cases sb <;> exact h
  · cases sa <;> exact h
  · cases sa <;> cases sb <;> exact h

theorem pairAdj_triple_pos {G : Multigraph V E} {ψ : V → Option E → Option E → ℝ}
    {a b : Option (HalfEdge G)} (h : pairAdj ψ a b) :
    ∃ t, pairTriple a b = some t ∧ 0 < ψ t.1 t.2.1 t.2.2 := by
  rcases a with _ | ⟨⟨sa, ea, va⟩, _⟩ <;> rcases b with _ | ⟨⟨sb, eb, vb⟩, _⟩
  · exact absurd h id
  · cases sb <;> exact ⟨_, rfl, h⟩
  · cases sa <;> exact ⟨_, rfl, h⟩
  · cases sa <;> cases sb
    · exact absurd h id
    · exact ⟨(va, some ea, some eb), rfl, h.2⟩
    · rcases h with ⟨rfl, hpos⟩; exact ⟨(vb, some eb, some ea), rfl, hpos⟩
    · exact absurd h id

theorem pairTriple_symm_of_adj {G : Multigraph V E} {ψ : V → Option E → Option E → ℝ}
    {a b : Option (HalfEdge G)} (h : pairAdj ψ a b) : pairTriple a b = pairTriple b a := by
  rcases a with _ | ⟨⟨sa, _, _⟩, _⟩ <;> rcases b with _ | ⟨⟨sb, _, _⟩, _⟩
  · rfl
  · cases sb <;> rfl
  · cases sa <;> rfl
  · cases sa <;> cases sb
    · exact absurd h id
    · dsimp only [pairTriple]; rw [h.1]
    · dsimp only [pairTriple]; rw [h.1]
    · exact absurd h id

/-- Balanced residual state `(Mk, Nk, ψ)` maintained throughout the iterative walk-peeling loop
(`main.tex:466-469, 488, 513`). -/
structure BalancedState [Fintype E] (G : Multigraph V E) (M N : E → ℝ)
    (φ : V → Option E → Option E → ℝ)
    (Mk Nk : E → ℝ) (ψ : V → Option E → Option E → ℝ) : Prop where
  /-- Residual pairing is nonnegative everywhere. -/
  nonneg : ∀ w x y, 0 ≤ ψ w x y
  /-- Residual pairing vanishes on all diagonal entries `(x, x)`. -/
  diag_zero : ∀ w x, ψ w x x = 0
  /-- Positive residual pairing implies positive original pairing. -/
  le_orig_phi : ∀ w x y, 0 < ψ w x y → 0 < φ w x y
  /-- Positive residual `M`-weight implies positive original `M`-weight. -/
  le_orig_M : ∀ e, 0 < Mk e → 0 < M e
  /-- Positive residual `N`-weight implies positive original `N`-weight. -/
  le_orig_N : ∀ e, 0 < Nk e → 0 < N e
  /-- Positive `ψ w (some e) y` implies `e` is incident to `w`. -/
  supp_left : ∀ w e y, 0 < ψ w (some e) y → G.Inc e w
  /-- Positive `ψ w x (some f)` implies `f` is incident to `w`. -/
  supp_right : ∀ w x f, 0 < ψ w x (some f) → G.Inc f w
  /-- Row marginals equal `Mk e` at every incident vertex. -/
  row_sum : ∀ e w, G.Inc e w → ∑ y ∈ optIncEdges G w, ψ w (some e) y = Mk e
  /-- Column marginals equal `Nk f` at every incident vertex. -/
  col_sum : ∀ f w, G.Inc f w → ∑ x ∈ optIncEdges G w, ψ w x (some f) = Nk f

/-- Vote value of step `t` along a cyclic walk `w : ZMod L → Option (HalfEdge G)`. -/
@[expose] noncomputable def cycleStepVote (I : StrictRoommatesInstance V E) {L : ℕ}
    (w : ZMod L → Option (HalfEdge I.graph)) (t : ZMod L) : ℝ :=
  match pairTriple (halfMate I.graph (w t)) (w (t + 1)) with
  | some (v, x, y) => I.vote v x y
  | none => 0

/-- Expansion of `cycleStepVote` in terms of `pairTriple`. -/
theorem cycleStepVote_eq (I : StrictRoommatesInstance V E) {L : ℕ}
    (w : ZMod L → Option (HalfEdge I.graph)) (t : ZMod L) :
    cycleStepVote I w t =
      match pairTriple (halfMate I.graph (w t)) (w (t + 1)) with
      | some (v, x, y) => I.vote v x y
      | none => 0 := by rfl

/-- Predicate testing whether an optional half-edge lies on side `b` (`false = M`, `true = N`). -/
@[expose] def isSide {G : Multigraph V E} (b : Bool) : Option (HalfEdge G) → Prop
  | some h => h.1.1 = b
  | none => False

/-- `none` never satisfies `isSide b`. -/
theorem isSide_none {G : Multigraph V E} (b : Bool) : isSide (G := G) b none ↔ False := by rfl

/-- `some h` satisfies `isSide b` iff `h.1.1 = b`. -/
theorem isSide_some {G : Multigraph V E} (b : Bool) (h : HalfEdge G) :
    isSide b (some h) ↔ h.1.1 = b := by rfl

/-- Net count `#(N-vertices) - #(M-vertices)` along a cyclic walk `w` in `H^k`. -/
noncomputable def cycleSizeDiff (G : Multigraph V E) {L : ℕ} [NeZero L]
    (w : ZMod L → Option (HalfEdge G)) : ℝ := by
  classical
  exact ((Finset.univ.filter fun t : ZMod L => isSide true (w t)).card : ℝ) -
    ((Finset.univ.filter fun t : ZMod L => isSide false (w t)).card : ℝ)

/-- Semantic equation for `cycleSizeDiff`. -/
theorem cycleSizeDiff_eq (G : Multigraph V E) {L : ℕ} [NeZero L]
    (w : ZMod L → Option (HalfEdge G)) [DecidablePred fun t => isSide true (w t)]
    [DecidablePred fun t => isSide false (w t)] :
    cycleSizeDiff G w =
      ((Finset.univ.filter fun t : ZMod L => isSide true (w t)).card : ℝ) -
      ((Finset.univ.filter fun t : ZMod L => isSide false (w t)).card : ℝ) := by
  unfold cycleSizeDiff; congr!

private def zmodEquivFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun t := ⟨t.val, ZMod.val_lt t⟩
  invFun k := (k.val : ZMod n)
  left_inv t := ZMod.natCast_zmod_val t
  right_inv k := Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])

private lemma hM_pos_of_adj [Fintype E] {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} {Mk Nk : E → ℝ} {ψ : V → Option E → Option E → ℝ}
    (hS : BalancedState G M N φ Mk Nk ψ) {e : E} {v : V} {hv : G.Inc e v}
    {b : Option (HalfEdge G)} (hadj : pairAdj ψ (some ⟨(false, e, v), hv⟩) b) : 0 < M e := by
  have hMk : 0 < Mk e := by
    rw [← hS.row_sum e v hv]
    cases b with
    | none =>
      exact lt_of_lt_of_le hadj
        (Finset.single_le_sum (fun y _ => hS.nonneg v (some e) y) (none_mem_optIncEdges G v))
    | some hb =>
      rcases hb with ⟨⟨sb, eb, wb⟩, _⟩
      cases sb
      · exact absurd hadj id
      · exact lt_of_lt_of_le hadj.2
          (Finset.single_le_sum (fun y _ => hS.nonneg v (some e) y)
            ((some_mem_optIncEdges G).mpr (hS.supp_right v (some e) eb hadj.2)))
  exact hS.le_orig_M e hMk

private lemma hN_pos_of_adj [Fintype E] {G : Multigraph V E} {M N : E → ℝ}
    {φ : V → Option E → Option E → ℝ} {Mk Nk : E → ℝ} {ψ : V → Option E → Option E → ℝ}
    (hS : BalancedState G M N φ Mk Nk ψ) {f : E} {v : V} {hv : G.Inc f v}
    {b : Option (HalfEdge G)} (hadj : pairAdj ψ (some ⟨(true, f, v), hv⟩) b) : 0 < N f := by
  have hNk : 0 < Nk f := by
    rw [← hS.col_sum f v hv]
    cases b with
    | none =>
      exact lt_of_lt_of_le hadj
        (Finset.single_le_sum (fun x _ => hS.nonneg v x (some f)) (none_mem_optIncEdges G v))
    | some hb =>
      rcases hb with ⟨⟨sb, eb, wb⟩, _⟩
      cases sb
      · rcases hadj with ⟨rfl, hpos⟩
        exact lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun x _ => hS.nonneg wb x (some f))
            ((some_mem_optIncEdges G).mpr (hS.supp_left wb eb (some f) hpos)))
      · exact absurd hadj id
  exact hS.le_orig_N f hNk

private lemma sum_range_two_mul_shift {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∀ n, ∑ k ∈ Finset.range (2 * n), g (k + 1) =
      (∑ j : Fin n, g (2 * j.val + 1)) + (∑ j : Fin n, g (2 * j.val + 2)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, show 2 * n + 1 + 1 = 2 * n + 2 by omega]
    ac_rfl

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∀ n, ∑ k ∈ Finset.range (2 * n), g k =
      ∑ j : Fin n, (g (2 * j.val) + g (2 * j.val + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ac_rfl

private lemma card_image_fin_two_mul_add {m L c : ℕ} (h : ∀ j : Fin m, 2 * j.val + c < L) :
    (Finset.univ.image fun j : Fin m => (⟨2 * j.val + c, h j⟩ : Fin L)).card = m := by
  rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp at this; omega)), Finset.card_fin]

private lemma side_flip_of_adj {G : Multigraph V E} {ψ : V → Option E → Option E → ℝ}
    {s₁ s₂ : Bool} {e₁ e₂ : E} {v₁ v₂ : V} {h₁ : G.Inc e₁ v₁} {h₂ : G.Inc e₂ v₂}
    (hadj : pairAdj ψ (halfMate G (some ⟨(s₁, e₁, v₁), h₁⟩)) (some ⟨(s₂, e₂, v₂), h₂⟩)) :
    s₂ = !s₁ ∧ otherEnd G e₁ v₁ = v₂ := by
  dsimp only [halfMate] at hadj
  cases s₁ <;> cases s₂
  · exact absurd hadj id
  · exact ⟨rfl, hadj.1⟩
  · exact ⟨rfl, hadj.1.symm⟩
  · exact absurd hadj id

/-- Open walk extraction when `w 0 = none`, `w t ≠ none` for `t ≠ 0`, and `w 1` starts on a given
side `s₀` (handles `MM`, `MN`, and `NN` uniformly). -/
private lemma openWalk_of_rooted_cycle [Fintype E] {I : StrictRoommatesInstance V E}
    {M N : E → ℝ} {φ : V → Option E → Option E → ℝ}
    {Mk Nk : E → ℝ} {ψ : V → Option E → Option E → ℝ}
    (hS : BalancedState I.graph M N φ Mk Nk ψ)
    {L : ℕ} (hL2 : 2 ≤ L) [NeZero L]
    {w : ZMod L → Option (HalfEdge I.graph)}
    (hw0 : w 0 = none)
    (hw_ne : ∀ t : ZMod L, t ≠ 0 → w t ≠ none)
    (hw_adj : ∀ t : ZMod L, pairAdj ψ (halfMate I.graph (w t)) (w (t + 1)))
    (hstart_ok : ∀ h, w 1 = some h → h.1.1 = false ∨ Even L) :
    ∃ P : AltWalk I.graph M N φ,
      P.voteSum (I := I) = ∑ t : ZMod L, cycleStepVote I w t ∧
      P.sizeDiff = cycleSizeDiff I.graph w := by
  classical
  have hne_of_pos : ∀ {v e f}, 0 < ψ v (some e) (some f) → e ≠ f := by
    intro v e f h heq; subst heq; linarith [hS.diag_zero v (some e)]
  have hex_he : ∀ k : ℕ, 1 ≤ k → k < L → ∃ h : HalfEdge I.graph, w (k : ZMod L) = some h := by
    intro k hk1 hkL
    have hne0 : (k : ZMod L) ≠ 0 := fun h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hkL] at hv; omega
    cases hwk : w (k : ZMod L) with
    | none => exact absurd hwk (hw_ne _ hne0)
    | some h => exact ⟨h, rfl⟩
  let heAt (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L) : HalfEdge I.graph := (hex_he k hk1 hkL).choose
  have hheAt : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L), w (k : ZMod L) = some (heAt k hk1 hkL) :=
    fun k hk1 hkL => (hex_he k hk1 hkL).choose_spec
  let sideAt (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L) : Bool := (heAt k hk1 hkL).1.1
  let edgeAt (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L) : E := (heAt k hk1 hkL).1.2.1
  let vertAt (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L) : V := (heAt k hk1 hkL).1.2.2
  have hincAt : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L),
      I.graph.Inc (edgeAt k hk1 hkL) (vertAt k hk1 hkL) :=
    fun k hk1 hkL => (heAt k hk1 hkL).2
  have hstep_rel : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k + 1 < L),
      sideAt (k + 1) (by omega) hkL = !(sideAt k hk1 (by omega)) ∧
      otherEnd I.graph (edgeAt k hk1 (by omega)) (vertAt k hk1 (by omega)) =
        vertAt (k + 1) (by omega) hkL := by
    intro k hk1 hkL
    have hadj := hw_adj (k : ZMod L)
    have h2 : w ((k : ZMod L) + 1) = some (heAt (k + 1) (by omega) hkL) := by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact hheAt (k + 1) (by omega) hkL
    rw [hheAt k hk1 (by omega), h2] at hadj
    exact side_flip_of_adj hadj
  have hside_parity : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k < L),
      sideAt k hk1 hkL = if Even (k - 1) then sideAt 1 (by omega) (by omega)
                         else !(sideAt 1 (by omega) (by omega)) := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro hk1 hkL
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [(hstep_rel k (by omega) hkL).1, ih (by omega) (by omega)]
        have hev : Even k ↔ ¬ Even (k - 1) := by
          rw [show k = (k - 1) + 1 by omega]; exact Nat.even_add_one
        by_cases h : Even (k - 1) <;> simp [h, hev]
  have hsum_range : ∑ t : ZMod L, cycleStepVote I w t =
      ∑ k ∈ Finset.range L, cycleStepVote I w (k : ZMod L) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv (zmodEquivFin L).symm _ _ fun _ => rfl).symm
  have hcard_side : ∀ (b : Bool),
      (Finset.univ.filter fun t : ZMod L => isSide b (w t)).card =
      (Finset.univ.filter fun k : Fin L =>
        ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt = b).card := by
    intro b
    refine Finset.card_bij (fun t _ => zmodEquivFin L t) (fun t ht => ?_)
      (fun a _ c _ h => (zmodEquivFin L).injective h)
      (fun k hk => ⟨(k.val : ZMod L), ?_, (zmodEquivFin L).right_inv k⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have ht0 : t ≠ 0 := fun h0 => by rw [h0, hw0] at ht; exact ht
      have hv_pos : 1 ≤ (zmodEquivFin L t).val := by
        have hv0 : t.val ≠ 0 := fun hv => ht0 (by rw [← ZMod.natCast_zmod_val t, hv, Nat.cast_zero])
        change 1 ≤ t.val; omega
      refine ⟨hv_pos, ?_⟩
      have hcast : (((zmodEquivFin L t).val : ℕ) : ZMod L) = t := ZMod.natCast_zmod_val t
      have hwt := hheAt (zmodEquivFin L t).val hv_pos (zmodEquivFin L t).isLt
      rw [hcast] at hwt; rw [hwt] at ht; exact ht
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      obtain ⟨hk1, hsb⟩ := hk
      rw [hheAt k.val hk1 k.isLt]; exact hsb
  have hcnt_eq : cycleSizeDiff I.graph w =
      ((Finset.univ.filter fun k : Fin L => ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt =
        true).card : ℝ) -
      ((Finset.univ.filter fun k : Fin L => ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt =
        false).card : ℝ) := by
    unfold cycleSizeDiff
    rw [hcard_side true, hcard_side false]
  cases hs1 : sideAt 1 (by omega) (by omega) with
  | false =>
    rcases Nat.even_or_odd L with ⟨m1, hm1⟩ | ⟨m, hm⟩
    · -- Case MM: `L = 2 * m + 2`, `sideAt 1 = false`.
      let m : ℕ := m1 - 1
      have hLm : L = 2 * m + 2 := by omega
      have hodd_f : ∀ (j : ℕ) (hj : j ≤ m),
          sideAt (2 * j + 1) (by omega) (by omega) = false := fun j hj => by
        rw [hside_parity (2 * j + 1) (by omega) (by omega), hs1]
        have hev : Even (2 * j + 1 - 1) := ⟨j, by omega⟩
        simp only [hev, ↓reduceIte]
      have heven_t : ∀ (j : ℕ) (hj : j < m),
          sideAt (2 * j + 2) (by omega) (by omega) = true := fun j hj => by
        rw [hside_parity (2 * j + 2) (by omega) (by omega), hs1]
        have ho : ¬ Even (2 * j + 2 - 1) := by
          rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega]; exact Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
        simp only [ho, ↓reduceIte, Bool.not_false]
      let eF : Fin (m + 1) → E := fun j => edgeAt (2 * j.val + 1) (by omega) (by omega)
      let fF : Fin m → E := fun j => edgeAt (2 * j.val + 2) (by omega) (by omega)
      let uF : Fin (m + 1) → V := fun j => vertAt (2 * j.val + 1) (by omega) (by omega)
      let vF : Fin (m + 1) → V := fun j => otherEnd I.graph (eF j) (uF j)
      have hwM : ∀ (j : ℕ) (hj : j ≤ m),
          w ((2 * j + 1 : ℕ) : ZMod L) =
            some ⟨(false, eF ⟨j, by omega⟩, uF ⟨j, by omega⟩),
              hincAt (2 * j + 1) (by omega) (by omega)⟩ := by
        intro j hj
        rw [hheAt (2 * j + 1) (by omega) (by omega)]
        congr 1; apply Subtype.ext; exact Prod.ext (hodd_f j hj) rfl
      have hwN : ∀ (j : ℕ) (hj : j < m),
          w ((2 * j + 2 : ℕ) : ZMod L) =
            some ⟨(true, fF ⟨j, hj⟩, vF ⟨j, by omega⟩), by
              dsimp only [fF, vF, eF, uF]
              rw [(hstep_rel (2 * j + 1) (by omega) (by omega)).2]
              exact hincAt (2 * j + 2) (by omega) (by omega)⟩ := by
        intro j hj
        rw [hheAt (2 * j + 2) (by omega) (by omega)]
        congr 1; apply Subtype.ext
        exact Prod.ext (heven_t j hj)
          (Prod.ext rfl (hstep_rel (2 * j + 1) (by omega) (by omega)).2.symm)
      have hphi_0 : 0 < ψ (uF 0) (some (eF 0)) none := by
        have h := hw_adj 0; rw [hw0, zero_add] at h
        have h1 := hwM 0 (by omega); simp only [mul_zero, zero_add, Nat.cast_one] at h1
        rw [h1] at h; exact h
      have hphi_last : 0 < ψ (vF (Fin.last m)) (some (eF (Fin.last m))) none := by
        have h := hw_adj ((2 * m + 1 : ℕ) : ZMod L)
        have h0 : ((2 * m + 1 : ℕ) : ZMod L) + 1 = 0 := by
          rw [show ((2 * m + 1 : ℕ) : ZMod L) + 1 = ((2 * m + 2 : ℕ) : ZMod L) by push_cast; ring,
            show 2 * m + 2 = L by omega, ZMod.natCast_self]
        rw [h0, hw0, hwM m (le_refl m)] at h; exact h
      have hphi_L : ∀ j : Fin m, 0 < ψ (vF j.castSucc) (some (eF j.castSucc)) (some (fF j)) := by
        intro j
        have h := hw_adj ((2 * j.val + 1 : ℕ) : ZMod L)
        rw [show ((2 * j.val + 1 : ℕ) : ZMod L) + 1 = ((2 * j.val + 2 : ℕ) : ZMod L) by
          push_cast; ring, hwM j.val (by omega), hwN j.val j.isLt] at h
        exact h.2
      have hphi_R : ∀ j : Fin m, 0 < ψ (uF j.succ) (some (eF j.succ)) (some (fF j)) := by
        intro j
        have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L)
        rw [show ((2 * j.val + 2 : ℕ) : ZMod L) + 1 = ((2 * (j.val + 1) + 1 : ℕ) : ZMod L) by
          push_cast; ring, hwN j.val j.isLt, hwM (j.val + 1) (by omega)] at h
        exact h.2
      let P : MMAltWalk I.graph M N φ := {
        m := m, e := eF, f := fF, u := uF, v := vF
        e_link := fun j => isLink_otherEnd (hincAt (2 * j.val + 1) (by omega) (by omega))
        f_link := fun j => by
          have h1 := (hstep_rel (2 * j.val + 1) (by omega) (by omega)).2
          have h2 := (hstep_rel (2 * j.val + 2) (by omega) (by omega)).2
          have hl := isLink_otherEnd (hincAt (2 * j.val + 2) (by omega) (by omega))
          dsimp only [fF, vF, uF, eF]; rw [h2, ← h1] at hl; exact hl
        e_pos := fun j => hM_pos_of_adj hS (by
          have h := hw_adj ((2 * j.val + 1 : ℕ) : ZMod L); rw [hwM j.val (by omega)] at h
          exact h)
        f_pos := fun j => hN_pos_of_adj hS (by
          have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L); rw [hwN j.val j.isLt] at h
          exact h)
        e_ne_f_left := fun j => hne_of_pos (hphi_L j)
        e_ne_f_right := fun j => hne_of_pos (hphi_R j)
        phi_start := hS.le_orig_phi _ _ _ hphi_0
        phi_end := hS.le_orig_phi _ _ _ hphi_last
        phi_left := fun j => hS.le_orig_phi _ _ _ (hphi_L j)
        phi_right := fun j => hS.le_orig_phi _ _ _ (hphi_R j)
      }
      refine ⟨AltWalk.mm P, ?_, ?_⟩
      · have hr : Finset.range L = Finset.range (2 * m + 2) := by rw [hLm]
        rw [hsum_range, hr, Finset.sum_range_succ, Finset.sum_range_succ',
          sum_range_two_mul_shift (fun k => cycleStepVote I w (k : ZMod L)) m]
        have hsv0 : cycleStepVote I w ((0 : ℕ) : ZMod L) = 1 := by
          dsimp only [cycleStepVote]; rw [Nat.cast_zero, hw0, zero_add]
          have h1 := hwM 0 (by omega); simp only [mul_zero, zero_add, Nat.cast_one] at h1
          rw [h1]; simp [halfMate, pairTriple]
        have hsvlast : cycleStepVote I w ((2 * m + 1 : ℕ) : ZMod L) = 1 := by
          dsimp only [cycleStepVote]
          have h0 : ((2 * m + 1 : ℕ) : ZMod L) + 1 = 0 := by
            rw [show ((2 * m + 1 : ℕ) : ZMod L) + 1 = ((2 * m + 2 : ℕ) : ZMod L) by
              push_cast; ring, show 2 * m + 2 = L by omega, ZMod.natCast_self]
          rw [h0, hw0, hwM m (le_refl m)]; simp [halfMate, pairTriple]
        have hsvL : ∀ j : Fin m, cycleStepVote I w ((2 * j.val + 1 : ℕ) : ZMod L) =
            I.vote (P.v j.castSucc) (some (P.e j.castSucc)) (some (P.f j)) := fun j => by
          dsimp only [cycleStepVote]
          rw [show ((2 * j.val + 1 : ℕ) : ZMod L) + 1 = ((2 * j.val + 2 : ℕ) : ZMod L) by
            push_cast; ring, hwM j.val (by omega), hwN j.val j.isLt]; rfl
        have hsvR : ∀ j : Fin m, cycleStepVote I w ((2 * j.val + 2 : ℕ) : ZMod L) =
            I.vote (P.u j.succ) (some (P.e j.succ)) (some (P.f j)) := fun j => by
          dsimp only [cycleStepVote]
          have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L)
          rw [show ((2 * j.val + 2 : ℕ) : ZMod L) + 1 = ((2 * (j.val + 1) + 1 : ℕ) : ZMod L) by
            push_cast; ring, hwN j.val j.isLt, hwM (j.val + 1) (by omega)] at h ⊢
          dsimp only [halfMate, pairTriple, P] at h ⊢; rw [← h.1]
        rw [hsv0, hsvlast, Finset.sum_congr rfl fun j _ => hsvL j,
          Finset.sum_congr rfl fun j _ => hsvR j]
        change 2 + ∑ j : Fin m, (_ + _) = _
        rw [Finset.sum_add_distrib]; ring
      · rw [hcnt_eq]
        have hT : (Finset.univ.filter fun k : Fin L =>
            ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt = true) =
            Finset.univ.image (fun j : Fin m => (⟨2 * j.val + 2, by omega⟩ : Fin L)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hk1, hst⟩
            rw [hside_parity k.val hk1 k.isLt, hs1] at hst
            have hnot : ¬ Even (k.val - 1) := fun hev => by simp [hev] at hst
            obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hnot
            exact ⟨⟨j, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨j, rfl⟩; exact ⟨by dsimp; omega, heven_t j.val j.isLt⟩
        have hF : (Finset.univ.filter fun k : Fin L =>
            ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt = false) =
            Finset.univ.image (fun j : Fin (m + 1) => (⟨2 * j.val + 1, by omega⟩ : Fin L)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hk1, hsf⟩
            rw [hside_parity k.val hk1 k.isLt, hs1] at hsf
            have hev : Even (k.val - 1) := by by_contra hn; simp [hn] at hsf
            obtain ⟨j, hj⟩ := hev
            exact ⟨⟨j, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨j, rfl⟩; exact ⟨by dsimp; omega, hodd_f j.val (by omega)⟩
        rw [hT, hF, card_image_fin_two_mul_add, card_image_fin_two_mul_add]
        change (-1 : ℝ) = _; push_cast; ring
    · -- Case MN: `L = 2 * m + 1` (`m ≥ 1`), `sideAt 1 = false`.
      have hm_pos : 0 < m := by omega
      have hodd_f : ∀ (j : ℕ) (hj : j < m),
          sideAt (2 * j + 1) (by omega) (by omega) = false := fun j hj => by
        rw [hside_parity (2 * j + 1) (by omega) (by omega), hs1]
        have hev : Even (2 * j + 1 - 1) := ⟨j, by omega⟩
        simp only [hev, ↓reduceIte]
      have heven_t : ∀ (j : ℕ) (hj : j < m),
          sideAt (2 * j + 2) (by omega) (by omega) = true := fun j hj => by
        rw [hside_parity (2 * j + 2) (by omega) (by omega), hs1]
        have ho : ¬ Even (2 * j + 2 - 1) := by
          rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega]; exact Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
        simp only [ho, ↓reduceIte, Bool.not_false]
      let eF : Fin m → E := fun j => edgeAt (2 * j.val + 1) (by omega) (by omega)
      let fF : Fin m → E := fun j => edgeAt (2 * j.val + 2) (by omega) (by omega)
      let uF : Fin m → V := fun j => vertAt (2 * j.val + 1) (by omega) (by omega)
      let vF : Fin m → V := fun j => otherEnd I.graph (eF j) (uF j)
      let wEnd : V := otherEnd I.graph (fF ⟨m - 1, by omega⟩) (vF ⟨m - 1, by omega⟩)
      have hwM : ∀ (j : ℕ) (hj : j < m),
          w ((2 * j + 1 : ℕ) : ZMod L) =
            some ⟨(false, eF ⟨j, hj⟩, uF ⟨j, hj⟩), hincAt (2 * j + 1) (by omega) (by omega)⟩ := by
        intro j hj
        rw [hheAt (2 * j + 1) (by omega) (by omega)]
        congr 1; apply Subtype.ext; exact Prod.ext (hodd_f j hj) rfl
      have hwN : ∀ (j : ℕ) (hj : j < m),
          w ((2 * j + 2 : ℕ) : ZMod L) =
            some ⟨(true, fF ⟨j, hj⟩, vF ⟨j, hj⟩), by
              dsimp only [fF, vF, eF, uF]
              rw [(hstep_rel (2 * j + 1) (by omega) (by omega)).2]
              exact hincAt (2 * j + 2) (by omega) (by omega)⟩ := by
        intro j hj
        rw [hheAt (2 * j + 2) (by omega) (by omega)]
        congr 1; apply Subtype.ext
        exact Prod.ext (heven_t j hj)
          (Prod.ext rfl (hstep_rel (2 * j + 1) (by omega) (by omega)).2.symm)
      have hphi_0 : 0 < ψ (uF ⟨0, hm_pos⟩) (some (eF ⟨0, hm_pos⟩)) none := by
        have h := hw_adj 0; rw [hw0, zero_add] at h
        have h1 := hwM 0 hm_pos; simp only [mul_zero, zero_add, Nat.cast_one] at h1
        rw [h1] at h; exact h
      have hphi_last : 0 < ψ wEnd none (some (fF ⟨m - 1, by omega⟩)) := by
        have h := hw_adj ((2 * (m - 1) + 2 : ℕ) : ZMod L)
        have h0 : ((2 * (m - 1) + 2 : ℕ) : ZMod L) + 1 = 0 := by
          rw [show ((2 * (m - 1) + 2 : ℕ) : ZMod L) + 1 = ((2 * (m - 1) + 3 : ℕ) : ZMod L) by
            push_cast; ring, show 2 * (m - 1) + 3 = L by omega, ZMod.natCast_self]
        rw [h0, hw0, hwN (m - 1) (by omega)] at h; exact h
      have hphi_L : ∀ j : Fin m, 0 < ψ (vF j) (some (eF j)) (some (fF j)) := by
        intro j
        have h := hw_adj ((2 * j.val + 1 : ℕ) : ZMod L)
        rw [show ((2 * j.val + 1 : ℕ) : ZMod L) + 1 = ((2 * j.val + 2 : ℕ) : ZMod L) by
          push_cast; ring, hwM j.val j.isLt, hwN j.val j.isLt] at h
        exact h.2
      have hphi_R : ∀ j : Fin (m - 1),
          0 < ψ (uF ⟨j.val + 1, by omega⟩) (some (eF ⟨j.val + 1, by omega⟩))
            (some (fF ⟨j.val, by omega⟩)) := by
        intro j
        have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L)
        rw [show ((2 * j.val + 2 : ℕ) : ZMod L) + 1 = ((2 * (j.val + 1) + 1 : ℕ) : ZMod L) by
          push_cast; ring, hwN j.val (by omega), hwM (j.val + 1) (by omega)] at h
        exact h.2
      let P : MNAltWalk I.graph M N φ := {
        m := m, hm := hm_pos, e := eF, f := fF, u := uF, v := vF, wEnd := wEnd
        e_link := fun j => isLink_otherEnd (hincAt (2 * j.val + 1) (by omega) (by omega))
        f_link_mid := fun j => by
          have h1 := (hstep_rel (2 * j.val + 1) (by omega) (by omega)).2
          have h2 := (hstep_rel (2 * j.val + 2) (by omega) (by omega)).2
          have hl := isLink_otherEnd (hincAt (2 * j.val + 2) (by omega) (by omega))
          dsimp only [fF, vF, uF, eF]; rw [h2, ← h1] at hl; exact hl
        f_link_last := by
          have h1 := (hstep_rel (2 * (m - 1) + 1) (by omega) (by omega)).2
          have hl := isLink_otherEnd (hincAt (2 * (m - 1) + 2) (by omega) (by omega))
          dsimp only [fF, vF, wEnd, eF, uF]; rwa [← h1] at hl
        e_pos := fun j => hM_pos_of_adj hS (by
          have h := hw_adj ((2 * j.val + 1 : ℕ) : ZMod L); rw [hwM j.val j.isLt] at h; exact h)
        f_pos := fun j => hN_pos_of_adj hS (by
          have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L); rw [hwN j.val j.isLt] at h; exact h)
        e_ne_f_left := fun j => hne_of_pos (hphi_L j)
        e_ne_f_right := fun j => hne_of_pos (hphi_R j)
        phi_start := hS.le_orig_phi _ _ _ hphi_0
        phi_end := hS.le_orig_phi _ _ _ hphi_last
        phi_left := fun j => hS.le_orig_phi _ _ _ (hphi_L j)
        phi_right := fun j => hS.le_orig_phi _ _ _ (hphi_R j)
      }
      refine ⟨AltWalk.mn P, ?_, ?_⟩
      · have hr : Finset.range L = Finset.range (2 * m + 1) := by rw [hm]
        rw [hsum_range, hr, Finset.sum_range_succ',
          sum_range_two_mul_shift (fun k => cycleStepVote I w (k : ZMod L)) m]
        have hsplit_m : ∑ j : Fin m, cycleStepVote I w ((2 * j.val + 2 : ℕ) : ZMod L) =
            (∑ j : Fin (m - 1), cycleStepVote I w ((2 * j.val + 2 : ℕ) : ZMod L)) +
            cycleStepVote I w ((2 * (m - 1) + 2 : ℕ) : ZMod L) := by
          have hmeq : m = (m - 1) + 1 := by omega
          have h2 : ∑ j : Fin m, cycleStepVote I w ((2 * j.val + 2 : ℕ) : ZMod L) =
              ∑ j : Fin ((m - 1) + 1), cycleStepVote I w ((2 * j.val + 2 : ℕ) : ZMod L) :=
            Fintype.sum_equiv (finCongr hmeq) _ _ fun j => by simp
          rw [h2, Fin.sum_univ_castSucc]; simp
        rw [hsplit_m]
        have hsv0 : cycleStepVote I w ((0 : ℕ) : ZMod L) = 1 := by
          dsimp only [cycleStepVote]; rw [Nat.cast_zero, hw0, zero_add]
          have h1 := hwM 0 hm_pos; simp only [mul_zero, zero_add, Nat.cast_one] at h1
          rw [h1]; simp [halfMate, pairTriple]
        have hsvlast : cycleStepVote I w ((2 * (m - 1) + 2 : ℕ) : ZMod L) = -1 := by
          dsimp only [cycleStepVote]
          have h0 : ((2 * (m - 1) + 2 : ℕ) : ZMod L) + 1 = 0 := by
            rw [show ((2 * (m - 1) + 2 : ℕ) : ZMod L) + 1 = ((2 * (m - 1) + 3 : ℕ) : ZMod L) by
              push_cast; ring, show 2 * (m - 1) + 3 = L by omega, ZMod.natCast_self]
          rw [h0, hw0, hwN (m - 1) (by omega)]; simp [halfMate, pairTriple]
        have hsvL : ∀ j : Fin m, cycleStepVote I w ((2 * j.val + 1 : ℕ) : ZMod L) =
            I.vote (P.v j) (some (P.e j)) (some (P.f j)) := fun j => by
          dsimp only [cycleStepVote]
          rw [show ((2 * j.val + 1 : ℕ) : ZMod L) + 1 = ((2 * j.val + 2 : ℕ) : ZMod L) by
            push_cast; ring, hwM j.val j.isLt, hwN j.val j.isLt]; rfl
        have hsvR : ∀ j : Fin (m - 1), cycleStepVote I w ((2 * j.val + 2 : ℕ) : ZMod L) =
            I.vote (P.u ⟨j.val + 1, by dsimp only [P]; omega⟩)
              (some (P.e ⟨j.val + 1, by dsimp only [P]; omega⟩))
              (some (P.f ⟨j.val, by dsimp only [P]; omega⟩)) := fun j => by
          dsimp only [cycleStepVote]
          have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L)
          rw [show ((2 * j.val + 2 : ℕ) : ZMod L) + 1 = ((2 * (j.val + 1) + 1 : ℕ) : ZMod L) by
            push_cast; ring, hwN j.val (by omega), hwM (j.val + 1) (by omega)] at h ⊢
          dsimp only [halfMate, pairTriple, P] at h ⊢; rw [← h.1]
        rw [hsv0, hsvlast, Finset.sum_congr rfl fun j _ => hsvL j,
          Finset.sum_congr rfl fun j _ => hsvR j]
        change _ + _ = _; ring
      · rw [hcnt_eq]
        have hT : (Finset.univ.filter fun k : Fin L =>
            ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt = true) =
            Finset.univ.image (fun j : Fin m => (⟨2 * j.val + 2, by omega⟩ : Fin L)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hk1, hst⟩
            rw [hside_parity k.val hk1 k.isLt, hs1] at hst
            have hnot : ¬ Even (k.val - 1) := fun hev => by simp [hev] at hst
            obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hnot
            exact ⟨⟨j, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨j, rfl⟩; exact ⟨by dsimp; omega, heven_t j.val j.isLt⟩
        have hF : (Finset.univ.filter fun k : Fin L =>
            ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt = false) =
            Finset.univ.image (fun j : Fin m => (⟨2 * j.val + 1, by omega⟩ : Fin L)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hk1, hsf⟩
            rw [hside_parity k.val hk1 k.isLt, hs1] at hsf
            have hev : Even (k.val - 1) := by by_contra hn; simp [hn] at hsf
            obtain ⟨j, hj⟩ := hev
            exact ⟨⟨j, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨j, rfl⟩; exact ⟨by dsimp; omega, hodd_f j.val j.isLt⟩
        rw [hT, hF, card_image_fin_two_mul_add, card_image_fin_two_mul_add]
        change (0 : ℝ) = _; ring
  | true =>
    have hLeven : Even L := by
      rcases hstart_ok (heAt 1 (by omega) (by omega)) (by simpa using hheAt 1 (by omega) (by omega))
        with hf | hev
      · exact absurd (hs1.symm.trans hf) (by decide)
      · exact hev
    obtain ⟨m1, hm1⟩ := hLeven
    let m : ℕ := m1 - 1
    have hLm : L = 2 * m + 2 := by omega
    have hodd_t : ∀ (j : ℕ) (hj : j ≤ m),
        sideAt (2 * j + 1) (by omega) (by omega) = true := fun j hj => by
      rw [hside_parity (2 * j + 1) (by omega) (by omega), hs1]
      have hev : Even (2 * j + 1 - 1) := ⟨j, by omega⟩
      simp only [hev, ↓reduceIte]
    have heven_f : ∀ (j : ℕ) (hj : j < m),
        sideAt (2 * j + 2) (by omega) (by omega) = false := fun j hj => by
      rw [hside_parity (2 * j + 2) (by omega) (by omega), hs1]
      have ho : ¬ Even (2 * j + 2 - 1) := by
        rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega]; exact Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
      simp only [ho, ↓reduceIte, Bool.not_true]
    let fF : Fin (m + 1) → E := fun j => edgeAt (2 * j.val + 1) (by omega) (by omega)
    let eF : Fin m → E := fun j => edgeAt (2 * j.val + 2) (by omega) (by omega)
    let vF : Fin (m + 1) → V := fun j => vertAt (2 * j.val + 1) (by omega) (by omega)
    let uF : Fin (m + 1) → V := fun j => otherEnd I.graph (fF j) (vF j)
    have hwN : ∀ (j : ℕ) (hj : j ≤ m),
        w ((2 * j + 1 : ℕ) : ZMod L) =
          some ⟨(true, fF ⟨j, by omega⟩, vF ⟨j, by omega⟩),
            hincAt (2 * j + 1) (by omega) (by omega)⟩ := by
      intro j hj
      rw [hheAt (2 * j + 1) (by omega) (by omega)]
      congr 1; apply Subtype.ext; exact Prod.ext (hodd_t j hj) rfl
    have hwM : ∀ (j : ℕ) (hj : j < m),
        w ((2 * j + 2 : ℕ) : ZMod L) =
          some ⟨(false, eF ⟨j, hj⟩, uF ⟨j, by omega⟩), by
            dsimp only [eF, uF, fF, vF]
            rw [(hstep_rel (2 * j + 1) (by omega) (by omega)).2]
            exact hincAt (2 * j + 2) (by omega) (by omega)⟩ := by
      intro j hj
      rw [hheAt (2 * j + 2) (by omega) (by omega)]
      congr 1; apply Subtype.ext
      exact Prod.ext (heven_f j hj)
        (Prod.ext rfl (hstep_rel (2 * j + 1) (by omega) (by omega)).2.symm)
    have hphi_0 : 0 < ψ (vF 0) none (some (fF 0)) := by
      have h := hw_adj 0; rw [hw0, zero_add] at h
      have h1 := hwN 0 (by omega); simp only [mul_zero, zero_add, Nat.cast_one] at h1
      rw [h1] at h; exact h
    have hphi_last : 0 < ψ (uF (Fin.last m)) none (some (fF (Fin.last m))) := by
      have h := hw_adj ((2 * m + 1 : ℕ) : ZMod L)
      have h0 : ((2 * m + 1 : ℕ) : ZMod L) + 1 = 0 := by
        rw [show ((2 * m + 1 : ℕ) : ZMod L) + 1 = ((2 * m + 2 : ℕ) : ZMod L) by push_cast; ring,
          show 2 * m + 2 = L by omega, ZMod.natCast_self]
      rw [h0, hw0, hwN m (le_refl m)] at h; exact h
    have hphi_L : ∀ j : Fin m, 0 < ψ (uF j.castSucc) (some (eF j)) (some (fF j.castSucc)) := by
      intro j
      have h := hw_adj ((2 * j.val + 1 : ℕ) : ZMod L)
      rw [show ((2 * j.val + 1 : ℕ) : ZMod L) + 1 = ((2 * j.val + 2 : ℕ) : ZMod L) by
        push_cast; ring, hwN j.val (by omega), hwM j.val j.isLt] at h
      exact h.2
    have hphi_R : ∀ j : Fin m, 0 < ψ (vF j.succ) (some (eF j)) (some (fF j.succ)) := by
      intro j
      have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L)
      rw [show ((2 * j.val + 2 : ℕ) : ZMod L) + 1 = ((2 * (j.val + 1) + 1 : ℕ) : ZMod L) by
        push_cast; ring, hwM j.val j.isLt, hwN (j.val + 1) (by omega)] at h
      dsimp only [halfMate, pairAdj] at h
      rw [h.1] at h
      exact h.2
    let P : NNAltWalk I.graph M N φ := {
      m := m, f := fF, e := eF, v := vF, u := uF
      f_link := fun j => isLink_otherEnd (hincAt (2 * j.val + 1) (by omega) (by omega))
      e_link := fun j => by
        have h1 := (hstep_rel (2 * j.val + 1) (by omega) (by omega)).2
        have h2 := (hstep_rel (2 * j.val + 2) (by omega) (by omega)).2
        have hl := isLink_otherEnd (hincAt (2 * j.val + 2) (by omega) (by omega))
        dsimp only [eF, uF, vF, fF]; rw [h2, ← h1] at hl; exact hl
      f_pos := fun j => hN_pos_of_adj hS (by
        have h := hw_adj ((2 * j.val + 1 : ℕ) : ZMod L); rw [hwN j.val (by omega)] at h; exact h)
      e_pos := fun j => hM_pos_of_adj hS (by
        have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L); rw [hwM j.val j.isLt] at h; exact h)
      e_ne_f_left := fun j => hne_of_pos (hphi_L j)
      e_ne_f_right := fun j => hne_of_pos (hphi_R j)
      phi_start := hS.le_orig_phi _ _ _ hphi_0
      phi_end := hS.le_orig_phi _ _ _ hphi_last
      phi_left := fun j => hS.le_orig_phi _ _ _ (hphi_L j)
      phi_right := fun j => hS.le_orig_phi _ _ _ (hphi_R j)
    }
    refine ⟨AltWalk.nn P, ?_, ?_⟩
    · have hr : Finset.range L = Finset.range (2 * m + 2) := by rw [hLm]
      rw [hsum_range, hr, Finset.sum_range_succ, Finset.sum_range_succ',
        sum_range_two_mul_shift (fun k => cycleStepVote I w (k : ZMod L)) m]
      have hsv0 : cycleStepVote I w ((0 : ℕ) : ZMod L) = -1 := by
        dsimp only [cycleStepVote]; rw [Nat.cast_zero, hw0, zero_add]
        have h1 := hwN 0 (by omega); simp only [mul_zero, zero_add, Nat.cast_one] at h1
        rw [h1]; simp [halfMate, pairTriple]
      have hsvlast : cycleStepVote I w ((2 * m + 1 : ℕ) : ZMod L) = -1 := by
        dsimp only [cycleStepVote]
        have h0 : ((2 * m + 1 : ℕ) : ZMod L) + 1 = 0 := by
          rw [show ((2 * m + 1 : ℕ) : ZMod L) + 1 = ((2 * m + 2 : ℕ) : ZMod L) by push_cast; ring,
            show 2 * m + 2 = L by omega, ZMod.natCast_self]
        rw [h0, hw0, hwN m (le_refl m)]; simp [halfMate, pairTriple]
      have hsvL : ∀ j : Fin m, cycleStepVote I w ((2 * j.val + 1 : ℕ) : ZMod L) =
          I.vote (P.u j.castSucc) (some (P.e j)) (some (P.f j.castSucc)) := fun j => by
        dsimp only [cycleStepVote]
        rw [show ((2 * j.val + 1 : ℕ) : ZMod L) + 1 = ((2 * j.val + 2 : ℕ) : ZMod L) by
          push_cast; ring, hwN j.val (by omega), hwM j.val j.isLt]; rfl
      have hsvR : ∀ j : Fin m, cycleStepVote I w ((2 * j.val + 2 : ℕ) : ZMod L) =
          I.vote (P.v j.succ) (some (P.e j)) (some (P.f j.succ)) := fun j => by
        dsimp only [cycleStepVote]
        have h := hw_adj ((2 * j.val + 2 : ℕ) : ZMod L)
        rw [show ((2 * j.val + 2 : ℕ) : ZMod L) + 1 = ((2 * (j.val + 1) + 1 : ℕ) : ZMod L) by
          push_cast; ring, hwM j.val j.isLt, hwN (j.val + 1) (by omega)] at h ⊢
        dsimp only [halfMate, pairTriple, P] at h ⊢; rw [h.1]
      rw [hsv0, hsvlast, Finset.sum_congr rfl fun j _ => hsvL j,
        Finset.sum_congr rfl fun j _ => hsvR j]
      change -2 + ∑ j : Fin m, (_ + _) = _
      rw [Finset.sum_add_distrib]; ring
    · rw [hcnt_eq]
      have hT : (Finset.univ.filter fun k : Fin L =>
          ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt = true) =
          Finset.univ.image (fun j : Fin (m + 1) => (⟨2 * j.val + 1, by omega⟩ : Fin L)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hk1, hst⟩
          rw [hside_parity k.val hk1 k.isLt, hs1] at hst
          have hev : Even (k.val - 1) := by by_contra hn; simp [hn] at hst
          obtain ⟨j, hj⟩ := hev
          exact ⟨⟨j, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, rfl⟩; exact ⟨by dsimp; omega, hodd_t j.val (by omega)⟩
      have hF : (Finset.univ.filter fun k : Fin L =>
          ∃ h : 1 ≤ k.val, sideAt k.val h k.isLt = false) =
          Finset.univ.image (fun j : Fin m => (⟨2 * j.val + 2, by omega⟩ : Fin L)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hk1, hsf⟩
          rw [hside_parity k.val hk1 k.isLt, hs1] at hsf
          have hnot : ¬ Even (k.val - 1) := fun hev => by simp [hev] at hsf
          obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hnot
          exact ⟨⟨j, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, rfl⟩; exact ⟨by dsimp; omega, heven_f j.val j.isLt⟩
      rw [hT, hF, card_image_fin_two_mul_add, card_image_fin_two_mul_add]
      change (1 : ℝ) = _; push_cast; ring

/-- Extracting a canonical `AltWalk` from any injective cyclic step-walk
`w : ZMod L → Option (HalfEdge G)` in `H^k`, preserving both the vote sum and net
`#N - #M` size difference. -/
theorem walk_of_step_cycle [Fintype E] {I : StrictRoommatesInstance V E}
    {M N : E → ℝ} {φ : V → Option E → Option E → ℝ}
    {Mk Nk : E → ℝ} {ψ : V → Option E → Option E → ℝ}
    (hS : BalancedState I.graph M N φ Mk Nk ψ)
    {L : ℕ} (hL : 0 < L) [NeZero L]
    {w : ZMod L → Option (HalfEdge I.graph)}
    (hw_inj : Function.Injective w)
    (hw_adj : ∀ t : ZMod L, pairAdj ψ (halfMate I.graph (w t)) (w (t + 1))) :
    ∃ P : AltWalk I.graph M N φ,
      P.voteSum (I := I) = ∑ t : ZMod L, cycleStepVote I w t ∧
      P.sizeDiff = cycleSizeDiff I.graph w := by
  classical
  have hshift_vote : ∀ (c : ZMod L),
      ∑ t : ZMod L, cycleStepVote I (fun s => w (s + c)) t = ∑ t : ZMod L, cycleStepVote I w t := by
    intro c
    have h1 : ∀ t, cycleStepVote I (fun s => w (s + c)) t = cycleStepVote I w (t + c) := fun t => by
      dsimp only [cycleStepVote]; rw [add_right_comm]
    simp_rw [h1]
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl
  have hshift_size : ∀ (c : ZMod L),
      cycleSizeDiff I.graph (fun s => w (s + c)) = cycleSizeDiff I.graph w := by
    intro c
    unfold cycleSizeDiff
    have hbij : ∀ (b : Bool),
        (Finset.univ.filter fun t : ZMod L => isSide b (w (t + c))).card =
        (Finset.univ.filter fun t : ZMod L => isSide b (w t)).card := fun b =>
      Finset.card_bij (fun t _ => t + c) (fun t ht => by simpa using ht)
        (fun a _ d _ h => add_right_cancel h)
        (fun t ht => ⟨t - c, by simpa using ht, sub_add_cancel t c⟩)
    rw [hbij true, hbij false]
  by_cases hnone : ∃ t₀ : ZMod L, w t₀ = none
  · obtain ⟨t₀, ht₀⟩ := hnone
    let w' : ZMod L → Option (HalfEdge I.graph) := fun t => w (t + t₀)
    have hw'_inj : Function.Injective w' := fun s t h => add_right_cancel (hw_inj h)
    have hw'_0 : w' 0 = none := by simp [w', ht₀]
    have hw'_ne : ∀ t : ZMod L, t ≠ 0 → w' t ≠ none := fun t ht h =>
      ht (hw'_inj (h.trans hw'_0.symm))
    have hw'_adj : ∀ t : ZMod L, pairAdj ψ (halfMate I.graph (w' t)) (w' (t + 1)) := fun t => by
      have := hw_adj (t + t₀); simpa [w', add_assoc, add_comm, add_left_comm] using this
    have hL2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by omega
      have h01 : (0 : ZMod L) + 1 = 0 := by
        have : Subsingleton (ZMod L) := hL1 ▸ inferInstance
        exact Subsingleton.elim _ _
      have hadj0 := hw'_adj 0; rw [h01, hw'_0] at hadj0; exact hadj0
    by_cases hok : ∀ h, w' 1 = some h → h.1.1 = false ∨ Even L
    · obtain ⟨P, hv, hs⟩ := openWalk_of_rooted_cycle hS hL2 hw'_0 hw'_ne hw'_adj hok
      exact ⟨P, hv.trans (hshift_vote t₀), hs.trans (hshift_size t₀)⟩
    · -- Otherwise `w' 1` has `side = true` and `L` is odd: reverse `wr t := halfMate (w' (-t))`!
      push Not at hok
      obtain ⟨h1, hw1, h1t, hLodd⟩ := hok
      let wr : ZMod L → Option (HalfEdge I.graph) := fun t => halfMate I.graph (w' (-t))
      have hwr0 : wr 0 = none := by simp [wr, hw'_0, halfMate]
      have hwr_ne : ∀ t : ZMod L, t ≠ 0 → wr t ≠ none := fun t ht h => by
        have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
        cases hwn : w' (-t) with
        | none => exact hw'_ne (-t) hnt hwn
        | some hb =>
          rcases hb with ⟨⟨s, e', v'⟩, hv'⟩
          dsimp only [wr] at h; rw [hwn] at h; dsimp only [halfMate] at h; cases h
      have hwr_adj : ∀ t : ZMod L, pairAdj ψ (halfMate I.graph (wr t)) (wr (t + 1)) := fun t => by
        dsimp only [wr]; rw [halfMate_inv]
        have h := hw'_adj (-(t + 1))
        rw [show -(t + 1) + 1 = -t by ring] at h
        exact pairAdj_symm ψ h
      have hwr_vote : ∑ t : ZMod L, cycleStepVote I wr t = ∑ t : ZMod L, cycleStepVote I w' t := by
        let revEq : ZMod L ≃ ZMod L :=
          { toFun := fun t => -t - 1, invFun := fun t => -t - 1,
            left_inv := fun t => by ring, right_inv := fun t => by ring }
        refine Fintype.sum_equiv revEq _ _ fun t => ?_
        dsimp only [cycleStepVote, wr, revEq, Equiv.coe_fn_mk]
        rw [halfMate_inv, show -t - 1 + 1 = -t by ring, show -(t + 1) = -t - 1 by ring,
          pairTriple_symm_of_adj (pairAdj_symm ψ (by
            have := hw'_adj (-t - 1); rwa [sub_add_cancel] at this))]
      have hwr_size : cycleSizeDiff I.graph wr = cycleSizeDiff I.graph w' := by
        unfold cycleSizeDiff
        have hbij : ∀ (b : Bool),
            (Finset.univ.filter fun t : ZMod L => isSide b (wr t)).card =
            (Finset.univ.filter fun t : ZMod L => isSide b (w' t)).card := fun b =>
          Finset.card_bij (fun t _ => -t) (fun t ht => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, wr] at ht ⊢
            cases hwn : w' (-t) with
            | none => rw [hwn] at ht; exact ht
            | some h => rcases h with ⟨⟨s, _, _⟩, _⟩; rw [hwn] at ht; exact ht)
            (fun a _ c _ h => neg_inj.mp h)
            (fun t ht => ⟨-t, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, wr, neg_neg] at ht ⊢
              cases hwn : w' t with
              | none => rw [hwn] at ht; exact ht
              | some h => rcases h with ⟨⟨s, _, _⟩, _⟩; rw [hwn] at ht; exact ht, neg_neg t⟩)
        rw [hbij true, hbij false]
      have hwr1_ok : ∀ h, wr 1 = some h → h.1.1 = false ∨ Even L := by
        intro h hwr1
        left
        have hpar : ∀ k : ℕ, 1 ≤ k → k < L →
            ∀ hk, w' (k : ZMod L) = some hk → hk.1.1 = if Even (k - 1) then true else false := by
          intro k
          induction k with
          | zero => intro hk1; omega
          | succ k ih =>
            intro hk1 hkL hk hwk
            by_cases hk0 : k = 0
            · subst hk0
              have h1t' : h1.1.1 = true := by cases h1c : h1.1.1 <;> simp_all
              have hwk1 : w' 1 = some hk := by simpa using hwk
              have : hk = h1 := Option.some.inj (hwk1.symm.trans hw1)
              subst this; simpa using h1t'
            · have hne0 : (k : ZMod L) ≠ 0 := fun h0 => by
                have hv := congrArg ZMod.val h0
                rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv; omega
              cases hwk' : w' (k : ZMod L) with
              | none => exact absurd hwk' (hw'_ne _ hne0)
              | some hk' =>
                have hadj := hw'_adj (k : ZMod L)
                rw [hwk', show (k : ZMod L) + 1 = ((k + 1 : ℕ) : ZMod L) by
                  rw [Nat.cast_add, Nat.cast_one], hwk] at hadj
                have hfl := (side_flip_of_adj hadj).1
                rw [hfl, ih (by omega) (by omega) hk' hwk']
                have hev : Even k ↔ ¬ Even (k - 1) := by
                  have hk_eq : k = (k - 1) + 1 := by omega
                  calc
                    Even k ↔ Even ((k - 1) + 1) := by rw [← hk_eq]
                    _ ↔ ¬ Even (k - 1) := Nat.even_add_one
                by_cases h' : Even (k - 1)
                · have h'' : ¬ Even k := fun hk2 => (hev.mp hk2) h'
                  simp [h', h'']
                · have h'' : Even k := hev.mpr h'
                  simp [h', h'']
        have hneg1 : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
          have hadd : (1 : ZMod L) + ((L - 1 : ℕ) : ZMod L) = 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add, show 1 + (L - 1) = L by omega, ZMod.natCast_self]
          exact (eq_neg_of_add_eq_zero_right hadd).symm
        dsimp only [wr] at hwr1
        rw [hneg1] at hwr1
        cases hlast : w' ((L - 1 : ℕ) : ZMod L) with
        | none => rw [hlast] at hwr1; dsimp only [halfMate] at hwr1; cases hwr1
        | some hL' =>
          rw [hlast] at hwr1
          have hside := hpar (L - 1) (by omega) (by omega) hL' hlast
          have hnotEv : ¬ Even (L - 1 - 1) := by
            obtain ⟨m, hm⟩ := hLodd
            rw [show L - 1 - 1 = 2 * (m - 1) + 1 by omega]
            exact Nat.not_even_iff_odd.mpr ⟨m - 1, rfl⟩
          simp only [hnotEv, ↓reduceIte] at hside
          rcases hL' with ⟨⟨s, e', v'⟩, hv'⟩
          dsimp only [halfMate] at hwr1
          have heq := Option.some.inj hwr1
          subst heq; exact hside
      obtain ⟨P, hv, hs⟩ := openWalk_of_rooted_cycle hS hL2 hwr0 hwr_ne hwr_adj hwr1_ok
      exact ⟨P, hv.trans (hwr_vote.trans (hshift_vote t₀)),
        hs.trans (hwr_size.trans (hshift_size t₀))⟩
  · -- Case Closed: `none ∉ range w`.
    push Not at hnone
    have hne_of_pos : ∀ {v e f}, 0 < ψ v (some e) (some f) → e ≠ f := by
      intro v e f h heq; subst heq; linarith [hS.diag_zero v (some e)]
    have hex_he : ∀ t : ZMod L, ∃ h : HalfEdge I.graph, w t = some h := fun t => by
      cases hwt : w t with
      | none => exact absurd hwt (hnone t)
      | some h => exact ⟨h, rfl⟩
    let heAt (t : ZMod L) : HalfEdge I.graph := (hex_he t).choose
    have hheAt : ∀ t, w t = some (heAt t) := fun t => (hex_he t).choose_spec
    have hflip_all : ∀ t : ZMod L, (heAt (t + 1)).1.1 = !(heAt t).1.1 ∧
        otherEnd I.graph (heAt t).1.2.1 (heAt t).1.2.2 = (heAt (t + 1)).1.2.2 := fun t => by
      have h := hw_adj t; rw [hheAt t, hheAt (t + 1)] at h; exact side_flip_of_adj h
    have hpar_nat : ∀ k : ℕ, (heAt (k : ZMod L)).1.1 =
        if Even k then (heAt 0).1.1 else !(heAt 0).1.1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, (hflip_all _).1, ih]
        by_cases h : Even k
        · have h' : ¬ Even (k + 1) := fun h1 => Nat.even_add_one.mp h1 h
          simp [h, h']
        · have h' : Even (k + 1) := Nat.even_add_one.mpr h
          simp [h, h']
    have hLeven : Even L := by
      have hL0 := hpar_nat L; rw [ZMod.natCast_self] at hL0
      by_contra hodd; simp only [hodd, ↓reduceIte] at hL0
      cases hb : (heAt 0).1.1 <;> simp [hb] at hL0
    obtain ⟨m, hmL⟩ := hLeven
    have hm_pos : 0 < m := by omega
    have hL2m : L = 2 * m := by omega
    have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
    let shift : ZMod L := if (heAt 0).1.1 = false then 0 else 1
    let w' : ZMod L → Option (HalfEdge I.graph) := fun t => w (t + shift)
    let he' (t : ZMod L) : HalfEdge I.graph := heAt (t + shift)
    have hhe' : ∀ t, w' t = some (he' t) := fun t => hheAt (t + shift)
    have hhe'_0_false : (he' 0).1.1 = false := by
      dsimp only [he', shift]
      split_ifs with h
      · simpa using h
      · have ht : (heAt 0).1.1 = true := by cases h0 : (heAt 0).1.1 <;> simp_all
        rw [zero_add, show (1 : ZMod L) = 0 + 1 by ring, (hflip_all 0).1, ht]; rfl
    have hhe'_par : ∀ k : ℕ, (he' (k : ZMod L)).1.1 = if Even k then false else true := by
      intro k
      induction k with
      | zero => simp [hhe'_0_false]
      | succ k ih =>
        have hfl := (hflip_all ((k : ZMod L) + shift)).1
        have h1 : ((k + 1 : ℕ) : ZMod L) + shift = (k : ZMod L) + shift + 1 := by
          rw [Nat.cast_add, Nat.cast_one]; ring
        have hstep : (he' ((k + 1 : ℕ) : ZMod L)).1.1 = !(he' (k : ZMod L)).1.1 := by
          dsimp only [he']; rw [h1, hfl]
        rw [hstep, ih]
        by_cases h : Even k
        · have h' : ¬ Even (k + 1) := fun h1 => Nat.even_add_one.mp h1 h
          simp [h, h']
        · have h' : Even (k + 1) := Nat.even_add_one.mpr h
          simp [h, h']
    have hw'_adj : ∀ t : ZMod L, pairAdj ψ (halfMate I.graph (w' t)) (w' (t + 1)) := fun t => by
      have := hw_adj (t + shift); simpa [w', add_assoc, add_comm, add_left_comm] using this
    let doubleZ : ZMod m → ZMod L := fun j => ((2 * j.val : ℕ) : ZMod L)
    have hdouble_add : ∀ j : ZMod m, doubleZ (j + 1) = doubleZ j + 2 := by
      intro j; dsimp only [doubleZ]
      have hlt : j.val < m := ZMod.val_lt j
      by_cases hlast : j.val + 1 = m
      · have hj1 : j + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val j, ← Nat.cast_one, ← Nat.cast_add, hlast, ZMod.natCast_self]
        rw [hj1, ZMod.val_zero, mul_zero, Nat.cast_zero]
        have h2 : ((2 * j.val : ℕ) : ZMod L) + 2 = ((2 * j.val + 2 : ℕ) : ZMod L) := by
          rw [Nat.cast_add]; rfl
        rw [h2, show 2 * j.val + 2 = L by omega, ZMod.natCast_self]
      · have hval : (j + 1).val = j.val + 1 := by
          have hm2 : 1 < m := by omega
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm2,
            Nat.mod_eq_of_lt (by omega)]
        rw [hval, mul_add, mul_one, Nat.cast_add]; rfl
    let eF : ZMod m → E := fun j => (he' (doubleZ j)).1.2.1
    let fF : ZMod m → E := fun j => (he' (doubleZ j + 1)).1.2.1
    let uF : ZMod m → V := fun j => (he' (doubleZ j)).1.2.2
    let vF : ZMod m → V := fun j => otherEnd I.graph (eF j) (uF j)
    have hhe'_M : ∀ j : ZMod m,
        w' (doubleZ j) = some ⟨(false, eF j, uF j), (he' (doubleZ j)).2⟩ := fun j => by
      rw [hhe' (doubleZ j)]; congr 1; apply Subtype.ext
      exact Prod.ext ((hhe'_par (2 * j.val)).trans (by simp)) rfl
    have hhe'_N : ∀ j : ZMod m,
        w' (doubleZ j + 1) =
          some ⟨(true, fF j, vF j),
            by have hfl := (hflip_all (doubleZ j + shift)).2
               have h1 : doubleZ j + 1 + shift = doubleZ j + shift + 1 := by ring
               dsimp only [fF, vF, eF, uF, he'] at hfl ⊢
               rw [h1, hfl]; exact (heAt (doubleZ j + shift + 1)).2⟩ := fun j => by
      rw [hhe' (doubleZ j + 1)]; congr 1; apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · change (he' (doubleZ j + 1)).1.1 = true
        have h1 : doubleZ j + 1 = ((2 * j.val + 1 : ℕ) : ZMod L) := by
          dsimp only [doubleZ]; rw [Nat.cast_add, Nat.cast_one]
        rw [h1, hhe'_par (2 * j.val + 1)]
        have hodd : ¬ Even (2 * j.val + 1) := Nat.not_even_iff_odd.mpr ⟨j.val, rfl⟩
        simp [hodd]
      · have hfl := (hflip_all (doubleZ j + shift)).2
        have h1 : doubleZ j + 1 + shift = doubleZ j + shift + 1 := by ring
        dsimp only [vF, eF, uF, he'] at hfl ⊢; rw [h1]; exact hfl.symm
    have hphi_L : ∀ j : ZMod m, 0 < ψ (vF j) (some (eF j)) (some (fF j)) := fun j => by
      have hadj := hw'_adj (doubleZ j); rw [hhe'_M j, hhe'_N j] at hadj; exact hadj.2
    have hphi_R : ∀ j : ZMod m, 0 < ψ (uF (j + 1)) (some (eF (j + 1))) (some (fF j)) := fun j => by
      have hadj := hw'_adj (doubleZ j + 1)
      rw [show doubleZ j + 1 + 1 = doubleZ (j + 1) by rw [hdouble_add]; ring,
        hhe'_N j, hhe'_M (j + 1)] at hadj
      exact hadj.2
    let P : ClosedAltWalk I.graph M N φ := {
      m := m, hm := hm_pos, e := eF, f := fF, u := uF, v := vF
      e_link := fun j => isLink_otherEnd (he' (doubleZ j)).2
      f_link := fun j => by
        have hfl1 := (hflip_all (doubleZ j + shift)).2
        have hfl2 := (hflip_all (doubleZ j + 1 + shift)).2
        have h1 : doubleZ j + 1 + shift = doubleZ j + shift + 1 := by ring
        have h2 : doubleZ (j + 1) + shift = doubleZ j + 1 + shift + 1 := by
          rw [hdouble_add]; ring
        have hl := isLink_otherEnd (he' (doubleZ j + 1)).2
        dsimp only [fF, vF, uF, eF, he'] at hfl1 hfl2 hl ⊢
        rw [← h1] at hfl1; rw [← h2] at hfl2; rw [hfl1]; rwa [hfl2] at hl
      e_pos := fun j => hM_pos_of_adj hS (by
        have hadj := hw'_adj (doubleZ j); rw [hhe'_M j] at hadj; exact hadj)
      f_pos := fun j => hN_pos_of_adj hS (by
        have hadj := hw'_adj (doubleZ j + 1); rw [hhe'_N j] at hadj; exact hadj)
      e_ne_f_left := fun j => hne_of_pos (hphi_L j)
      e_ne_f_right := fun j => hne_of_pos (hphi_R j)
      phi_left := fun j => hS.le_orig_phi _ _ _ (hphi_L j)
      phi_right := fun j => hS.le_orig_phi _ _ _ (hphi_R j)
    }
    refine ⟨AltWalk.closed P, ?_, ?_⟩
    · rw [← hshift_vote shift]
      have hpair_zmod : ∑ t : ZMod L, cycleStepVote I w' t =
          ∑ j : ZMod m, (cycleStepVote I w' (doubleZ j) + cycleStepVote I w' (doubleZ j + 1)) := by
        rw [← Fintype.sum_equiv (zmodEquivFin L).symm
            (fun k : Fin L => cycleStepVote I w' (k.val : ZMod L)) _ (fun _ => rfl),
          ← Fintype.sum_equiv (zmodEquivFin m).symm
            (fun j : Fin m => cycleStepVote I w' (doubleZ (j.val : ZMod m)) +
              cycleStepVote I w' (doubleZ (j.val : ZMod m) + 1)) _ (fun _ => rfl)]
        have hr : Finset.range L = Finset.range (2 * m) := by rw [hL2m]
        rw [Fin.sum_univ_eq_sum_range (fun k => cycleStepVote I w' (k : ZMod L)), hr,
          sum_range_two_mul (fun k => cycleStepVote I w' (k : ZMod L)) m]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hval : ((j.val : ZMod m).val) = j.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
        simp only [doubleZ, hval, Nat.cast_add, Nat.cast_one]
      rw [hpair_zmod]
      change P.voteSum = _
      unfold ClosedAltWalk.voteSum
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : cycleStepVote I w' (doubleZ j) =
          I.vote (P.v j) (some (P.e j)) (some (P.f j)) := by
        dsimp only [cycleStepVote]; rw [hhe'_M j, hhe'_N j]; rfl
      have h2 : cycleStepVote I w' (doubleZ j + 1) =
          I.vote (P.u (j + 1)) (some (P.e (j + 1))) (some (P.f j)) := by
        dsimp only [cycleStepVote]
        have h12 : doubleZ j + 1 + 1 = doubleZ (j + 1) := by rw [hdouble_add]; ring
        have hadj := hw'_adj (doubleZ j + 1)
        rw [h12, hhe'_N j, hhe'_M (j + 1)] at hadj ⊢
        dsimp only [halfMate, pairTriple, P] at hadj ⊢; rw [← hadj.1]
      rw [h1, h2]
    · rw [← hshift_size shift]
      unfold cycleSizeDiff
      have hbij : (Finset.univ.filter fun t : ZMod L => isSide true (w' t)).card =
          (Finset.univ.filter fun t : ZMod L => isSide false (w' t)).card := by
        refine Finset.card_bij (fun t _ => t + 1) (fun t ht => ?_)
          (fun a _ b _ h => add_right_cancel h) (fun t ht => ⟨t - 1, ?_, sub_add_cancel t 1⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rw [hhe' t] at ht; rw [hhe' (t + 1)]
          have hfl := (hflip_all (t + shift)).1
          dsimp only [isSide, he'] at ht ⊢
          rw [show t + 1 + shift = t + shift + 1 by ring, hfl, ht]; rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rw [hhe' t] at ht; rw [hhe' (t - 1)]
          have hfl := (hflip_all (t - 1 + shift)).1
          rw [show t - 1 + shift + 1 = t + shift by ring] at hfl
          dsimp only [isSide, he'] at ht ⊢
          cases h : (heAt (t - 1 + shift)).1.1
          · rw [h] at hfl; simp [hfl] at ht
          · rfl
      change (0 : ℝ) = ((Finset.univ.filter fun t : ZMod L => isSide true (w' t)).card : ℝ) -
        ((Finset.univ.filter fun t : ZMod L => isSide false (w' t)).card : ℝ)
      rw [hbij]; ring

end WalkTypes

end Papers.arxiv_2409_16173
