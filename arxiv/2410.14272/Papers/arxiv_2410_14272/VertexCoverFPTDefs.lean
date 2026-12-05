module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.Defs
public import Papers.arxiv_2410_14272.LenstraFPT
public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-Cover Parameterized EF Algorithm: Definitions and FPT Machinery

This module defines the executable components and FPT combinators for **Theorem 8 (`thm:ILP_VC`,
`main.tex:291-356`)** of Neeldhara Misra and Aditi Sethia, *"Envy-Free and Efficient Allocations
for Graphical Valuations"* (`arXiv:2410.14272`):

* Generic `ComputableInFPTTime` combinators (`computableInFPTTime_prod`,
  `computableInFPTTime_iterateWhile`) and polynomial-time list deduplication (`dedupList`).
* `findMinVertexCover`: bounded-search-tree minimum vertex cover finder reusing
  `Cslib.Complexity.VertexCover.foldBranch`.
* Two-sided utility signatures `agentType`, observed types `observedTypes`, good orientation
  enumeration `computeGoodPairs`, the single vertex-cover ILP `buildVCILPFrom`, and allocation
  reconstruction `reconstructVCOwners`.
* `findEFByVertexCover`: end-to-end constructive EF solver combining `findMinVertexCover`,
  `computeGoodPairs`, `buildVCILPFrom`, `lenstraSolve`, and `reconstructVCOwners`.

Polynomial-time certificates for the Step 2–3 primitives live in
`Papers.arxiv_2410_14272.VertexCoverFPTPoly`, and the full correctness and FPT theorems live in
`Papers.arxiv_2410_14272.VertexCoverFPT`.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Generic FPT combinators -/

section FPTCombinators

private theorem computableInO_of_fpt {α β : Type} {f : α → β}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {κ : α → ℕ}
    (hf : ComputableInFPTTime f encA encB κ) :
    ∃ (F : ℕ → ℕ) (c : ℕ), ComputableInO f encA encB
      (fun a => F (κ a) * ((encA a).length + 1) ^ c)
      (fun a => F (κ a) * ((encA a).length + 1) ^ c) := by
  obtain ⟨F, c, hc⟩ := hf
  exact ⟨F, c, ComputableInO.of_bounds hc 1 (fun _ => by omega) (fun _ => by omega)
    fun a => (hc.length_le a).trans (by omega)⟩

/-- Pairing two FPT-time functions with respect to the same parameter. -/
theorem computableInFPTTime_prod {α β₁ β₂ : Type} {f : α → β₁} {g : α → β₂}
    {encA : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {κ : α → ℕ}
    (hf : ComputableInFPTTime f encA enc₁ κ) (hg : ComputableInFPTTime g encA enc₂ κ) :
    ComputableInFPTTime (fun a => (f a, g a)) encA (encPair enc₁ enc₂) κ := by
  obtain ⟨F₁, c₁, hfO⟩ := computableInO_of_fpt hf
  obtain ⟨F₂, c₂, hgO⟩ := computableInO_of_fpt hg
  have hle : ∀ a : α,
      F₁ (κ a) * ((encA a).length + 1) ^ c₁ + F₂ (κ a) * ((encA a).length + 1) ^ c₂ ≤
        (F₁ (κ a) + F₂ (κ a)) * ((encA a).length + 1) ^ (c₁ + c₂) := fun a => by
    have hpos : 0 < (encA a).length + 1 := Nat.succ_pos _
    have h1 : F₁ (κ a) * ((encA a).length + 1) ^ c₁ ≤
        F₁ (κ a) * ((encA a).length + 1) ^ (c₁ + c₂) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (Nat.le_add_right c₁ c₂))
    have h2 : F₂ (κ a) * ((encA a).length + 1) ^ c₂ ≤
        F₂ (κ a) * ((encA a).length + 1) ^ (c₁ + c₂) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (Nat.le_add_left c₂ c₁))
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  exact ComputableInO.computableInFPTTime
    (F := fun k => F₁ k + F₂ k) (c := c₁ + c₂) ((hfO.prod hgO).mono_le hle hle)

/-- General FPT-time `iterateWhile` loop over an optional state with polynomial-time initialization,
step, and extraction. -/
theorem computableInFPTTime_iterateWhile {α σ β : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {κ : α → ℕ} {init : α → σ} {step : σ → Option σ} {extract : σ → β} (fallback : β)
    {r : Option σ → ℕ} {R_fn L_fn : ℕ → ℕ} {cL : ℕ}
    (hinit : ComputableInPolyTime init encA encS)
    (hstep : ComputableInPolyTime step encS (encOption encS))
    (hextract : ComputableInPolyTime extract encS encB)
    (hr : ∀ o : Option σ, IsLeast {n | ((fun x : Option σ => x.bind step)^[n + 1] o) = none} (r o))
    (hR : ∀ a : α, r (some (init a)) ≤ R_fn (κ a))
    (hL : ∀ a : α, ∀ n ≤ r (some (init a)), ∀ s : σ,
      ((fun x : Option σ => x.bind step)^[n] (some (init a))) = some s →
        (encS s).length ≤ L_fn (κ a) * ((encA a).length + 1) ^ cL) :
    ComputableInFPTTime
      (fun a => (((fun x : Option σ => x.bind step)^[r (some (init a))]
        (some (init a))).elim fallback extract))
      encA encB κ := by
  let f : Option σ → Option σ := fun o => o.bind step
  have hf_eq : f = fun o => o.elim none step := by
    funext o; cases o <;> rfl
  have hf_poly : ComputableInPolyTime f (encOption encS) (encOption encS) := by
    rw [hf_eq]
    exact optionElimWithInput id' (const none) (hstep.comp (snd _ _))
  obtain ⟨c₁, d₁, k₁, Q₁, hfin₁, tm₁, htm₁⟩ := Internal.NormalForm.polyTime hf_poly
  have hnil_iff : ∀ o : Option σ, encOption encS o = [] ↔ o = none := fun o => by
    cases o <;> simp [encOption_none, encOption_some]
  have hr_enc : ∀ o : Option σ, IsLeast {n | encOption encS (f^[n + 1] o) = []} (r o) := fun o => by
    simpa only [hnil_iff] using hr o
  obtain ⟨c₂, hloop_tidy⟩ :=
    ComputableTidilyInTimeAndSpace.iterateWhile ⟨k₁, Q₁, hfin₁, tm₁, htm₁⟩ hr_enc
  let T_loop : Option σ → ℕ := fun o =>
    (r o + 1) *
      ((Finset.Iic (r o)).sup (fun n => c₁ * ((encOption encS (f^[n] o)).length + 1) ^ d₁) +
        c₂ * ((Finset.Iic (r o)).sup (fun n => (encOption encS (f^[n] o)).length) + 1))
  let S_loop : Option σ → ℕ := fun o =>
    c₂ * ((Finset.Iic (r o)).sup (fun n => c₁ * ((encOption encS (f^[n] o)).length + 1) ^ d₁) +
      (Finset.Iic (r o)).sup (fun n => (encOption encS (f^[n] o)).length) + 1)
  have hloop_ts : ComputableInTimeAndSpace (fun o => f^[r o] o) (encOption encS) (encOption encS)
      T_loop S_loop := by
    obtain ⟨k₂, Q₂, hfin₂, tm₂, htm₂⟩ := hloop_tidy
    exact ⟨k₂, Q₂, hfin₂, tm₂, fun o => (htm₂ o).computesInTimeAndSpace⟩
  let M_loop : Option σ → ℕ := fun o =>
    T_loop o + S_loop o + (encOption encS (f^[r o] o)).length
  have hloop_O : ComputableInO (fun o => f^[r o] o) (encOption encS) (encOption encS)
      M_loop M_loop :=
    ComputableInO.of_bounds hloop_ts 1
      (fun o => by dsimp only [M_loop]; omega)
      (fun o => by dsimp only [M_loop]; omega)
      (fun o => by dsimp only [M_loop]; omega)
  have hpre_poly : ComputableInPolyTime (fun a => some (init a)) encA (encOption encS) :=
    (optionSome encS).comp hinit
  have hpost_poly : ComputableInPolyTime (fun o : Option σ => o.elim fallback extract)
      (encOption encS) encB :=
    optionElimWithInput id' (const fallback) (hextract.comp (snd _ _))
  obtain ⟨cPre, dPre, hPreO⟩ := computableInO_of_fpt (hpre_poly.computableInFPTTime κ)
  obtain ⟨cPost, dPost, hPostO⟩ :=
    computableInO_of_fpt (hpost_poly.computableInFPTTime (fun _ => 0))
  have htotO := hPostO.comp (hloop_O.comp hPreO)
  have hM_bound : ∀ a : α,
      let B := (L_fn (κ a) + 2) * ((encA a).length + 1) ^ cL
      M_loop (some (init a)) ≤
        ((R_fn (κ a) + 1) + c₂ + 1) * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) := by
    intro a B
    set o := some (init a)
    have h1pow : 1 ≤ ((encA a).length + 1) ^ cL := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hlen_n : ∀ n ∈ Finset.Iic (r o), (encOption encS (f^[n] o)).length ≤ B := by
      intro n hn
      have hn' : n ≤ r o := Finset.mem_Iic.1 hn
      cases hval : f^[n] o with
      | none => simp [encOption_none]
      | some s =>
        have hs := hL a n hn' s hval
        simp only [encOption_some, List.length_cons]
        have hBexp : B = L_fn (κ a) * ((encA a).length + 1) ^ cL +
            2 * ((encA a).length + 1) ^ cL := by dsimp only [B]; ring
        omega
    have hsup1 : (Finset.Iic (r o)).sup (fun n => (encOption encS (f^[n] o)).length) ≤ B :=
      Finset.sup_le hlen_n
    have hsup2 : (Finset.Iic (r o)).sup
        (fun n => c₁ * ((encOption encS (f^[n] o)).length + 1) ^ d₁) ≤ c₁ * (B + 1) ^ d₁ :=
      Finset.sup_le fun n hn =>
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen_n n hn) 1) d₁)
    have hlast : (encOption encS (f^[r o] o)).length ≤ B := hlen_n (r o) (Finset.mem_Iic.2 le_rfl)
    have hR' : r o + 1 ≤ R_fn (κ a) + 1 := Nat.add_le_add_right (hR a) 1
    have hT : T_loop o ≤ (R_fn (κ a) + 1) * (c₁ * (B + 1) ^ d₁ + c₂ * (B + 1)) :=
      Nat.mul_le_mul hR'
        (Nat.add_le_add hsup2 (Nat.mul_le_mul_left c₂ (Nat.add_le_add_right hsup1 1)))
    have hS : S_loop o ≤ c₂ * (c₁ * (B + 1) ^ d₁ + (B + 1)) := by
      dsimp only [S_loop]
      exact Nat.mul_le_mul_left c₂ (by omega)
    have h1 : T_loop o ≤ (R_fn (κ a) + 1) * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) := by
      refine hT.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
      exact Nat.mul_le_mul_right _ (Nat.le_succ c₂)
    have h2 : S_loop o ≤ c₂ * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) := by
      refine hS.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos c₂)
    have h3 : (encOption encS (f^[r o] o)).length ≤
        1 * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) := by
      have : B ≤ (c₂ + 1) * (B + 1) :=
        (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c₂))
      omega
    dsimp only [M_loop]
    have hdist : ((R_fn (κ a) + 1) + c₂ + 1) * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) =
        (R_fn (κ a) + 1) * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) +
        c₂ * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) +
        1 * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) := by ring
    omega
  let cMax := max dPre (cL * (d₁ + dPost + 1) + 1)
  let F_M : ℕ → ℕ := fun k =>
    ((R_fn k + 1) + c₂ + 1) * (c₁ * (L_fn k + 3) ^ d₁ + (c₂ + 1) * (L_fn k + 3))
  let F_tot : ℕ → ℕ := fun k =>
    cPre k + F_M k + cPost 0 * (L_fn k + 3) ^ dPost
  have htot_le : ∀ a : α,
      cPre (κ a) * ((encA a).length + 1) ^ dPre + M_loop (some (init a)) +
        cPost 0 * ((encOption encS (f^[r (some (init a))] (some (init a)))).length + 1) ^ dPost ≤
        F_tot (κ a) * ((encA a).length + 1) ^ cMax := by
    intro a
    set B := (L_fn (κ a) + 2) * ((encA a).length + 1) ^ cL
    have h1L : 1 ≤ (encA a).length + 1 := Nat.succ_pos _
    have h1pow : 1 ≤ ((encA a).length + 1) ^ cL := Nat.one_le_pow _ _ h1L
    have hB1 : B + 1 ≤ (L_fn (κ a) + 3) * ((encA a).length + 1) ^ cL := by
      have hring : (L_fn (κ a) + 3) * ((encA a).length + 1) ^ cL =
          B + ((encA a).length + 1) ^ cL := by dsimp only [B]; ring
      omega
    have hBd1 : (B + 1) ^ d₁ ≤ (L_fn (κ a) + 3) ^ d₁ * ((encA a).length + 1) ^ (cL * d₁) := by
      calc (B + 1) ^ d₁
          ≤ ((L_fn (κ a) + 3) * ((encA a).length + 1) ^ cL) ^ d₁ := Nat.pow_le_pow_left hB1 d₁
        _ = (L_fn (κ a) + 3) ^ d₁ * (((encA a).length + 1) ^ cL) ^ d₁ := Nat.mul_pow _ _ _
        _ = (L_fn (κ a) + 3) ^ d₁ * ((encA a).length + 1) ^ (cL * d₁) := by rw [← Nat.pow_mul]
    have hpow_dPre : ((encA a).length + 1) ^ dPre ≤ ((encA a).length + 1) ^ cMax :=
      Nat.pow_le_pow_right h1L (le_max_left _ _)
    have hpow_d1 : ((encA a).length + 1) ^ (cL * d₁) ≤ ((encA a).length + 1) ^ cMax := by
      refine Nat.pow_le_pow_right h1L (le_trans ?_ (le_max_right _ _))
      have : cL * d₁ ≤ cL * (d₁ + dPost + 1) := Nat.mul_le_mul_left cL (by omega)
      omega
    have hpow_cL : ((encA a).length + 1) ^ cL ≤ ((encA a).length + 1) ^ cMax := by
      refine Nat.pow_le_pow_right h1L (le_trans ?_ (le_max_right _ _))
      have : cL * 1 ≤ cL * (d₁ + dPost + 1) := Nat.mul_le_mul_left cL (by omega)
      omega
    have hpow_dPost : ((encA a).length + 1) ^ (cL * dPost) ≤ ((encA a).length + 1) ^ cMax := by
      refine Nat.pow_le_pow_right h1L (le_trans ?_ (le_max_right _ _))
      have : cL * dPost ≤ cL * (d₁ + dPost + 1) := Nat.mul_le_mul_left cL (by omega)
      omega
    have hM_le : M_loop (some (init a)) ≤ F_M (κ a) * ((encA a).length + 1) ^ cMax := by
      have hM0 := hM_bound a
      have ha1 : c₁ * (B + 1) ^ d₁ ≤ c₁ * (L_fn (κ a) + 3) ^ d₁ * ((encA a).length + 1) ^ cMax := by
        calc c₁ * (B + 1) ^ d₁
            ≤ c₁ * ((L_fn (κ a) + 3) ^ d₁ * ((encA a).length + 1) ^ (cL * d₁)) :=
              Nat.mul_le_mul_left c₁ hBd1
          _ = c₁ * (L_fn (κ a) + 3) ^ d₁ * ((encA a).length + 1) ^ (cL * d₁) := by ring
          _ ≤ c₁ * (L_fn (κ a) + 3) ^ d₁ * ((encA a).length + 1) ^ cMax :=
              Nat.mul_le_mul_left _ hpow_d1
      have ha2 : (c₂ + 1) * (B + 1) ≤
          (c₂ + 1) * (L_fn (κ a) + 3) * ((encA a).length + 1) ^ cMax := by
        calc (c₂ + 1) * (B + 1)
            ≤ (c₂ + 1) * ((L_fn (κ a) + 3) * ((encA a).length + 1) ^ cL) :=
              Nat.mul_le_mul_left _ hB1
          _ = (c₂ + 1) * (L_fn (κ a) + 3) * ((encA a).length + 1) ^ cL := by ring
          _ ≤ (c₂ + 1) * (L_fn (κ a) + 3) * ((encA a).length + 1) ^ cMax :=
              Nat.mul_le_mul_left _ hpow_cL
      have hsum : c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1) ≤
          (c₁ * (L_fn (κ a) + 3) ^ d₁ + (c₂ + 1) * (L_fn (κ a) + 3)) *
            ((encA a).length + 1) ^ cMax :=
        (Nat.add_le_add ha1 ha2).trans_eq (Nat.add_mul _ _ _).symm
      calc M_loop (some (init a))
          ≤ ((R_fn (κ a) + 1) + c₂ + 1) * (c₁ * (B + 1) ^ d₁ + (c₂ + 1) * (B + 1)) := hM0
        _ ≤ ((R_fn (κ a) + 1) + c₂ + 1) *
              ((c₁ * (L_fn (κ a) + 3) ^ d₁ + (c₂ + 1) * (L_fn (κ a) + 3)) *
                ((encA a).length + 1) ^ cMax) :=
            Nat.mul_le_mul_left _ hsum
        _ = F_M (κ a) * ((encA a).length + 1) ^ cMax := by dsimp only [F_M]; ring
    have hlast_len :
        (encOption encS (f^[r (some (init a))] (some (init a)))).length ≤ B := by
      cases hval : f^[r (some (init a))] (some (init a)) with
      | none => simp [encOption_none]
      | some s =>
        have hs := hL a (r (some (init a))) le_rfl s hval
        simp only [encOption_some, List.length_cons]
        have hBexp : B = L_fn (κ a) * ((encA a).length + 1) ^ cL +
            2 * ((encA a).length + 1) ^ cL := by dsimp only [B]; ring
        omega
    have hpost_le :
        cPost 0 * ((encOption encS (f^[r (some (init a))] (some (init a)))).length + 1) ^ dPost ≤
          cPost 0 * (L_fn (κ a) + 3) ^ dPost * ((encA a).length + 1) ^ cMax := by
      have h1 : ((encOption encS (f^[r (some (init a))] (some (init a)))).length + 1) ^ dPost ≤
          (L_fn (κ a) + 3) ^ dPost * ((encA a).length + 1) ^ (cL * dPost) := by
        calc ((encOption encS (f^[r (some (init a))] (some (init a)))).length + 1) ^ dPost
            ≤ (B + 1) ^ dPost := Nat.pow_le_pow_left (Nat.add_le_add_right hlast_len 1) dPost
          _ ≤ ((L_fn (κ a) + 3) * ((encA a).length + 1) ^ cL) ^ dPost :=
              Nat.pow_le_pow_left hB1 dPost
          _ = (L_fn (κ a) + 3) ^ dPost * (((encA a).length + 1) ^ cL) ^ dPost := Nat.mul_pow _ _ _
          _ = (L_fn (κ a) + 3) ^ dPost * ((encA a).length + 1) ^ (cL * dPost) := by
              rw [← Nat.pow_mul]
      calc cPost 0 * ((encOption encS (f^[r (some (init a))] (some (init a)))).length + 1) ^ dPost
          ≤ cPost 0 * ((L_fn (κ a) + 3) ^ dPost * ((encA a).length + 1) ^ (cL * dPost)) :=
            Nat.mul_le_mul_left _ h1
        _ = cPost 0 * (L_fn (κ a) + 3) ^ dPost * ((encA a).length + 1) ^ (cL * dPost) := by ring
        _ ≤ cPost 0 * (L_fn (κ a) + 3) ^ dPost * ((encA a).length + 1) ^ cMax :=
            Nat.mul_le_mul_left _ hpow_dPost
    have hpre_le : cPre (κ a) * ((encA a).length + 1) ^ dPre ≤
        cPre (κ a) * ((encA a).length + 1) ^ cMax :=
      Nat.mul_le_mul_left _ hpow_dPre
    have hdist : F_tot (κ a) * ((encA a).length + 1) ^ cMax =
        cPre (κ a) * ((encA a).length + 1) ^ cMax + F_M (κ a) * ((encA a).length + 1) ^ cMax +
          cPost 0 * (L_fn (κ a) + 3) ^ dPost * ((encA a).length + 1) ^ cMax := by
      dsimp only [F_tot]; ring
    omega
  exact ComputableInO.computableInFPTTime (F := F_tot) (c := cMax)
    (htotO.mono_le htot_le htot_le)

end FPTCombinators

/-! ### Polynomial-time list deduplication -/

section DedupList

/-- Deduplicate a list by keeping only the first occurrence of each element. -/
@[expose] def dedupList {α : Type*} [DecidableEq α] (l : List α) : List α :=
  (l.zipIdx.filter fun p => decide (l.idxOf p.1 = p.2)).map Prod.fst

@[simp]
theorem dedupList_nil {α : Type*} [DecidableEq α] : dedupList ([] : List α) = [] := rfl

theorem mem_dedupList {α : Type*} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupList l ↔ x ∈ l := by
  simp only [dedupList, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, i, ⟨hmem, _⟩, rfl⟩
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hmem)
  · intro hx
    have hlt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
    refine ⟨x, l.idxOf x, ⟨?_, rfl⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hlt, List.getElem_idxOf]

theorem nodup_dedupList {α : Type*} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  unfold dedupList
  have hzip_nd : l.zipIdx.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have h := congrArg Prod.snd hij
    simp only [List.getElem_zipIdx, zero_add] at h
    exact Fin.ext h
  have hfilt_nd : (l.zipIdx.filter fun p => decide (l.idxOf p.1 = p.2)).Nodup :=
    hzip_nd.filter _
  refine hfilt_nd.map_on fun p hp q hq heq => ?_
  have hp2 : l.idxOf p.1 = p.2 := of_decide_eq_true (List.mem_filter.1 hp).2
  have hq2 : l.idxOf q.1 = q.2 := of_decide_eq_true (List.mem_filter.1 hq).2
  exact Prod.ext heq (by rw [← hp2, ← hq2, heq])

theorem length_dedupList_le {α : Type*} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  unfold dedupList
  calc ((l.zipIdx.filter fun p => decide (l.idxOf p.1 = p.2)).map Prod.fst).length
      = (l.zipIdx.filter fun p => decide (l.idxOf p.1 = p.2)).length := List.length_map _
    _ ≤ l.zipIdx.length := List.length_filter_le _ _
    _ = l.length := List.length_zipIdx

/-- `dedupList` is polynomial-time for any framed list encoding. -/
theorem computableInPolyTime_dedupList {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (dedupList (α := α)) (encList enc) (encList enc) := by
  unfold dedupList
  have hzip : ComputableInPolyTime (fun l : List α => l.zipIdx) (encList enc)
      (encList (encPair enc encUnary)) := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun l : List α => l.zipIdx.filter fun p => decide (l.idxOf p.1 = p.2))
      (encList enc) (encList (encPair enc encUnary)) := by
    refine filterWithInput hzip ?_
    have hidx : ComputableInPolyTime
        (fun q : List α × (α × ℕ) => q.1.idxOf q.2.1)
        (encPair (encList enc) (encPair enc encUnary)) encUnary :=
      idxOfWithInput (fst _ _) ((fst _ _).comp (snd _ _))
    exact hidx.decide_eq' ((snd _ _).comp (snd _ _))
  exact (map (fst enc encUnary)).comp hfilt

end DedupList

/-! ### Step 1: Bounded-search-tree minimum vertex cover finder -/

section VertexCoverSearch

/-- Search state for iterative deepening over the bounded vertex-cover search tree. -/
@[ext]
structure VCState where
  /-- Graph in which a minimum vertex cover is sought. -/
  graph : Graph
  /-- Upper bound on the search depth (equals `I.numAgents`, encoded in unary). -/
  maxM : ℕ
  /-- Current target vertex-cover size (encoded in unary). -/
  m : ℕ
  /-- Current branching word index `< 2 ^ m` (encoded in binary). -/
  i : ℕ
  /-- Vertex cover found so far (empty until a cover is found). -/
  cover : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `VCState` with unary `maxM` and `m`, and binary `i`. -/
enc_structure encVCState : VCState where
  graph : encGraph,
  maxM : encUnary,
  m : encUnary,
  i : encNat,
  cover : (encList encNat)

attribute [local fun_prop] encVCState_graph_polyTime encVCState_maxM_polyTime encVCState_m_polyTime
  encVCState_i_polyTime encVCState_cover_polyTime encVCState_mk_polyTime
  encGraphicalInstance_numAgents_polyTime encGraphicalInstance_edges_polyTime

/-- Initial search state for `I`. -/
@[expose] def vcInit (I : EncodedGraphicalInstance) : VCState :=
  ⟨I.toCslibGraph, I.numAgents, 0, 0, []⟩

@[simp] theorem vcInit_graph (I : EncodedGraphicalInstance) :
    (vcInit I).graph = I.toCslibGraph := rfl
@[simp] theorem vcInit_maxM (I : EncodedGraphicalInstance) : (vcInit I).maxM = I.numAgents := rfl
@[simp] theorem vcInit_m (I : EncodedGraphicalInstance) : (vcInit I).m = 0 := rfl
@[simp] theorem vcInit_i (I : EncodedGraphicalInstance) : (vcInit I).i = 0 := rfl
@[simp] theorem vcInit_cover (I : EncodedGraphicalInstance) : (vcInit I).cover = [] := rfl

/-- One step of iterative deepening over `VertexCover.foldBranch`. -/
@[expose] def vcStep (s : VCState) : Option VCState :=
  if VertexCover.isCover s.graph s.cover || decide (s.maxM < s.m) then none
  else
    let cand := VertexCover.foldBranch s.graph ((List.range s.m).map s.i.testBit)
    if VertexCover.isCover s.graph cand then
      some ⟨s.graph, s.maxM, s.maxM + 1, s.i, cand⟩
    else if decide ((s.i + 1).size ≤ s.m) then
      some ⟨s.graph, s.maxM, s.m, s.i + 1, s.cover⟩
    else
      some ⟨s.graph, s.maxM, s.m + 1, 0, s.cover⟩

theorem vcStep_eq (s : VCState) :
    vcStep s =
      if VertexCover.isCover s.graph s.cover || decide (s.maxM < s.m) then none
      else
        let cand := VertexCover.foldBranch s.graph ((List.range s.m).map s.i.testBit)
        if VertexCover.isCover s.graph cand then
          some ⟨s.graph, s.maxM, s.maxM + 1, s.i, cand⟩
        else if decide ((s.i + 1).size ≤ s.m) then
          some ⟨s.graph, s.maxM, s.m, s.i + 1, s.cover⟩
        else
          some ⟨s.graph, s.maxM, s.m + 1, 0, s.cover⟩ := rfl

/-- Termination measure for `vcStep` that strictly decreases from every `VCState`. -/
@[expose] def vcMeasure (s : VCState) : ℕ :=
  if s.maxM < s.m then 0
  else (2 ^ (s.maxM + 2) - 2 ^ (s.m + 1)) + (s.maxM + 1 - s.m) +
    (2 ^ s.m - min s.i (2 ^ s.m)) + 1

theorem vcMeasure_lt_of_vcStep {s s' : VCState} (h : vcStep s = some s') :
    vcMeasure s' < vcMeasure s := by
  unfold vcStep at h
  by_cases hstop : (VertexCover.isCover s.graph s.cover || decide (s.maxM < s.m)) = true
  · simp [hstop] at h
  · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h
    have hm_le : s.m ≤ s.maxM := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hstop
      exact hstop.2
    have hnotgt : ¬s.maxM < s.m := not_lt.2 hm_le
    split_ifs at h with hcov hsz
    · injection h with hs'
      subst hs'
      simp only [vcMeasure, hnotgt, ↓reduceIte, Nat.lt_succ_self]
      omega
    · injection h with hs'
      subst hs'
      have hlt : s.i + 1 < 2 ^ s.m := Nat.size_le.1 (of_decide_eq_true hsz)
      simp only [vcMeasure, hnotgt, ↓reduceIte]
      have hmin1 : min (s.i + 1) (2 ^ s.m) = s.i + 1 := Nat.min_eq_left hlt.le
      have hmin0 : min s.i (2 ^ s.m) = s.i := Nat.min_eq_left (by omega)
      rw [hmin1, hmin0]
      omega
    · injection h with hs'
      subst hs'
      simp only [vcMeasure, hnotgt, ↓reduceIte]
      by_cases hlast : s.maxM < s.m + 1
      · simp only [hlast, ↓reduceIte]; omega
      · simp only [hlast, ↓reduceIte, Nat.zero_min, Nat.sub_zero]
        have hpow_le : 2 ^ (s.m + 2) ≤ 2 ^ (s.maxM + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpow_split : 2 ^ (s.m + 2) = 2 ^ (s.m + 1) + 2 ^ (s.m + 1) := by
          rw [Nat.pow_succ]; omega
        omega

/-- Number of steps until `vcStep` returns `none`. -/
@[expose] def vcSteps (s : VCState) : ℕ :=
  match h : vcStep s with
  | none => 0
  | some s' =>
    have := vcMeasure_lt_of_vcStep h
    1 + vcSteps s'
termination_by vcMeasure s

/-- Terminal state reached by iterating `vcStep` from `s`. -/
@[expose] def vcRun (s : VCState) : VCState :=
  match h : vcStep s with
  | none => s
  | some s' =>
    have := vcMeasure_lt_of_vcStep h
    vcRun s'
termination_by vcMeasure s

theorem vcSteps_of_none {s : VCState} (h : vcStep s = none) : vcSteps s = 0 := by
  conv_lhs => unfold vcSteps
  split <;> simp_all

theorem vcSteps_of_some {s s' : VCState} (h : vcStep s = some s') :
    vcSteps s = 1 + vcSteps s' := by
  conv_lhs => unfold vcSteps
  split <;> simp_all

theorem vcRun_of_none {s : VCState} (h : vcStep s = none) : vcRun s = s := by
  conv_lhs => unfold vcRun
  split <;> simp_all

theorem vcRun_of_some {s s' : VCState} (h : vcStep s = some s') :
    vcRun s = vcRun s' := by
  conv_lhs => unfold vcRun
  split <;> simp_all

theorem vcRun_eq_iterate (s : VCState) :
    ((fun o : Option VCState => o.bind vcStep)^[vcSteps s] (some s)) = some (vcRun s) ∧
    IsLeast {n | ((fun o : Option VCState => o.bind vcStep)^[n + 1] (some s)) = none}
      (vcSteps s) := by
  induction hmeas : vcMeasure s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    cases hst : vcStep s with
    | none =>
      rw [vcSteps_of_none hst, vcRun_of_none hst]
      refine ⟨rfl, ?_, fun n _ => Nat.zero_le n⟩
      simp [hst]
    | some s' =>
      have hlt : vcMeasure s' < m := hmeas ▸ vcMeasure_lt_of_vcStep hst
      obtain ⟨hiter', hleast'⟩ := ih (vcMeasure s') hlt s' rfl
      rw [vcSteps_of_some hst, vcRun_of_some hst]
      have hsc : 1 + vcSteps s' = vcSteps s' + 1 := by omega
      rw [hsc]
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        simpa [Option.bind, hst] using hiter'
      · change ((fun o : Option VCState => o.bind vcStep)^[vcSteps s' + 1 + 1] (some s)) = none
        rw [Function.iterate_succ_apply]
        simpa [Option.bind, hst] using hleast'.1
      · intro n hn
        cases n with
        | zero =>
          change ((fun o : Option VCState => o.bind vcStep)^[1] (some s)) = none at hn
          simp [hst] at hn
        | succ n =>
          have hn' : ((fun o : Option VCState => o.bind vcStep)^[n + 1] (some s')) = none := by
            change ((fun o : Option VCState => o.bind vcStep)^[n + 1 + 1] (some s)) = none at hn
            rw [Function.iterate_succ_apply] at hn
            simpa [Option.bind, hst] using hn
          exact Nat.succ_le_succ (hleast'.2 hn')

/-- Deduplicated minimum-size vertex cover of `I` found by iterative deepening. -/
@[expose] def findMinVertexCover (I : EncodedGraphicalInstance) : List ℕ :=
  dedupList (vcRun (vcInit I)).cover

/-- Polynomial-time certificate for `vcInit`. -/
@[fun_prop]
theorem computableInPolyTime_vcInit :
    ComputableInPolyTime vcInit encGraphicalInstance encVCState := by
  unfold vcInit
  exact encVCState_mk_polyTime (by fun_prop) (by fun_prop) (const 0) (const 0) (const [])

/-- Each `VertexCover.branchStep` increases the encoded cover by at most `2 * |encGraph G| + 2`. -/
theorem length_encList_branchStep_le_aux (G : Graph) (C : List ℕ) (b : Bool) :
    (encList encNat (VertexCover.branchStep G C b)).length ≤
      (encList encNat C).length + (2 * (encGraph G).length + 2) := by
  have hlen_mem : ∀ w ∈ G.vertices, (encNat w).length ≤ (encGraph G).length := fun w hw => by
    calc (encNat w).length ≤ (encList encNat G.vertices).length :=
          length_le_encList_of_mem encNat hw
      _ ≤ (encGraph G).length := by rw [encGraph_apply, length_encPair]; dsimp only; omega
  unfold VertexCover.branchStep
  cases hcov : VertexCover.isCover G C with
  | true => simp
  | false =>
    have hmem : (VertexCover.uncoveredEdges G C).headD (0, 0) ∈ VertexCover.uncoveredEdges G C := by
      rw [VertexCover.isCover] at hcov
      cases hl : VertexCover.uncoveredEdges G C with
      | nil => simp [hl] at hcov
      | cons e es => simp
    obtain ⟨_, he1, he2, _, _, _⟩ := VertexCover.mem_uncoveredEdges_iff.1 hmem
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases b with
    | true =>
      have hlen := hlen_mem _ he2
      simp only [↓reduceIte, encList_cons, List.length_append, length_frame]
      omega
    | false =>
      have hlen := hlen_mem _ he1
      simp only [Bool.false_eq_true, ↓reduceIte, encList_cons, List.length_append, length_frame]
      omega

/-- Polynomial-time certificate for `vcStep`. -/
@[fun_prop]
theorem computableInPolyTime_vcStep :
    ComputableInPolyTime vcStep encVCState (encOption encVCState) := by
  unfold vcStep
  have hbits : ComputableInPolyTime
      (fun s : VCState => (List.range s.m).map s.i.testBit) encVCState (encList encBool) := by
    have heq : (fun s : VCState => (List.range s.m).map s.i.testBit) =
        fun s => (List.range s.m).map fun j => (encNat s.i).getD j false := by
      funext s
      congr 1 with j : 1
      rw [Nat.testBit_eq_inth]
      rfl
    rw [heq]
    exact mapWithInput (range.comp (by fun_prop))
      (bitsGetDWithInput
        ((of_eq (f := encNat) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp
          ((encVCState_i_polyTime id').comp (fst _ _))) (snd _ _) false)
  have hG : ComputableInPolyTime (fun s : VCState => s.graph) encVCState encGraph := by fun_prop
  have hgrowth : PolyBounded (fun s : VCState => (encVCState s).length)
      (fun s : VCState => 2 * (encGraph s.graph).length + 2) :=
    ((PolyBounded.const 2).mul hG.polyBounded_length).add (.const 2)
  have hcand : ComputableInPolyTime
      (fun s : VCState => VertexCover.foldBranch s.graph ((List.range s.m).map s.i.testBit))
      encVCState (encList encNat) :=
    foldlWith_of_bounded_growth hG hbits (const []) VertexCover.computableInPolyTime_branchStep
      hgrowth fun s C b _ => length_encList_branchStep_le_aux s.graph C b
  have hstop : ComputableInPolyTime
      (fun s : VCState => VertexCover.isCover s.graph s.cover || decide (s.maxM < s.m))
      encVCState encBool := by fun_prop
  have hcov_cand : ComputableInPolyTime
      (fun s : VCState => VertexCover.isCover s.graph
        (VertexCover.foldBranch s.graph ((List.range s.m).map s.i.testBit)))
      encVCState encBool :=
    VertexCover.computableInPolyTime_isCover.comp (hG.prod hcand)
  have hsz : ComputableInPolyTime
      (fun s : VCState => decide ((s.i + 1).size ≤ s.m)) encVCState encBool := by
    have hi1 : ComputableInPolyTime (fun s : VCState => s.i + 1) encVCState encNat :=
      binary_add' (by fun_prop) (const 1)
    exact unary_le.comp ((binary_size.comp hi1).prod (by fun_prop))
  have hbranch1 : ComputableInPolyTime
      (fun s : VCState => some (VCState.mk s.graph s.maxM (s.maxM + 1) s.i
        (VertexCover.foldBranch s.graph ((List.range s.m).map s.i.testBit))))
      encVCState (encOption encVCState) :=
    (optionSome encVCState).comp
      (encVCState_mk_polyTime hG (by fun_prop)
        (unary_add.comp ((encVCState_maxM_polyTime id').prod (const 1)))
        (by fun_prop) hcand)
  have hbranch2 : ComputableInPolyTime
      (fun s : VCState => some (VCState.mk s.graph s.maxM s.m (s.i + 1) s.cover))
      encVCState (encOption encVCState) :=
    (optionSome encVCState).comp
      (encVCState_mk_polyTime hG (by fun_prop) (by fun_prop)
        (binary_add' (by fun_prop) (const 1)) (by fun_prop))
  have hbranch3 : ComputableInPolyTime
      (fun s : VCState => some (VCState.mk s.graph s.maxM (s.m + 1) 0 s.cover))
      encVCState (encOption encVCState) :=
    (optionSome encVCState).comp
      (encVCState_mk_polyTime hG (by fun_prop)
        (unary_add.comp ((encVCState_m_polyTime id').prod (const 1)))
        (const 0) (by fun_prop))
  exact hstop.ite' (const none) (hcov_cand.ite' hbranch1 (hsz.ite' hbranch2 hbranch3))

end VertexCoverSearch

/-! ### Step 2 & Step 3 definitions: two-sided types, VC-ILP, and reconstruction -/

section VCILPDefs

/-- Two-sided utility signature of an independent-set agent relative to a vertex cover `S`: entry
`j` records `some (val_v, val_s)` if `{v, S[j]}` is an edge, or `none` otherwise. -/
abbrev AgentType : Type := List (Option (ℕ × ℕ))

/-- Framed encoding of `AgentType`. -/
abbrev encAgentType : AgentType ↪ List Bool :=
  encList (encOption (encPair encNat encNat))

/-- Look up the ordered utility pair `(val_a, val_b)` on edge `{a, b}` in `I`, or `none` if no
edge connects `a` and `b`. -/
@[expose] def edgeValBetween (I : EncodedGraphicalInstance) (a b : ℕ) : Option (ℕ × ℕ) :=
  match I.edges.find? fun e =>
      (decide (e.u = a) && decide (e.v = b)) || (decide (e.u = b) && decide (e.v = a)) with
  | none => none
  | some e => if decide (e.u = a) then some (e.valU, e.valV) else some (e.valV, e.valU)

/-- Two-sided utility signature of agent `v` relative to vertex cover `S`. -/
@[expose] def agentType (I : EncodedGraphicalInstance) (S : List ℕ) (v : ℕ) : AgentType :=
  S.map (edgeValBetween I v)

/-- Agents outside the vertex cover `S` (`V \ S`). -/
@[expose] def indepAgents (I : EncodedGraphicalInstance) (S : List ℕ) : List ℕ :=
  (List.range I.numAgents).filter fun v => !decide (v ∈ S)

/-- Deduplicated list of all two-sided utility signatures occurring among agents in `V \ S`. -/
@[expose] def observedTypes (I : EncodedGraphicalInstance) (S : List ℕ) : List AgentType :=
  dedupList ((indepAgents I S).map (agentType I S))

/-- Maximum self-utility of an agent of type `τ` across its edges to `S`. -/
@[expose] def typeMaxSelf (τ : AgentType) : ℕ :=
  τ.foldl (fun acc o =>
    match o with
    | none => acc
    | some p => if decide (acc ≤ p.1) then p.1 else acc) 0

/-- Total self-utility of an agent of type `τ` when its incident edges to `S` are oriented
according to bitmask `mask` (`mask.testBit j = true` means edge `j` goes to the agent). -/
@[expose] def typeSelfUtil (τ : AgentType) (mask : ℕ) : ℕ :=
  (τ.zipIdx.map fun q =>
    if mask.testBit q.2 then
      match q.1 with
      | none => 0
      | some p => p.1
    else 0).sum

/-- Whether `mask` only sets bits at positions where `τ` actually has an edge to `S`. -/
@[expose] def maskOnlyPresent (τ : AgentType) (mask : ℕ) : Bool :=
  τ.zipIdx.all fun q => !mask.testBit q.2 || q.1.isSome

/-- Exact Lemma 2 additive EF condition for an independent-set agent of type `τ` under `mask`:
only present edges are oriented inward, and their total value is at least `typeMaxSelf τ`. -/
@[expose] def isGoodMask (τ : AgentType) (mask : ℕ) : Bool :=
  maskOnlyPresent τ mask && decide (typeMaxSelf τ ≤ typeSelfUtil τ mask)

/-- Utility derived by cover vertex `S[j]` from one independent-set agent of type `τ` oriented
according to `mask`. -/
@[expose] def crossUtil (j : ℕ) (τ : AgentType) (mask : ℕ) : ℕ :=
  if mask.testBit j then 0
  else
    match τ.getD j none with
    | none => 0
    | some p => p.2

/-- State for enumerating all good `(type, mask)` pairs with `mask < 2 ^ k`. -/
@[ext]
structure GoodPairState where
  /-- Size `k = S.length` of the vertex cover (encoded in unary). -/
  k : ℕ
  /-- Deduplicated observed types. -/
  types : List AgentType
  /-- Next bitmask to inspect (encoded in binary). -/
  mask : ℕ
  /-- Accumulated good `(type, mask)` pairs. -/
  acc : List (AgentType × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `GoodPairState`. -/
enc_structure encGoodPairState : GoodPairState where
  k : encUnary,
  types : (encList encAgentType),
  mask : encNat,
  acc : (encList (encPair encAgentType encNat))

attribute [local fun_prop] encGoodPairState_k_polyTime encGoodPairState_types_polyTime
  encGoodPairState_mask_polyTime encGoodPairState_acc_polyTime encGoodPairState_mk_polyTime

/-- Initial state for enumerating good `(type, mask)` pairs. -/
@[expose] def gpInit (p : EncodedGraphicalInstance × List ℕ) : GoodPairState :=
  ⟨p.2.length, observedTypes p.1 p.2, 0, []⟩

/-- One step of enumerating good `(type, mask)` pairs. -/
@[expose] def gpStep (s : GoodPairState) : Option GoodPairState :=
  if decide (s.mask.size ≤ s.k) then
    let added := (s.types.filter fun τ => isGoodMask τ s.mask).map fun τ => (τ, s.mask)
    some ⟨s.k, s.types, s.mask + 1, s.acc ++ added⟩
  else none

/-- Exact number of steps remaining in `gpStep` from state `s`. -/
@[expose] def gpSteps (s : GoodPairState) : ℕ :=
  2 ^ s.k - s.mask

theorem gpSteps_lt_of_gpStep {s s' : GoodPairState} (h : gpStep s = some s') :
    gpSteps s' < gpSteps s := by
  unfold gpStep at h
  split_ifs at h with hsz
  · injection h with hs'
    subst hs'
    have hlt : s.mask < 2 ^ s.k := Nat.size_le.1 (of_decide_eq_true hsz)
    dsimp only [gpSteps]
    omega

/-- Terminal state reached by iterating `gpStep`. -/
@[expose] def gpRun (s : GoodPairState) : GoodPairState :=
  match h : gpStep s with
  | none => s
  | some s' =>
    have := gpSteps_lt_of_gpStep h
    gpRun s'
termination_by gpSteps s

theorem gpRun_of_none {s : GoodPairState} (h : gpStep s = none) : gpRun s = s := by
  conv_lhs => unfold gpRun
  split <;> simp_all

theorem gpRun_of_some {s s' : GoodPairState} (h : gpStep s = some s') :
    gpRun s = gpRun s' := by
  conv_lhs => unfold gpRun
  split <;> simp_all

theorem gpRun_eq_iterate (s : GoodPairState) :
    ((fun o : Option GoodPairState => o.bind gpStep)^[gpSteps s] (some s)) = some (gpRun s) ∧
    IsLeast {n | ((fun o : Option GoodPairState => o.bind gpStep)^[n + 1] (some s)) = none}
      (gpSteps s) := by
  induction hn : gpSteps s generalizing s with
  | zero =>
    have hge : 2 ^ s.k ≤ s.mask := by dsimp only [gpSteps] at hn; omega
    have hnsz : ¬s.mask.size ≤ s.k := fun h => by
      have := Nat.size_le.1 h; omega
    have hst : gpStep s = none := by simp [gpStep, hnsz]
    rw [gpRun_of_none hst]
    refine ⟨rfl, ?_, fun _ _ => Nat.zero_le _⟩
    simp [hst]
  | succ m ih =>
    have hlt : s.mask < 2 ^ s.k := by dsimp only [gpSteps] at hn; omega
    have hsz : s.mask.size ≤ s.k := Nat.size_le.2 hlt
    set added := (s.types.filter fun τ => isGoodMask τ s.mask).map fun τ => (τ, s.mask)
    set s' : GoodPairState := ⟨s.k, s.types, s.mask + 1, s.acc ++ added⟩
    have hst : gpStep s = some s' := by simp [gpStep, hsz, s', added]
    have hm' : gpSteps s' = m := by dsimp only [gpSteps, s'] at hn ⊢; omega
    obtain ⟨hiter', hleast'⟩ := ih s' hm'
    rw [gpRun_of_some hst]
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      simpa [Option.bind, hst] using hiter'
    · change ((fun o : Option GoodPairState => o.bind gpStep)^[m + 1 + 1] (some s)) = none
      rw [Function.iterate_succ_apply]
      simpa [Option.bind, hst] using hleast'.1
    · intro n hn'
      cases n with
      | zero =>
        change ((fun o : Option GoodPairState => o.bind gpStep)^[1] (some s)) = none at hn'
        simp [hst] at hn'
      | succ n =>
        have hn'' : ((fun o : Option GoodPairState => o.bind gpStep)^[n + 1] (some s')) = none := by
          change ((fun o : Option GoodPairState => o.bind gpStep)^[n + 1 + 1] (some s)) = none
            at hn'
          rw [Function.iterate_succ_apply] at hn'
          simpa [Option.bind, hst] using hn'
        exact Nat.succ_le_succ (hleast'.2 hn'')

/-- All good `(type, mask)` pairs for `(I, S)` with `mask < 2 ^ S.length`. -/
@[expose] def computeGoodPairs (I : EncodedGraphicalInstance) (S : List ℕ) :
    List (AgentType × ℕ) :=
  (gpRun (gpInit (I, S))).acc

/-- Edges of `I` with both endpoints inside the vertex cover `S`. -/
@[expose] def edgesInS (I : EncodedGraphicalInstance) (S : List ℕ) : List WeightedEdge :=
  I.edges.filter fun e => decide (e.u ∈ S) && decide (e.v ∈ S)

/-- Maximum edge utility of agent `a` in `I` (`0` if `a` has no incident edges). -/
@[expose] def agentMaxVal (I : EncodedGraphicalInstance) (a : ℕ) : ℕ :=
  I.edges.foldl (fun acc e =>
    if decide (e.u = a) then (if decide (acc ≤ e.valU) then e.valU else acc)
    else if decide (e.v = a) then (if decide (acc ≤ e.valV) then e.valV else acc)
    else acc) 0

/-- Nonnegativity constraints `-x_idx ≤ 0` for variables `0 ≤ idx < n1`. -/
@[expose] def vcNonnegX (n1 n2 : ℕ) : List IntegerProgram.Inequality :=
  (List.range n1).map fun idx =>
    ⟨(List.range (n1 + n2)).map fun r => if decide (r = idx) then (-1 : ℤ) else 0, 0⟩

/-- Binary lower-bound constraints `-y_q ≤ 0` for variables `n1 + q` (`0 ≤ q < n2`). -/
@[expose] def vcNonnegY (n1 n2 : ℕ) : List IntegerProgram.Inequality :=
  (List.range n2).map fun q =>
    ⟨(List.range (n1 + n2)).map fun r => if decide (r = n1 + q) then (-1 : ℤ) else 0, 0⟩

/-- Binary upper-bound constraints `y_q ≤ 1` for variables `n1 + q` (`0 ≤ q < n2`). -/
@[expose] def vcUpperY (n1 n2 : ℕ) : List IntegerProgram.Inequality :=
  (List.range n2).map fun q =>
    ⟨(List.range (n1 + n2)).map fun r => if decide (r = n1 + q) then (1 : ℤ) else 0, 1⟩

/-- Upper-bound half of type-count equalities `∑_{p.1 = τ} x_p ≤ count(ind, τ)`. -/
@[expose] def vcTypeUpper (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) : List IntegerProgram.Inequality :=
  let n2 := (edgesInS I S).length
  let ind := indepAgents I S
  (observedTypes I S).map fun τ =>
    let cnt : ℕ := ind.countP fun v => decide (agentType I S v = τ)
    ⟨(gps.map fun p => if decide (p.1 = τ) then (1 : ℤ) else 0) ++ List.replicate n2 0, (cnt : ℤ)⟩

/-- Lower-bound half of type-count equalities `-∑_{p.1 = τ} x_p ≤ -count(ind, τ)`. -/
@[expose] def vcTypeLower (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) : List IntegerProgram.Inequality :=
  let n2 := (edgesInS I S).length
  let ind := indepAgents I S
  (observedTypes I S).map fun τ =>
    let cnt : ℕ := ind.countP fun v => decide (agentType I S v = τ)
    ⟨(gps.map fun p => if decide (p.1 = τ) then (-1 : ℤ) else 0) ++ List.replicate n2 0,
      -(cnt : ℤ)⟩

/-- Vertex-cover EF threshold constraints for each `(s, j) ∈ S.zipIdx`. -/
@[expose] def vcCoverEF (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) : List IntegerProgram.Inequality :=
  let eS := edgesInS I S
  S.zipIdx.map fun sj =>
    let s := sj.1
    let j := sj.2
    let coeffsX : List ℤ := gps.map fun p => -((crossUtil j p.1 p.2 : ℕ) : ℤ)
    let coeffsY : List ℤ := eS.map fun e =>
      if decide (e.u = s) then -((e.valU : ℕ) : ℤ)
      else if decide (e.v = s) then ((e.valV : ℕ) : ℤ)
      else 0
    let sumValV : ℕ := (eS.map fun e => if decide (e.v = s) then e.valV else 0).sum
    ⟨coeffsX ++ coeffsY, (sumValV : ℤ) - (agentMaxVal I s : ℤ)⟩

/-- Construct the single vertex-cover ILP from `(I, S, gps)` when `I` is well-formed (and the
empty `0`-variable ILP otherwise, ensuring the variable count is universally bounded by `κ I`). -/
@[expose] def buildVCILPFrom (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) : IntegerProgram :=
  if !I.wellFormedBool then ⟨0, []⟩
  else
    let n1 := gps.length
    let n2 := (edgesInS I S).length
    ⟨n1 + n2,
      vcNonnegX n1 n2 ++ vcNonnegY n1 n2 ++ vcUpperY n1 n2 ++
        vcTypeUpper I S gps ++ vcTypeLower I S gps ++ vcCoverEF I S gps⟩

/-- Pick the `rank`-th mask assigned to type `τ` by an ILP solution `sol`. -/
@[expose] def selectMaskForRank (gps : List (AgentType × ℕ)) (sol : List ℤ)
    (τ : AgentType) (rank : ℕ) : ℕ :=
  ((gps.zip sol).foldl (fun (acc : (Bool × ℕ) × ℕ) (q : (AgentType × ℕ) × ℤ) =>
    if !acc.1.1 && decide (q.1.1 = τ) then
      let c := q.2.toNat
      if decide (acc.1.2 < c) then ((true, acc.1.2), q.1.2)
      else ((false, acc.1.2 - c), acc.2)
    else acc) ((false, rank), 0)).2

/-- Mask assigned to independent-set agent `v` from an ILP solution `sol`. -/
@[expose] def assignMaskOfAgent (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) (sol : List ℤ) (v : ℕ) : ℕ :=
  let τ := agentType I S v
  let rank := ((indepAgents I S).filter fun u =>
    decide (u < v) && decide (agentType I S u = τ)).length
  selectMaskForRank gps sol τ rank

/-- Reconstruct an owner list (aligned with `I.edges`) from a feasible solution `sol` of
`buildVCILPFrom I S gps`. -/
@[expose] def reconstructVCOwners (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) (sol : List ℤ) : List ℕ :=
  let eS := edgesInS I S
  let n1 := gps.length
  I.edges.map fun e =>
    if decide (e.u ∈ S) && decide (e.v ∈ S) then
      let q := eS.idxOf e
      if decide (sol.getD (n1 + q) 0 = 1) then e.u else e.v
    else if decide (e.u ∈ S) then
      let j := S.idxOf e.u
      if (assignMaskOfAgent I S gps sol e.v).testBit j then e.v else e.u
    else
      let j := S.idxOf e.v
      if (assignMaskOfAgent I S gps sol e.u).testBit j then e.u else e.v

/-- End-to-end FPT constructive solver for **Theorem 8 (`thm:ILP_VC`)**: returns `some owners`
encoding an envy-free orientation of `I` whenever `I` is well-formed and admits an EF allocation,
and `none` otherwise. -/
@[expose] def findEFByVertexCover (I : EncodedGraphicalInstance) : Option (List ℕ) :=
  if !I.wellFormedBool then none
  else
    let S := findMinVertexCover I
    let gps := computeGoodPairs I S
    let P := buildVCILPFrom I S gps
    match lenstraSolve P with
    | none => none
    | some sol => some (reconstructVCOwners I S gps sol)

theorem edgeValBetween_eq (I : EncodedGraphicalInstance) (a b : ℕ) :
    edgeValBetween I a b =
      match I.edges.find? fun e =>
          (decide (e.u = a) && decide (e.v = b)) || (decide (e.u = b) && decide (e.v = a)) with
      | none => none
      | some e => if decide (e.u = a) then some (e.valU, e.valV) else some (e.valV, e.valU) := rfl

theorem agentType_eq (I : EncodedGraphicalInstance) (S : List ℕ) (v : ℕ) :
    agentType I S v = S.map (edgeValBetween I v) := rfl

theorem indepAgents_eq (I : EncodedGraphicalInstance) (S : List ℕ) :
    indepAgents I S = (List.range I.numAgents).filter fun v => !decide (v ∈ S) := rfl

theorem observedTypes_eq (I : EncodedGraphicalInstance) (S : List ℕ) :
    observedTypes I S = dedupList ((indepAgents I S).map (agentType I S)) := rfl

theorem typeMaxSelf_eq (τ : AgentType) :
    typeMaxSelf τ =
      τ.foldl (fun acc o =>
        match o with
        | none => acc
        | some p => if decide (acc ≤ p.1) then p.1 else acc) 0 := rfl

theorem typeSelfUtil_eq (τ : AgentType) (mask : ℕ) :
    typeSelfUtil τ mask =
      (τ.zipIdx.map fun q =>
        if mask.testBit q.2 then
          match q.1 with
          | none => 0
          | some p => p.1
        else 0).sum := rfl

theorem maskOnlyPresent_eq (τ : AgentType) (mask : ℕ) :
    maskOnlyPresent τ mask =
      τ.zipIdx.all fun q => !mask.testBit q.2 || q.1.isSome := rfl

theorem isGoodMask_eq (τ : AgentType) (mask : ℕ) :
    isGoodMask τ mask =
      (maskOnlyPresent τ mask && decide (typeMaxSelf τ ≤ typeSelfUtil τ mask)) := rfl

theorem crossUtil_eq (j : ℕ) (τ : AgentType) (mask : ℕ) :
    crossUtil j τ mask =
      if mask.testBit j then 0
      else
        match τ.getD j none with
        | none => 0
        | some p => p.2 := rfl

theorem gpInit_eq (p : EncodedGraphicalInstance × List ℕ) :
    gpInit p = ⟨p.2.length, observedTypes p.1 p.2, 0, []⟩ := rfl

@[simp] theorem gpInit_k (p : EncodedGraphicalInstance × List ℕ) :
    (gpInit p).k = p.2.length := rfl
@[simp] theorem gpInit_types (p : EncodedGraphicalInstance × List ℕ) :
    (gpInit p).types = observedTypes p.1 p.2 := rfl
@[simp] theorem gpInit_mask (p : EncodedGraphicalInstance × List ℕ) : (gpInit p).mask = 0 := rfl
@[simp] theorem gpInit_acc (p : EncodedGraphicalInstance × List ℕ) : (gpInit p).acc = [] := rfl

theorem gpStep_eq (s : GoodPairState) :
    gpStep s =
      if decide (s.mask.size ≤ s.k) then
        let added := (s.types.filter fun τ => isGoodMask τ s.mask).map fun τ => (τ, s.mask)
        some ⟨s.k, s.types, s.mask + 1, s.acc ++ added⟩
      else none := rfl

theorem gpSteps_eq (s : GoodPairState) : gpSteps s = 2 ^ s.k - s.mask := rfl

theorem computeGoodPairs_eq (I : EncodedGraphicalInstance) (S : List ℕ) :
    computeGoodPairs I S = (gpRun (gpInit (I, S))).acc := rfl

theorem edgesInS_eq (I : EncodedGraphicalInstance) (S : List ℕ) :
    edgesInS I S = I.edges.filter fun e => decide (e.u ∈ S) && decide (e.v ∈ S) := rfl

theorem agentMaxVal_eq (I : EncodedGraphicalInstance) (a : ℕ) :
    agentMaxVal I a =
      I.edges.foldl (fun acc e =>
        if decide (e.u = a) then (if decide (acc ≤ e.valU) then e.valU else acc)
        else if decide (e.v = a) then (if decide (acc ≤ e.valV) then e.valV else acc)
        else acc) 0 := rfl

theorem vcNonnegX_eq (n1 n2 : ℕ) :
    vcNonnegX n1 n2 =
      (List.range n1).map fun idx =>
        ⟨(List.range (n1 + n2)).map fun r => if decide (r = idx) then (-1 : ℤ) else 0, 0⟩ := rfl

theorem vcNonnegY_eq (n1 n2 : ℕ) :
    vcNonnegY n1 n2 =
      (List.range n2).map fun q =>
        ⟨(List.range (n1 + n2)).map fun r =>
          if decide (r = n1 + q) then (-1 : ℤ) else 0, 0⟩ := rfl

theorem vcUpperY_eq (n1 n2 : ℕ) :
    vcUpperY n1 n2 =
      (List.range n2).map fun q =>
        ⟨(List.range (n1 + n2)).map fun r => if decide (r = n1 + q) then (1 : ℤ) else 0, 1⟩ := rfl

theorem vcTypeUpper_eq (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) :
    vcTypeUpper I S gps =
      let n2 := (edgesInS I S).length
      let ind := indepAgents I S
      (observedTypes I S).map fun τ =>
        let cnt : ℕ := ind.countP fun v => decide (agentType I S v = τ)
        ⟨(gps.map fun p => if decide (p.1 = τ) then (1 : ℤ) else 0) ++ List.replicate n2 0,
          (cnt : ℤ)⟩ := rfl

theorem vcTypeLower_eq (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) :
    vcTypeLower I S gps =
      let n2 := (edgesInS I S).length
      let ind := indepAgents I S
      (observedTypes I S).map fun τ =>
        let cnt : ℕ := ind.countP fun v => decide (agentType I S v = τ)
        ⟨(gps.map fun p => if decide (p.1 = τ) then (-1 : ℤ) else 0) ++ List.replicate n2 0,
          -(cnt : ℤ)⟩ := rfl

theorem vcCoverEF_eq (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) :
    vcCoverEF I S gps =
      let eS := edgesInS I S
      S.zipIdx.map fun sj =>
        let s := sj.1
        let j := sj.2
        let coeffsX : List ℤ := gps.map fun p => -((crossUtil j p.1 p.2 : ℕ) : ℤ)
        let coeffsY : List ℤ := eS.map fun e =>
          if decide (e.u = s) then -((e.valU : ℕ) : ℤ)
          else if decide (e.v = s) then ((e.valV : ℕ) : ℤ)
          else 0
        let sumValV : ℕ := (eS.map fun e => if decide (e.v = s) then e.valV else 0).sum
        ⟨coeffsX ++ coeffsY, (sumValV : ℤ) - (agentMaxVal I s : ℤ)⟩ := rfl

theorem buildVCILPFrom_eq (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) :
    buildVCILPFrom I S gps =
      if !I.wellFormedBool then ⟨0, []⟩
      else
        let n1 := gps.length
        let n2 := (edgesInS I S).length
        ⟨n1 + n2,
          vcNonnegX n1 n2 ++ vcNonnegY n1 n2 ++ vcUpperY n1 n2 ++
            vcTypeUpper I S gps ++ vcTypeLower I S gps ++ vcCoverEF I S gps⟩ := rfl

theorem selectMaskForRank_eq (gps : List (AgentType × ℕ)) (sol : List ℤ)
    (τ : AgentType) (rank : ℕ) :
    selectMaskForRank gps sol τ rank =
      ((gps.zip sol).foldl (fun (acc : (Bool × ℕ) × ℕ) (q : (AgentType × ℕ) × ℤ) =>
        if !acc.1.1 && decide (q.1.1 = τ) then
          let c := q.2.toNat
          if decide (acc.1.2 < c) then ((true, acc.1.2), q.1.2)
          else ((false, acc.1.2 - c), acc.2)
        else acc) ((false, rank), 0)).2 := rfl

theorem assignMaskOfAgent_eq (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) (sol : List ℤ) (v : ℕ) :
    assignMaskOfAgent I S gps sol v =
      let τ := agentType I S v
      let rank := ((indepAgents I S).filter fun u =>
        decide (u < v) && decide (agentType I S u = τ)).length
      selectMaskForRank gps sol τ rank := rfl

theorem reconstructVCOwners_eq (I : EncodedGraphicalInstance) (S : List ℕ)
    (gps : List (AgentType × ℕ)) (sol : List ℤ) :
    reconstructVCOwners I S gps sol =
      let eS := edgesInS I S
      let n1 := gps.length
      I.edges.map fun e =>
        if decide (e.u ∈ S) && decide (e.v ∈ S) then
          let q := eS.idxOf e
          if decide (sol.getD (n1 + q) 0 = 1) then e.u else e.v
        else if decide (e.u ∈ S) then
          let j := S.idxOf e.u
          if (assignMaskOfAgent I S gps sol e.v).testBit j then e.v else e.u
        else
          let j := S.idxOf e.v
          if (assignMaskOfAgent I S gps sol e.u).testBit j then e.u else e.v := rfl

theorem findEFByVertexCover_eq (I : EncodedGraphicalInstance) :
    findEFByVertexCover I =
      if !I.wellFormedBool then none
      else
        let S := findMinVertexCover I
        let gps := computeGoodPairs I S
        let P := buildVCILPFrom I S gps
        match lenstraSolve P with
        | none => none
        | some sol => some (reconstructVCOwners I S gps sol) := rfl

end VCILPDefs

end Papers.arxiv_2410_14272
