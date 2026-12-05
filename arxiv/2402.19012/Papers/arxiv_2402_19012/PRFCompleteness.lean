module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi,
   "Algorithmically Expressive, Always-Terminating Model for Reversible Computation",
   arXiv:2402.19012, https://arxiv.org/abs/2402.19012. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.List
public import Papers.arxiv_2402_19012.MSRLGadgets

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Primitive Recursive Completeness of `M-SRL` and `For_est` (`arXiv:2402.19012`, Corollary 1)

This module proves unconditionally under standard Lean axioms that Matos' `M-SRL` and consequently
`For_est` are $\mathsf{PRF}$-complete (Corollary 1, `corollary:forest is PRF-complete`,
`main.tex:1216-1221`), without invoking any external axioms or megatheorems:

- By structural induction on Mathlib's `Nat.Primrec'` using the zero-garbage reversible gadgets
  from `MSRLGadgets` and Bennett uncomputation (`evalMSRL_bennett`), we prove `msrl_prf_complete`.
- Combining `msrl_prf_complete` with Theorem 3 (`forest_complete_wrt_msrl`), we obtain
  `forest_prf_complete` (multi-ary `Nat.Primrec'`) and `forest_prf_complete_unary` (unary
  `Primrec : (ℕ → ℕ) → Prop`).
- We also record the definition of weak $\mathsf{PRF}$-soundness (`IsWeaklyPRFSound`, Remark at
  `main.tex:1225-1227`).
-/

namespace Papers.arxiv_2402_19012

public section

/-! ## Clean `M-SRL` Computability of All Primitive Recursive Functions (`Nat.Primrec'`) -/

/-- A function `f : List.Vector ℕ n → ℕ` is cleanly additively computable in `M-SRL` if for every
allocation of input registers `ins`, distinct output register `out`, and scratch base `base`, there
exists a well-formed `M-SRL` program that adds `f v` to `out` while restoring all inputs and
zero-initialized scratch registers `[base, top)`. -/
def MSRLCleanComputable {n : ℕ} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (ins : Fin n → ℕ) (out base : ℕ),
    (∀ i, ins i < base) → out < base → (∀ i, ins i ≠ out) →
    ∃ (P : MSRLTerm ℕ) (top : ℕ),
      base ≤ top ∧ P.IsWF ∧
      (∀ x ∈ P.dom, x = out ∨ (∃ i, ins i = x) ∨ (base ≤ x ∧ x < top)) ∧
      (∀ x ∈ P.wdom, x = out ∨ (base ≤ x ∧ x < top)) ∧
      ∀ (σ : State ℕ) (v : List.Vector ℕ n),
        (∀ i, σ (ins i) = (v.get i : ℤ)) →
        (∀ a, base ≤ a → a < top → σ a = 0) →
        evalMSRL P σ = Function.update σ out (σ out + (f v : ℤ))

private theorem msrlClean_comp {m n : ℕ} {f : List.Vector ℕ m → ℕ}
    {g : Fin m → List.Vector ℕ n → ℕ}
    (hf : MSRLCleanComputable f) (hg : ∀ j, MSRLCleanComputable (g j)) :
    MSRLCleanComputable (fun v => f (List.Vector.ofFn fun j => g j v)) := by
  intro ins out base hins hout hne
  let tmp : Fin m → ℕ := fun j => base + j.val
  let base₁ : ℕ := base + m
  have hcomp_prefix : ∀ k : ℕ, k ≤ m →
      ∃ (G : MSRLTerm ℕ) (topG : ℕ),
        base₁ ≤ topG ∧ G.IsWF ∧
        (∀ x ∈ G.dom, (∃ i, ins i = x) ∨ (base ≤ x ∧ x < topG)) ∧
        (∀ x ∈ G.wdom, base ≤ x ∧ x < topG) ∧
        ∀ (σ : State ℕ) (v : List.Vector ℕ n),
          (∀ i, σ (ins i) = (v.get i : ℤ)) →
          (∀ a, base ≤ a → a < topG → σ a = 0) →
          (∀ x, x < base → evalMSRL G σ x = σ x) ∧
          (∀ j : Fin m, j.val < k → evalMSRL G σ (tmp j) = (g j v : ℤ)) ∧
          (∀ j : Fin m, k ≤ j.val → evalMSRL G σ (tmp j) = 0) ∧
          (∀ a, base₁ ≤ a → a < topG → evalMSRL G σ a = 0) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨.seq (.inc base) (.dec base), base₁ + 1, by omega,
          .seq (.inc base) (.dec base), ?_, ?_, ?_⟩
        · intro x hx
          simp only [MSRLTerm.dom_seq, MSRLTerm.dom_inc, MSRLTerm.dom_dec, Finset.mem_union,
            Finset.mem_singleton] at hx
          right; omega
        · intro x hx
          simp only [MSRLTerm.wdom_seq, MSRLTerm.wdom_inc, MSRLTerm.wdom_dec, Finset.mem_union,
            Finset.mem_singleton] at hx
          omega
        · intro σ v _ hanc
          have hid : evalMSRL (.seq (.inc base) (.dec base)) σ = σ := by
            ext y
            by_cases hy : y = base
            · subst hy; simp
            · simp [Function.update_of_ne hy]
          rw [hid]
          refine ⟨fun _ _ => rfl, fun j hj => by omega,
            fun j _ => hanc (tmp j) (by simp [tmp]) (by simp [tmp, base₁]; omega),
            fun a ha1 ha2 => hanc a (by omega) ha2⟩
    | succ k ih =>
        intro hkm
        rcases ih (by omega) with ⟨G, topG, htopG, hGwf, hGdom, hGwdom, hGspec⟩
        let jk : Fin m := ⟨k, hkm⟩
        rcases hg jk ins (tmp jk) base₁
            (fun i => by have := hins i; omega) (by simp [tmp, jk, base₁]; omega)
            (fun i => by have := hins i; simp [tmp, jk]; omega) with
          ⟨Pj, topJ, htopJ, hJwf, hJdom, hJwdom, hJspec⟩
        refine ⟨.seq G Pj, max topG topJ, le_trans htopG (le_max_left _ _),
          .seq hGwf hJwf, ?_, ?_, ?_⟩
        · intro x hx
          simp only [MSRLTerm.dom_seq, Finset.mem_union] at hx
          rcases hx with hx | hx
          · rcases hGdom x hx with hi | ⟨h1, h2⟩
            · exact Or.inl hi
            · exact Or.inr ⟨h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
          · rcases hJdom x hx with rfl | hi | ⟨h1, h2⟩
            · exact Or.inr ⟨by simp [tmp], by simp [tmp, jk]; omega⟩
            · exact Or.inl hi
            · exact Or.inr ⟨by omega, lt_of_lt_of_le h2 (le_max_right _ _)⟩
        · intro x hx
          simp only [MSRLTerm.wdom_seq, Finset.mem_union] at hx
          rcases hx with hx | hx
          · rcases hGwdom x hx with ⟨h1, h2⟩
            exact ⟨h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
          · rcases hJwdom x hx with rfl | ⟨h1, h2⟩
            · exact ⟨by simp [tmp], by simp [tmp, jk]; omega⟩
            · exact ⟨by omega, lt_of_lt_of_le h2 (le_max_right _ _)⟩
        · intro σ v hv hanc
          rcases hGspec σ v hv (fun a ha1 ha2 => hanc a ha1 (lt_of_lt_of_le ha2 (le_max_left _ _)))
            with ⟨hGlt, hGdone, hGrem, hGanc⟩
          have hJ_in : ∀ i, evalMSRL G σ (ins i) = (v.get i : ℤ) := fun i =>
            (hGlt (ins i) (hins i)).trans (hv i)
          have hJ_anc : ∀ a, base₁ ≤ a → a < topJ → evalMSRL G σ a = 0 := by
            intro a ha1 ha2
            by_cases haG : a < topG
            · exact hGanc a ha1 haG
            · have ha_nw : a ∉ G.wdom := fun hw => by
                have := (hGwdom a hw).2; omega
              rw [msrl_read_only_preservation G σ ha_nw]
              exact hanc a (by omega) (lt_of_lt_of_le ha2 (le_max_right _ _))
          have hJev := hJspec (evalMSRL G σ) v hJ_in hJ_anc
          simp only [evalMSRL_seq, hJev]
          refine ⟨fun x hx => ?_, fun j hj => ?_, fun j hj => ?_, fun a ha1 ha2 => ?_⟩
          · have hne' : x ≠ tmp jk := by simp [tmp, jk]; omega
            rw [Function.update_of_ne hne', hGlt x hx]
          · by_cases hjk : j = jk
            · subst hjk
              rw [Function.update_self, hGrem jk (by simp [jk]), zero_add]
            · have hne' : tmp j ≠ tmp jk := by
                intro hEq
                apply hjk
                apply Fin.ext
                simp only [tmp, jk] at hEq ⊢
                omega
              have hlt' : j.val < k := by
                have : j.val ≠ k := fun hEq => hjk (Fin.ext hEq)
                omega
              rw [Function.update_of_ne hne', hGdone j hlt']
          · have hne' : tmp j ≠ tmp jk := by simp [tmp, jk]; omega
            rw [Function.update_of_ne hne', hGrem j (by omega)]
          · have hne' : a ≠ tmp jk := by simp [tmp, jk]; omega
            rw [Function.update_of_ne hne']
            by_cases haG : a < topG
            · exact hGanc a ha1 haG
            · have ha_nw : a ∉ G.wdom := fun hw => by
                have := (hGwdom a hw).2; omega
              rw [msrl_read_only_preservation G σ ha_nw]
              exact hanc a (by omega) ha2
  rcases hcomp_prefix m le_rfl with ⟨G, topG, htopG, hGwf, hGdom, hGwdom, hGspec⟩
  rcases hf tmp out base₁ (fun j => by simp [tmp, base₁]) (by omega)
      (fun j => by simp [tmp]; omega) with
    ⟨Pf, topF, htopF, hFwf, hFdom, hFwdom, hFspec⟩
  have hout_not_G : out ∉ G.dom := by
    intro hmem
    rcases hGdom out hmem with ⟨i, hi⟩ | ⟨h1, _⟩
    · exact hne i hi
    · omega
  refine ⟨.seq G (.seq Pf G.inv), max topG topF, le_trans (by omega) (le_max_left _ _),
    .seq hGwf (.seq hFwf hGwf.inv), ?_, ?_, ?_⟩
  · intro x hx
    simp only [MSRLTerm.dom_seq, MSRLTerm.dom_inv, Finset.mem_union] at hx
    rcases hx with hx | hx | hx
    · rcases hGdom x hx with hi | ⟨h1, h2⟩
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr ⟨h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩)
    · rcases hFdom x hx with rfl | ⟨j, rfl⟩ | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨by simp [tmp], by simp [tmp]; omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, lt_of_lt_of_le h2 (le_max_right _ _)⟩)
    · rcases hGdom x hx with hi | ⟨h1, h2⟩
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr ⟨h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩)
  · intro x hx
    simp only [MSRLTerm.wdom_seq, MSRLTerm.wdom_inv, Finset.mem_union] at hx
    rcases hx with hx | hx | hx
    · rcases hGwdom x hx with ⟨h1, h2⟩
      exact Or.inr ⟨h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
    · rcases hFwdom x hx with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, lt_of_lt_of_le h2 (le_max_right _ _)⟩
    · rcases hGwdom x hx with ⟨h1, h2⟩
      exact Or.inr ⟨h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
  · intro σ v hv hanc
    rcases hGspec σ v hv (fun a ha1 ha2 => hanc a ha1 (lt_of_lt_of_le ha2 (le_max_left _ _)))
      with ⟨hGlt, hGdone, _, hGanc⟩
    have hF_in : ∀ j : Fin m,
        evalMSRL G σ (tmp j) = ((List.Vector.ofFn fun j => g j v).get j : ℤ) := by
      intro j
      simp [hGdone j j.isLt]
    have hF_anc : ∀ a, base₁ ≤ a → a < topF → evalMSRL G σ a = 0 := by
      intro a ha1 ha2
      by_cases haG : a < topG
      · exact hGanc a ha1 haG
      · have ha_nw : a ∉ G.wdom := fun hw => by have := (hGwdom a hw).2; omega
        rw [msrl_read_only_preservation G σ ha_nw]
        exact hanc a (by omega) (lt_of_lt_of_le ha2 (le_max_right _ _))
    simp only [evalMSRL_seq]
    rw [hFspec (evalMSRL G σ) (List.Vector.ofFn fun j => g j v) hF_in hF_anc]
    rw [hGlt out hout, ← evalMSRL_update_of_notMem_dom hout_not_G]
    exact msrl_inv_left hGwf _

private theorem msrlClean_prec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : MSRLCleanComputable f) (hg : MSRLCleanComputable g) :
    MSRLCleanComputable
      (fun v : List.Vector ℕ (n + 1) =>
        v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) := by
  intro ins out base hins hout hne
  let kReg : ℕ := ins 0
  let tailIns : Fin n → ℕ := fun i => ins i.succ
  let acc : ℕ := base
  let next : ℕ := base + 1
  let jReg : ℕ := base + 2
  let stack : ℕ := base + 3
  let base₁ : ℕ := base + 4
  let gIns : Fin (n + 2) → ℕ := Fin.cons jReg (Fin.cons acc tailIns)
  rcases hf tailIns acc base₁
      (fun i => by have := hins i.succ; dsimp only [tailIns]; omega) (by omega)
      (fun i => by have := hins i.succ; dsimp only [tailIns]; omega) with
    ⟨Pf, topF, htopF, hFwf, hFdom, hFwdom, hFspec⟩
  rcases hg gIns next base₁
      (fun i => by
        refine Fin.cases (by simp [gIns, jReg, base₁]) (fun i₁ => ?_) i
        refine Fin.cases (by simp [gIns, acc, base₁]) (fun i₂ => ?_) i₁
        have := hins i₂.succ
        simp [gIns, tailIns]; omega)
      (by omega)
      (fun i => by
        refine Fin.cases (by simp [gIns, jReg, next]) (fun i₁ => ?_) i
        refine Fin.cases (by simp [gIns, acc, next]) (fun i₂ => ?_) i₁
        have := hins i₂.succ
        simp [gIns, tailIns]; omega) with
    ⟨Pg, topG, htopG, hGwf, hGdom, hGwdom, hGspec⟩
  let push : MSRLTerm ℕ := msrlPushStack stack acc base₁
  have hpush_wf : push.IsWF := msrlPushStack_isWF (by omega) (by omega) (by omega)
  let stepP : MSRLTerm ℕ :=
    .seq Pg (.seq push (.seq (msrlMove next acc) (.inc jReg)))
  have hstep_wf : stepP.IsWF :=
    .seq hGwf (.seq hpush_wf (.seq (msrlMove_isWF (by omega)) (.inc jReg)))
  let top : ℕ := max (max topF topG) (base₁ + 10)
  have hstep_wdom : ∀ x ∈ stepP.wdom, base ≤ x ∧ x < top := by
    intro x hx
    simp only [stepP, MSRLTerm.wdom_seq, MSRLTerm.wdom_inc, Finset.mem_union,
      Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | rfl
    · rcases hGwdom x hx with rfl | ⟨h1, h2⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, lt_of_lt_of_le h2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩
    · have hpd := msrlPushStack_dom x (push.wdom_subset_dom hx)
      rcases hpd with rfl | rfl | ⟨h1, h2⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, lt_of_lt_of_le h2 (le_max_right _ _)⟩
    · rcases msrlMove_wdom x hx with rfl | rfl <;> exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have hk_not_step : kReg ∉ stepP.wdom := by
    intro hmem
    have h1 := (hstep_wdom kReg hmem).1
    have h2 := hins 0
    omega
  let fwd : MSRLTerm ℕ := .seq Pf (.forLoop kReg stepP)
  have hfwd_wf : fwd.IsWF := .seq hFwf (.forLoop hstep_wf hk_not_step)
  have hfwd_dom : ∀ x ∈ fwd.dom, (∃ i, ins i = x) ∨ (base ≤ x ∧ x < top) := by
    intro x hx
    simp only [fwd, stepP, MSRLTerm.dom_seq, MSRLTerm.dom_forLoop, MSRLTerm.dom_inc,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | rfl | hx | hx | hx | rfl
    · rcases hFdom x hx with rfl | ⟨i, rfl⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨i.succ, rfl⟩
      · exact Or.inr ⟨by omega, lt_of_lt_of_le h2 (le_trans (le_max_left _ _) (le_max_left _ _))⟩
    · exact Or.inl ⟨0, rfl⟩
    · rcases hGdom x hx with rfl | ⟨i, rfl⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · refine Fin.cases (Or.inr (by simp only [gIns, Fin.cons_zero, jReg, top, base₁]; omega))
          (fun i₁ => ?_) i
        refine Fin.cases
          (Or.inr (by simp only [gIns, Fin.cons_succ, Fin.cons_zero, acc, top, base₁]; omega))
          (fun i₂ => ?_) i₁
        exact Or.inl ⟨i₂.succ, rfl⟩
      · exact Or.inr ⟨by omega, lt_of_lt_of_le h2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩
    · rcases msrlPushStack_dom x hx with rfl | rfl | ⟨h1, h2⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, lt_of_lt_of_le h2 (le_max_right _ _)⟩
    · rcases msrlMove_dom x hx with rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hfwd_wdom : ∀ x ∈ fwd.wdom, base ≤ x ∧ x < top := by
    intro x hx
    simp only [fwd, MSRLTerm.wdom_seq, MSRLTerm.wdom_forLoop, Finset.mem_union] at hx
    rcases hx with hx | hx
    · rcases hFwdom x hx with rfl | ⟨h1, h2⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, lt_of_lt_of_le h2 (le_trans (le_max_left _ _) (le_max_left _ _))⟩
    · exact hstep_wdom x hx
  have hout_not_fwd : out ∉ fwd.dom := by
    intro hmem
    rcases hfwd_dom out hmem with ⟨i, hi⟩ | ⟨h1, _⟩
    · exact hne i hi
    · omega
  let P : MSRLTerm ℕ := .seq fwd (.seq (.forLoop acc (.inc out)) fwd.inv)
  refine ⟨P, top, by omega,
    .seq hfwd_wf (.seq (.forLoop (.inc out) (by simp; omega)) hfwd_wf.inv), ?_, ?_, ?_⟩
  · intro x hx
    simp only [P, MSRLTerm.dom_seq, MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, MSRLTerm.dom_inv,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | (rfl | rfl) | hx
    · rcases hfwd_dom x hx with hi | hrange
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hrange)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inl rfl
    · rcases hfwd_dom x hx with hi | hrange
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hrange)
  · intro x hx
    simp only [P, MSRLTerm.wdom_seq, MSRLTerm.wdom_forLoop, MSRLTerm.wdom_inc, MSRLTerm.wdom_inv,
      Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hx | rfl | hx
    · exact Or.inr (hfwd_wdom x hx)
    · exact Or.inl rfl
    · exact Or.inr (hfwd_wdom x hx)
  · intro σ v hv hanc
    rw [evalMSRL_bennett hfwd_wf hout_not_fwd (by omega)]
    congr 1
    congr 1
    let recVal : ℕ → ℕ := fun m => Nat.rec (f v.tail) (fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) m
    have hPf_in : ∀ i : Fin n, σ (tailIns i) = (v.tail.get i : ℤ) := by
      intro i
      simpa [tailIns, List.Vector.get_tail_succ] using hv i.succ
    have hPf_anc : ∀ a, base₁ ≤ a → a < topF → σ a = 0 := fun a ha1 ha2 =>
      hanc a (by omega) (lt_of_lt_of_le ha2 (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hPf := hFspec σ v.tail hPf_in hPf_anc
    simp only [fwd, evalMSRL_seq, hPf]
    set σ₀ : State ℕ := Function.update σ acc (σ acc + (f v.tail : ℤ))
    have hσ₀k : σ₀ kReg = (v.head : ℤ) := by
      have hklt : kReg ≠ acc := by have := hins 0; omega
      have hhead : v.get 0 = v.head := by
        cases v using List.Vector.casesOn with
        | cons a tl => rfl
      rw [show σ₀ kReg = Function.update σ acc (σ acc + (f v.tail : ℤ)) kReg from rfl,
        Function.update_of_ne hklt]
      simpa [kReg, hhead] using hv 0
    rw [evalMSRL_forLoop_nonneg (by omega)]
    have hkNat : (σ₀ kReg).toNat = v.head := by omega
    rw [hkNat]
    have hloop_inv : ∀ m : ℕ,
        let σm := (evalMSRL stepP)^[m] σ₀
        σm acc = (Nat.cast (recVal m) : ℤ) ∧
        σm next = 0 ∧
        σm jReg = (m : ℤ) ∧
        (∃ sVal : ℕ, σm stack = (sVal : ℤ)) ∧
        (∀ i : Fin n, σm (tailIns i) = (v.tail.get i : ℤ)) ∧
        (∀ a, base₁ ≤ a → a < top → σm a = 0) := by
      intro m
      induction m with
      | zero =>
          refine ⟨?_, ?_, ?_, ⟨0, ?_⟩, ?_, ?_⟩
          · rw [Function.iterate_zero_apply]
            simp only [σ₀]
            rw [Function.update_self, hanc acc le_rfl (by omega), zero_add]
            rfl
          · rw [Function.iterate_zero_apply]
            simp only [σ₀]
            rw [Function.update_of_ne (by omega)]
            exact hanc next (by omega) (by omega)
          · rw [Function.iterate_zero_apply]
            simp only [σ₀]
            rw [Function.update_of_ne (by omega)]
            exact hanc jReg (by omega) (by omega)
          · rw [Function.iterate_zero_apply]
            simp only [σ₀]
            rw [Function.update_of_ne (by omega)]
            exact hanc stack (by omega) (by omega)
          · intro i
            have hne' : tailIns i ≠ acc := by have := hins i.succ; dsimp only [tailIns]; omega
            rw [Function.iterate_zero_apply]
            simp only [σ₀]
            rw [Function.update_of_ne hne', hPf_in i]
          · intro a ha1 ha2
            rw [Function.iterate_zero_apply]
            simp only [σ₀]
            rw [Function.update_of_ne (by omega)]
            exact hanc a (by omega) ha2
      | succ m ih =>
          rcases ih with ⟨hacc, hnext, hj, ⟨sVal, hstack⟩, htail, hanc_m⟩
          rw [Function.iterate_succ_apply']
          set σm := (evalMSRL stepP)^[m] σ₀
          simp only [stepP, evalMSRL_seq]
          let gv : List.Vector ℕ (n + 2) := m ::ᵥ recVal m ::ᵥ v.tail
          have hPg_in : ∀ i : Fin (n + 2), σm (gIns i) = (gv.get i : ℤ) := by
            intro i
            refine Fin.cases ?_ (fun i₁ => ?_) i
            · simpa [gIns, gv] using hj
            · refine Fin.cases ?_ (fun i₂ => ?_) i₁
              · have h1 : gv.get 1 = recVal m := rfl
                simpa [gIns, h1] using hacc
              · simpa [gIns, gv] using htail i₂
          have hPg_anc : ∀ a, base₁ ≤ a → a < topG → σm a = 0 := fun a ha1 ha2 =>
            hanc_m a ha1 (lt_of_lt_of_le ha2 (le_trans (le_max_right _ _) (le_max_left _ _)))
          rw [hGspec σm gv hPg_in hPg_anc]
          set σm1 : State ℕ := Function.update σm next (σm next + (g gv : ℤ))
          rw [msrlPushStack_eval (by omega) (by omega) (by omega)
            (sVal := sVal) (vVal := recVal m)
            (by simp only [σm1]; rw [Function.update_of_ne (by omega), hstack])
            (by simp only [σm1]; rw [Function.update_of_ne (by omega), hacc])
            (fun a ha1 ha2 => by
              simp only [σm1]
              rw [Function.update_of_ne (by omega)]
              exact hanc_m a ha1 (lt_of_lt_of_le ha2 (le_max_right _ _)))]
          rw [msrlMove_eval (by omega) (Function.update_self acc 0 _)]
          simp only [evalMSRL_inc]
          refine ⟨?_, ?_, ?_, ⟨(2 * sVal + 1) * 2 ^ recVal m, ?_⟩, ?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
            simp only [σm1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self, hnext, zero_add]
          · rw [Function.update_of_ne (by omega), Function.update_self]
          · rw [Function.update_self, Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            simp only [σm1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), hj]
            push_cast
            rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
          · intro i
            have hi_lt : tailIns i < base := hins i.succ
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            simp only [σm1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), htail i]
          · intro a ha1 ha2
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            simp only [σm1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), hanc_m a ha1 ha2]
    exact (hloop_inv v.head).1

/-- **Unconditional $\mathsf{PRF}$-completeness of Matos' `M-SRL`**: every primitive recursive
function `f : List.Vector ℕ n → ℕ` (`Nat.Primrec' f`) is cleanly additively computable in
`M-SRL` under standard Lean axioms. -/
theorem msrl_prf_complete {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    MSRLCleanComputable f := by
  induction hf with
  | zero =>
      intro ins out base _ _ _
      refine ⟨.seq (.inc out) (.dec out), base, le_rfl, .seq (.inc out) (.dec out), ?_, ?_, ?_⟩
      · intro x hx
        simp only [MSRLTerm.dom_seq, MSRLTerm.dom_inc, MSRLTerm.dom_dec, Finset.mem_union,
          Finset.mem_singleton] at hx
        exact Or.inl (by tauto)
      · intro x hx
        simp only [MSRLTerm.wdom_seq, MSRLTerm.wdom_inc, MSRLTerm.wdom_dec, Finset.mem_union,
          Finset.mem_singleton] at hx
        exact Or.inl (by tauto)
      · intro σ _ _ _
        ext y
        by_cases hy : y = out
        · subst hy; simp
        · simp [Function.update_of_ne hy]
  | succ =>
      intro ins out base _ _ hne
      refine ⟨.seq (.forLoop (ins 0) (.inc out)) (.inc out), base, le_rfl,
        .seq (.forLoop (.inc out) (by simp [hne 0])) (.inc out), ?_, ?_, ?_⟩
      · intro x hx
        simp only [MSRLTerm.dom_seq, MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with (rfl | rfl) | rfl
        · exact Or.inr (Or.inl ⟨0, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl rfl
      · intro x hx
        simp only [MSRLTerm.wdom_seq, MSRLTerm.wdom_forLoop, MSRLTerm.wdom_inc, Finset.mem_union,
          Finset.mem_singleton] at hx
        exact Or.inl (by tauto)
      · intro σ v hv _
        have hhead : v.get 0 = v.head := by
          cases v using List.Vector.casesOn with
          | cons a tl => rfl
        simp only [evalMSRL_seq, evalMSRL_forLoop_inc (hne 0), evalMSRL_inc]
        ext y
        by_cases hy : y = out
        · subst hy
          simp only [Function.update_self, hv 0, hhead]
          push_cast
          omega
        · simp [Function.update_of_ne hy]
  | get i =>
      intro ins out base _ _ hne
      refine ⟨.forLoop (ins i) (.inc out), base, le_rfl,
        .forLoop (.inc out) (by simp [hne i]), ?_, ?_, ?_⟩
      · intro x hx
        simp only [MSRLTerm.dom_forLoop, MSRLTerm.dom_inc, Finset.mem_insert,
          Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inl rfl
      · intro x hx
        simp only [MSRLTerm.wdom_forLoop, MSRLTerm.wdom_inc, Finset.mem_singleton] at hx
        exact Or.inl hx
      · intro σ v hv _
        rw [evalMSRL_forLoop_inc (hne i), hv i]
  | comp _ _ _ ihf ihg =>
      exact msrlClean_comp ihf ihg
  | prec _ _ ihf ihg =>
      exact msrlClean_prec ihf ihg

/-! ## Corollary 1: `For_est` is $\mathsf{PRF}$-Complete -/

/-- A `For_est` term `F` computes `f : List.Vector ℕ n → ℕ` using input variables `0, ..., n - 1`,
output variable `n`, and zero-initialized auxiliary variables `> n`. -/
def ForestComputes {n : ℕ} (F : ForestTerm ℕ) (f : List.Vector ℕ n → ℕ) : Prop :=
  F.IsWF ∧
  ∀ (v : List.Vector ℕ n) (σ : State ℕ),
    (∀ i : Fin n, σ i.val = (v.get i : ℤ)) →
    (∀ x, n ≤ x → σ x = 0) →
    ∃ τ : State ℕ, EvalF σ F (some τ) ∧ τ n = (f v : ℤ)

/-- **Corollary 1 (`corollary:forest is PRF-complete`, `main.tex:1216-1219`)**: for every
multi-ary primitive recursive function `f : List.Vector ℕ n → ℕ` (`Nat.Primrec' f`), there exists
a well-formed `For_est` term `F` that computes `f`. -/
theorem forest_prf_complete {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∃ F : ForestTerm ℕ, ForestComputes F f := by
  let ins : Fin n → ℕ := fun i => i.val
  rcases msrl_prf_complete hf ins n (n + 1) (fun i => by simp [ins]; omega) (by omega)
      (fun i => by simp [ins]; omega) with ⟨P, top, _, hPwf, _, _, hPspec⟩
  let avoid : Finset ℕ := P.dom ∪ Finset.range (n + 1)
  let F : ForestTerm ℕ := translateMSRLAvoid avoid P
  rcases translateMSRLAvoid_spec P avoid with ⟨hT, hdisj⟩
  refine ⟨F, hT.isWF hPwf, fun v σ hvin hzero => ?_⟩
  have hPev : evalMSRL P σ = Function.update σ n (σ n + (f v : ℤ)) :=
    hPspec σ v hvin (fun a ha1 _ => hzero a (by omega))
  have hsim : Simulates P F σ σ := by
    refine simulates_mk (fun _ _ => rfl) (fun x hx => ?_)
    have hx_not_avoid : x ∉ avoid := Finset.disjoint_right.mp hdisj hx
    have hxn : n + 1 ≤ x := by
      by_contra hlt
      apply hx_not_avoid
      simp only [avoid, Finset.mem_union, Finset.mem_range]
      right
      omega
    exact hzero x (by omega)
  rcases forest_complete_wrt_msrl hPwf hT hPev hsim with ⟨τ, hF, hsim_τ⟩
  refine ⟨τ, hF, ?_⟩
  have hσn : σ n = 0 := hzero n le_rfl
  by_cases hn_dom : n ∈ P.dom
  · have hEq := hsim_τ.equiv hn_dom
    simp only [Function.update_self, hσn, zero_add] at hEq
    exact hEq.symm
  · have hnw : n ∉ P.wdom := fun hw => hn_dom (P.wdom_subset_dom hw)
    have hmsrl := msrl_read_only_preservation P σ hnw
    rw [hPev] at hmsrl
    simp only [Function.update_self, hσn, zero_add] at hmsrl
    have hnl : n ∉ F.lead := Finset.disjoint_left.mp hdisj (by simp [avoid])
    have hnFw : n ∉ F.wdom := by
      rw [hT.wdom_eq, Finset.mem_union]
      exact not_or.mpr ⟨hnw, hnl⟩
    rw [read_only_preservation hF hnFw, hσn, hmsrl]

/-- Unary version of Corollary 1: every primitive recursive function `f : ℕ → ℕ` (`Primrec f`)
is computed by a well-formed `For_est` term. -/
theorem forest_prf_complete_unary {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ F : ForestTerm ℕ, F.IsWF ∧
      ∀ (m : ℕ) (σ : State ℕ),
        σ 0 = (m : ℤ) → (∀ x, 1 ≤ x → σ x = 0) →
        ∃ τ : State ℕ, EvalF σ F (some τ) ∧ τ 1 = (f m : ℤ) := by
  have hf' : @Nat.Primrec' 1 (fun v => f v.head) := Nat.Primrec'.prim_iff₁.mpr hf
  rcases forest_prf_complete hf' with ⟨F, hFwf, hFcomp⟩
  refine ⟨F, hFwf, fun m σ h0 hzero => ?_⟩
  let v : List.Vector ℕ 1 := m ::ᵥ List.Vector.nil
  have hv : ∀ i : Fin 1, σ i.val = (v.get i : ℤ) := by
    intro i
    fin_cases i
    simpa [v] using h0
  rcases hFcomp v σ hv hzero with ⟨τ, hF, hτ⟩
  exact ⟨τ, hF, by simpa [v] using hτ⟩

/-- Weak $\mathsf{PRF}$-soundness of `For_est` (Definition in Remark, `main.tex:1225-1227`):
every non-failing `For_est` program agrees on a designated input/output interface with a primitive
recursive function. -/
def IsWeaklyPRFSound : Prop :=
  ∀ (n : ℕ) (F : ForestTerm ℕ), F.IsWF →
    (∀ v : List.Vector ℕ n, ∀ σ : State ℕ,
      (∀ i : Fin n, σ i.val = (v.get i : ℤ)) →
      (∀ x, n ≤ x → σ x = 0) →
      ∃ τ : State ℕ, EvalF σ F (some τ) ∧ 0 ≤ τ n) →
    ∃ f : List.Vector ℕ n → ℕ, Nat.Primrec' f ∧ ForestComputes F f

end

end Papers.arxiv_2402_19012
