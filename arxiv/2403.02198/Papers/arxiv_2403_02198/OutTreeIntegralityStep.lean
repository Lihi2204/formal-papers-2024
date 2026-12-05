module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02198.OutTreeIntegralityHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrality of Bailout Minimization on Rooted Out-Trees (Theorem 11 Support)

This module proves that on every rooted out-tree (`IDMInstance.IsOutTree`), `BailoutMinimization`
in the Partial-Payment (`PP`, integer) variant coincides with `BailoutMinimization` in the
Fractional-Payment (`FP`, rational) variant:

  `bailoutMinimization_pp_iff_fp_of_isOutTree :`
  `  I.IsOutTree → ((I, b) ∈ BailoutMinimization .PP ↔ (I, b) ∈ BailoutMinimization .FP)`.

Combined with Theorem 9 (`BailoutMinimization .FP ∈ P`) in `PolyTimeAlgs.lean`, this yields
Theorem 11 (`thm:ptime out-tree`) unconditionally under standard Lean axioms.
-/

namespace Papers.arxiv_2403_02198

open Finset

/-! ## Debt Reordering, Potential, and Head-Shrinking Primitives -/

/-- Depth-weighted total debt potential for strong induction on out-trees. -/
@[expose] public def outTreePotential (depth : ℕ → ℕ) (debts : List Debt) : ℕ :=
  (debts.map fun d => d.amount * (depth d.debtor + 1)).sum

/-- Move the debt at index `k` to the head of a debt list. -/
@[expose] public def moveToFront (l : List Debt) (k : ℕ) (hk : k < l.length) : List Debt :=
  l[k] :: l.eraseIdx k

public lemma moveToFront_length (l : List Debt) (k : ℕ) (hk : k < l.length) :
    (moveToFront l k hk).length = l.length := by
  simp only [moveToFront, List.length_cons, List.length_eraseIdx, hk, ↓reduceIte]
  omega

/-- Bijection between indices of `moveToFront l k hk` and indices of `l`. -/
@[expose] public def moveToFrontEquiv (l : List Debt) (k : ℕ) (hk : k < l.length) :
    Fin (moveToFront l k hk).length ≃ Fin l.length where
  toFun i :=
    if h0 : i.1 = 0 then ⟨k, hk⟩
    else if hle : i.1 ≤ k then ⟨i.1 - 1, by omega⟩
    else ⟨i.1, by have := moveToFront_length l k hk; omega⟩
  invFun j :=
    if hjk : j.1 = k then ⟨0, by rw [moveToFront_length]; omega⟩
    else if hlt : j.1 < k then ⟨j.1 + 1, by rw [moveToFront_length]; omega⟩
    else ⟨j.1, by rw [moveToFront_length]; exact j.2⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h0 : i.1 = 0
    · simp [h0]
    · by_cases hle : i.1 ≤ k
      · have hne : i.1 - 1 ≠ k := by omega
        have hlt : i.1 - 1 < k := by omega
        simp only [h0, ↓reduceDIte, hle, hne, hlt]; omega
      · have hne : i.1 ≠ k := by omega
        have hnotlt : ¬(i.1 < k) := by omega
        simp only [h0, ↓reduceDIte, hle, hne, hnotlt]
  right_inv j := by
    ext
    dsimp only
    by_cases hjk : j.1 = k
    · simp [hjk]
    · by_cases hlt : j.1 < k
      · have hne : j.1 + 1 ≠ 0 := by omega
        have hle : j.1 + 1 ≤ k := by omega
        simp only [hjk, ↓reduceDIte, hlt, hne, hle]; omega
      · have hne : j.1 ≠ 0 := by omega
        have hnotle : ¬(j.1 ≤ k) := by omega
        simp only [hjk, ↓reduceDIte, hlt, hne, hnotle]

public lemma moveToFront_getElem_equiv (l : List Debt) (k : ℕ) (hk : k < l.length)
    (i : Fin (moveToFront l k hk).length) :
    (moveToFront l k hk)[i] = l[moveToFrontEquiv l k hk i] := by
  rcases i with ⟨idx, hidx⟩
  cases idx with
  | zero =>
    change l[k] = l[(if h : (0 : ℕ) = 0 then ⟨k, hk⟩
      else if hle : (0 : ℕ) ≤ k then ⟨0 - 1, by omega⟩ else ⟨0, by omega⟩ : Fin l.length).1]
    simp
  | succ m =>
    have hlen : (moveToFront l k hk).length = l.length := moveToFront_length l k hk
    have hm : m < (l.eraseIdx k).length := by rw [List.length_eraseIdx_of_lt hk]; omega
    change (l.eraseIdx k)[m] = l[(if h : m + 1 = 0 then ⟨k, hk⟩
      else if hle : m + 1 ≤ k then ⟨m + 1 - 1, by omega⟩ else ⟨m + 1, by omega⟩ : Fin l.length).1]
    rw [List.getElem_eraseIdx]
    by_cases hle : m + 1 ≤ k
    · have hlt : m < k := by omega
      simp [hle, hlt]
    · have hnotlt : ¬(m < k) := by omega
      simp [hle, hnotlt]

/-- General invariance of `HasCleanPerfect` under any reindexing of `debts`. -/
public lemma hasCleanPerfect_of_debtEquiv {I₁ I₂ : IDMInstance}
    (hnum : I₁.numNodes = I₂.numNodes) (hinit : I₁.initAssets = I₂.initAssets)
    (e : Fin I₁.debts.length ≃ Fin I₂.debts.length)
    (hget : ∀ i : Fin I₁.debts.length, I₁.debts[i] = I₂.debts[e i])
    (variant : PaymentVariant) (b : ℕ) :
    HasCleanPerfect I₁ variant b → HasCleanPerfect I₂ variant b := by
  rintro ⟨B, σ, hB, hcl⟩
  let σ' : Schedule := fun idx t =>
    if h : idx < I₂.debts.length then σ (e.symm ⟨idx, h⟩).1 t else 0
  have hB' : I₂.IsValidBailout variant b B := by
    cases variant <;> simpa [IDMInstance.IsValidBailout_eq, hnum] using hB
  have hcl' : IsCleanPerfect I₂ variant B σ' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j t
      have hj := hcl.1 (e.symm j) t
      have hdj : I₁.debts[e.symm j] = I₂.debts[j] := by simpa using hget (e.symm j)
      dsimp only [σ']; simp only [j.2, ↓reduceDIte]
      cases variant with
      | AoN => simpa [hdj] using hj
      | PP => exact hj
      | FP => exact hj
    · intro j t hout
      have hdj : I₁.debts[e.symm j] = I₂.debts[j] := by simpa using hget (e.symm j)
      dsimp only [σ']; simp only [j.2, ↓reduceDIte]
      exact hcl.2.1 (e.symm j) t (by rwa [hdj])
    · intro j
      have hdj : I₁.debts[e.symm j] = I₂.debts[j] := by simpa using hget (e.symm j)
      have htot := hcl.2.2.1 (e.symm j)
      rw [hdj] at htot
      rw [← htot]
      refine Finset.sum_congr rfl fun τ _ => ?_
      dsimp only [σ']; simp only [j.2, ↓reduceDIte]
    · intro v hv t
      have hv1 : v < I₁.numNodes := hnum ▸ hv
      have hc := hcl.2.2.2 v hv1 t
      rw [cashWithBailout_eq_cum] at hc ⊢
      have hin : (∑ j : Fin I₂.debts.length,
          if I₂.debts[j].creditor = v then IDMInstance.paidBy σ' j.1 t else 0) =
          ∑ i : Fin I₁.debts.length,
            if I₁.debts[i].creditor = v then IDMInstance.paidBy σ i.1 t else 0 := by
        symm
        refine Fintype.sum_equiv e _ _ fun i => ?_
        rw [hget i]
        split_ifs
        · refine Finset.sum_congr rfl fun τ _ => ?_
          dsimp only [σ']; simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
        · rfl
      have hout : (∑ j : Fin I₂.debts.length,
          if I₂.debts[j].debtor = v then IDMInstance.paidBy σ' j.1 t else 0) =
          ∑ i : Fin I₁.debts.length,
            if I₁.debts[i].debtor = v then IDMInstance.paidBy σ i.1 t else 0 := by
        symm
        refine Fintype.sum_equiv e _ _ fun i => ?_
        rw [hget i]
        split_ifs
        · refine Finset.sum_congr rfl fun τ _ => ?_
          dsimp only [σ']; simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
        · rfl
      have hi : I₂.initAsset v = I₁.initAsset v := by simp [IDMInstance.initAsset_eq, hinit]
      rw [hi, hin, hout]
      exact hc
  exact ⟨B, σ', hB', hcl'⟩

public lemma outTreePotential_of_equiv {depth : ℕ → ℕ} {l₁ l₂ : List Debt}
    (e : Fin l₁.length ≃ Fin l₂.length) (hget : ∀ i : Fin l₁.length, l₁[i] = l₂[e i]) :
    outTreePotential depth l₁ = outTreePotential depth l₂ := by
  have hsum : ∀ l : List Debt,
      outTreePotential depth l = ∑ i : Fin l.length, l[i].amount * (depth l[i].debtor + 1) := by
    intro l
    induction l with
    | nil => simp [outTreePotential]
    | cons d ds ih =>
      simp only [outTreePotential, List.map_cons, List.sum_cons, List.length_cons,
        Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ]
      simp only [Fin.getElem_fin] at ih
      rw [← ih]; rfl
  rw [hsum l₁, hsum l₂]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [hget i]

/-- Set the initial asset of bank `v` to `a` (preserving all other banks `< n`). -/
@[expose] public def setInitAssets (l : List ℕ) (n v a : ℕ) : List ℕ :=
  (List.range n).map fun w => if w = v then a else l.getD w 0

public theorem outTreePotential_eq (depth : ℕ → ℕ) (debts : List Debt) :
    outTreePotential depth debts =
      (debts.map fun d => d.amount * (depth d.debtor + 1)).sum := rfl

public theorem setInitAssets_eq (l : List ℕ) (n v a : ℕ) :
    setInitAssets l n v a =
      (List.range n).map fun w => if w = v then a else l.getD w 0 := rfl

public lemma getD_setInitAssets (l : List ℕ) (n v a w : ℕ) (hw : w < n) :
    (setInitAssets l n v a).getD w 0 = if w = v then a else l.getD w 0 := by
  simp [setInitAssets, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]

/-- Shrink the head debt `d` of `d :: ds` by `c` (deleting it if `d.amount = c`). -/
@[expose] public def shrinkHead (d : Debt) (ds : List Debt) (c : ℕ) : List Debt :=
  if d.amount = c then ds
  else ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ :: ds

public lemma outTreePotential_shrinkHead (depth : ℕ → ℕ) (d : Debt) (ds : List Debt)
    {c : ℕ} (hcle : c ≤ d.amount) :
    outTreePotential depth (shrinkHead d ds c) + c * (depth d.debtor + 1) =
      outTreePotential depth (d :: ds) := by
  unfold shrinkHead outTreePotential
  split_ifs with heq
  · simp only [List.map_cons, List.sum_cons, heq]; ring
  · simp only [List.map_cons, List.sum_cons]
    have hsub : (d.amount - c) * (depth d.debtor + 1) + c * (depth d.debtor + 1) =
        d.amount * (depth d.debtor + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hcle]
    omega

public lemma mem_shrinkHead {d : Debt} {ds : List Debt} {c : ℕ} {x : Debt}
    (hx : x ∈ shrinkHead d ds c) :
    x ∈ ds ∨ (d.amount ≠ c ∧ x = ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩) := by
  unfold shrinkHead at hx
  split_ifs at hx with heq
  · exact Or.inl hx
  · rcases List.mem_cons.mp hx with rfl | hds
    · exact Or.inr ⟨heq, rfl⟩
    · exact Or.inl hds

/-- Lift a schedule on `d :: ds` (subtracting `δ` from head debt `0`) to `shrinkHead d ds c`. -/
@[expose] public def shrinkSchedule (d : Debt) (c : ℕ) (σ : Schedule) (δ : ℕ → ℚ) : Schedule :=
  if d.amount = c then fun e t => σ (e + 1) t
  else fun e t => if e = 0 then σ 0 t - δ t else σ e t

/-- Unlift a schedule on `shrinkHead d ds c` back to `d :: ds` (adding `δ` onto head debt `0`). -/
@[expose] public def unshrinkSchedule (d : Debt) (c : ℕ) (σ' : Schedule) (δ : ℕ → ℚ) : Schedule :=
  if d.amount = c then fun e t => if e = 0 then δ t else σ' (e - 1) t
  else fun e t => if e = 0 then σ' 0 t + δ t else σ' e t

private lemma sum_fin_list_congr {l₁ l₂ : List Debt} (h : l₁ = l₂) (f : Debt → ℕ → ℚ) :
    (∑ e : Fin l₁.length, f l₁[e] e.1) = ∑ e : Fin l₂.length, f l₂[e] e.1 := by
  subst h; rfl

public lemma sum_shrinkHead_paidBy (d : Debt) (ds : List Debt) (c : ℕ) (σ : Schedule)
    (δ : ℕ → ℚ) (P : Debt → Prop) [DecidablePred P]
    (hP : P ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ ↔ P d)
    (hfull : d.amount = c → ∀ τ, δ τ = σ 0 τ) (t : ℕ) :
    (∑ e : Fin (shrinkHead d ds c).length,
      if P (shrinkHead d ds c)[e] then
        IDMInstance.paidBy (shrinkSchedule d c σ δ) e.1 t else 0) +
      (if P d then ∑ τ ∈ Finset.Icc 1 t, δ τ else 0) =
    ∑ e : Fin (d :: ds).length,
      if P (d :: ds)[e] then IDMInstance.paidBy σ e.1 t else 0 := by
  by_cases heq : d.amount = c
  · have hsh : shrinkHead d ds c = ds := by simp [shrinkHead, heq]
    have hsc : shrinkSchedule d c σ δ = fun e t => σ (e + 1) t := by simp [shrinkSchedule, heq]
    rw [sum_fin_list_congr hsh (fun x i =>
      if P x then IDMInstance.paidBy (shrinkSchedule d c σ δ) i t else 0), hsc]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have hδ : ∑ τ ∈ Finset.Icc 1 t, δ τ = IDMInstance.paidBy σ 0 t :=
      Finset.sum_congr rfl fun τ _ => hfull heq τ
    have hshift : ∀ i : Fin ds.length,
        IDMInstance.paidBy (fun e t => σ (e + 1) t) i.1 t = IDMInstance.paidBy σ (i.1 + 1) t :=
      fun _ => rfl
    simp_rw [hshift]
    by_cases hPd : P d
    · simp only [hPd, ↓reduceIte, hδ]; ring
    · simp only [hPd, ↓reduceIte, add_zero, zero_add]
  · have hsh : shrinkHead d ds c =
        ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ :: ds := by simp [shrinkHead, heq]
    have hsc : shrinkSchedule d c σ δ = fun e t => if e = 0 then σ 0 t - δ t else σ e t := by
      simp [shrinkSchedule, heq]
    rw [sum_fin_list_congr hsh (fun x i =>
      if P x then IDMInstance.paidBy (shrinkSchedule d c σ δ) i t else 0), hsc]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have hrest : ∀ i : Fin ds.length,
        IDMInstance.paidBy (fun e t => if e = 0 then σ 0 t - δ t else σ e t) (i.1 + 1) t =
          IDMInstance.paidBy σ (i.1 + 1) t := by
      intro i; dsimp only [IDMInstance.paidBy_eq]; simp
    have h0 : IDMInstance.paidBy (fun e t => if e = 0 then σ 0 t - δ t else σ e t) 0 t =
        IDMInstance.paidBy σ 0 t - ∑ τ ∈ Finset.Icc 1 t, δ τ := by
      dsimp only [IDMInstance.paidBy_eq]; simp [Finset.sum_sub_distrib]
    simp_rw [hrest, h0]
    by_cases hPd : P d
    · have hPd' : P ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ := hP.mpr hPd
      simp only [hPd, hPd', ↓reduceIte]; ring
    · have hPd' : ¬P ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ :=
        fun h => hPd (hP.mp h)
      simp only [hPd, hPd', ↓reduceIte, add_zero, zero_add]

public lemma sum_unshrinkHead_paidBy (d : Debt) (ds : List Debt) (c : ℕ) (σ' : Schedule)
    (δ : ℕ → ℚ) (P : Debt → Prop) [DecidablePred P]
    (hP : P ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ ↔ P d) (t : ℕ) :
    (∑ e : Fin (d :: ds).length,
      if P (d :: ds)[e] then
        IDMInstance.paidBy (unshrinkSchedule d c σ' δ) e.1 t else 0) =
    (∑ e : Fin (shrinkHead d ds c).length,
      if P (shrinkHead d ds c)[e] then IDMInstance.paidBy σ' e.1 t else 0) +
      (if P d then ∑ τ ∈ Finset.Icc 1 t, δ τ else 0) := by
  by_cases heq : d.amount = c
  · have hsh : shrinkHead d ds c = ds := by simp [shrinkHead, heq]
    have hsc : unshrinkSchedule d c σ' δ = fun e t => if e = 0 then δ t else σ' (e - 1) t := by
      simp [unshrinkSchedule, heq]
    rw [sum_fin_list_congr hsh (fun x i => if P x then IDMInstance.paidBy σ' i t else 0), hsc]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have h0 : IDMInstance.paidBy (fun e t => if e = 0 then δ t else σ' (e - 1) t) 0 t =
        ∑ τ ∈ Finset.Icc 1 t, δ τ := by dsimp only [IDMInstance.paidBy_eq]; simp
    have hrest : ∀ i : Fin ds.length,
        IDMInstance.paidBy (fun e t => if e = 0 then δ t else σ' (e - 1) t) (i.1 + 1) t =
          IDMInstance.paidBy σ' i.1 t := by
      intro i; dsimp only [IDMInstance.paidBy_eq]; simp
    simp_rw [h0, hrest]
    by_cases hPd : P d
    · simp only [hPd, ↓reduceIte]; ring
    · simp only [hPd, ↓reduceIte, add_zero, zero_add]
  · have hsh : shrinkHead d ds c =
        ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ :: ds := by simp [shrinkHead, heq]
    have hsc : unshrinkSchedule d c σ' δ = fun e t => if e = 0 then σ' 0 t + δ t else σ' e t := by
      simp [unshrinkSchedule, heq]
    rw [sum_fin_list_congr hsh (fun x i => if P x then IDMInstance.paidBy σ' i t else 0), hsc]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have h0 : IDMInstance.paidBy (fun e t => if e = 0 then σ' 0 t + δ t else σ' e t) 0 t =
        IDMInstance.paidBy σ' 0 t + ∑ τ ∈ Finset.Icc 1 t, δ τ := by
      dsimp only [IDMInstance.paidBy_eq]; simp [Finset.sum_add_distrib]
    have hrest : ∀ i : Fin ds.length,
        IDMInstance.paidBy (fun e t => if e = 0 then σ' 0 t + δ t else σ' e t) (i.1 + 1) t =
          IDMInstance.paidBy σ' (i.1 + 1) t := by
      intro i; dsimp only [IDMInstance.paidBy_eq]; simp
    simp_rw [h0, hrest]
    by_cases hPd : P d
    · have hPd' : P ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ := hP.mpr hPd
      simp only [hPd, hPd', ↓reduceIte]; ring
    · have hPd' : ¬P ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ :=
        fun h => hPd (hP.mp h)
      simp only [hPd, hPd', ↓reduceIte, add_zero, zero_add]

/-- Basic non-negativity, support, and total-paid properties of `shrinkSchedule` for `.FP`. -/
public lemma shrinkSchedule_basic {d : Debt} {ds : List Debt} {c : ℕ} (hcle : c ≤ d.amount)
    {σ : Schedule} {δ : ℕ → ℚ}
    (hnn : ∀ e : Fin (d :: ds).length, ∀ t, 0 ≤ σ e.1 t)
    (hsupp : ∀ e : Fin (d :: ds).length, ∀ t,
      (t < (d :: ds)[e].start ∨ (d :: ds)[e].deadline < t) → σ e.1 t = 0)
    (htot : ∀ e : Fin (d :: ds).length,
      ∑ τ ∈ Finset.Icc (d :: ds)[e].start (d :: ds)[e].deadline, σ e.1 τ =
        ((d :: ds)[e].amount : ℚ))
    (hδ_le : ∀ t, δ t ≤ σ 0 t)
    (hδ_supp : ∀ t, (t < d.start ∨ d.deadline < t) → δ t = 0)
    (hδ_tot : ∑ τ ∈ Finset.Icc d.start d.deadline, δ τ = (c : ℚ)) :
    (∀ e : Fin (shrinkHead d ds c).length, ∀ t, 0 ≤ shrinkSchedule d c σ δ e.1 t) ∧
    (∀ e : Fin (shrinkHead d ds c).length, ∀ t,
      (t < (shrinkHead d ds c)[e].start ∨ (shrinkHead d ds c)[e].deadline < t) →
        shrinkSchedule d c σ δ e.1 t = 0) ∧
    (∀ e : Fin (shrinkHead d ds c).length,
      ∑ τ ∈ Finset.Icc (shrinkHead d ds c)[e].start (shrinkHead d ds c)[e].deadline,
        shrinkSchedule d c σ δ e.1 τ = ((shrinkHead d ds c)[e].amount : ℚ)) := by
  by_cases heq : d.amount = c
  · have hsh : shrinkHead d ds c = ds := by simp [shrinkHead, heq]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨idx, hidx⟩ t
      rw [hsh] at hidx
      simp only [shrinkSchedule, heq, ↓reduceIte]
      exact hnn ⟨idx + 1, by simp; omega⟩ t
    · rintro ⟨idx, hidx⟩ t hout
      simp only [Fin.getElem_fin, hsh] at hidx hout
      simp only [shrinkSchedule, heq, ↓reduceIte]
      exact hsupp ⟨idx + 1, by simp; omega⟩ t (by simpa using hout)
    · rintro ⟨idx, hidx⟩
      simp only [Fin.getElem_fin, hsh] at hidx ⊢
      simp only [shrinkSchedule, heq, ↓reduceIte]
      simpa using htot ⟨idx + 1, by simp; omega⟩
  · have hsh : shrinkHead d ds c =
        ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ :: ds := by
      simp [shrinkHead, heq]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨idx, hidx⟩ t
      rw [hsh] at hidx
      simp only [shrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero => simp only [↓reduceIte]; linarith [hδ_le t]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact hnn ⟨m + 1, by simpa using hidx⟩ t
    · rintro ⟨idx, hidx⟩ t hout
      simp only [Fin.getElem_fin, hsh] at hidx hout
      simp only [shrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero =>
        simp only [↓reduceIte]
        simp only [List.getElem_cons_zero] at hout
        rw [hsupp ⟨0, by simp⟩ t (by simpa using hout), hδ_supp t hout, sub_zero]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        simp only [List.getElem_cons_succ] at hout
        exact hsupp ⟨m + 1, by simpa using hidx⟩ t (by simpa using hout)
    · rintro ⟨idx, hidx⟩
      simp only [Fin.getElem_fin, hsh] at hidx ⊢
      simp only [shrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, ↓reduceIte, Finset.sum_sub_distrib]
        have h0 : ∑ τ ∈ Finset.Icc d.start d.deadline, σ 0 τ = (d.amount : ℚ) := by
          simpa using htot ⟨0, by simp⟩
        rw [h0, hδ_tot, Nat.cast_sub hcle]
      | succ m =>
        simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        simpa using htot ⟨m + 1, by simpa using hidx⟩

/-- Basic `.PP` integrality, support, and total-paid properties of `unshrinkSchedule`. -/
public lemma unshrinkSchedule_basic_pp {d : Debt} {ds : List Debt} {c : ℕ} (hcle : c ≤ d.amount)
    {σ' : Schedule} {δ : ℕ → ℚ}
    (hpp : ∀ e : Fin (shrinkHead d ds c).length, ∀ t, ∃ n : ℕ, σ' e.1 t = (n : ℚ))
    (hsupp : ∀ e : Fin (shrinkHead d ds c).length, ∀ t,
      (t < (shrinkHead d ds c)[e].start ∨ (shrinkHead d ds c)[e].deadline < t) → σ' e.1 t = 0)
    (htot : ∀ e : Fin (shrinkHead d ds c).length,
      ∑ τ ∈ Finset.Icc (shrinkHead d ds c)[e].start (shrinkHead d ds c)[e].deadline,
        σ' e.1 τ = ((shrinkHead d ds c)[e].amount : ℚ))
    (hδ_pp : ∀ t, ∃ n : ℕ, δ t = (n : ℚ))
    (hδ_supp : ∀ t, (t < d.start ∨ d.deadline < t) → δ t = 0)
    (hδ_tot : ∑ τ ∈ Finset.Icc d.start d.deadline, δ τ = (c : ℚ)) :
    (∀ e : Fin (d :: ds).length, ∀ t, ∃ n : ℕ, unshrinkSchedule d c σ' δ e.1 t = (n : ℚ)) ∧
    (∀ e : Fin (d :: ds).length, ∀ t,
      (t < (d :: ds)[e].start ∨ (d :: ds)[e].deadline < t) →
        unshrinkSchedule d c σ' δ e.1 t = 0) ∧
    (∀ e : Fin (d :: ds).length,
      ∑ τ ∈ Finset.Icc (d :: ds)[e].start (d :: ds)[e].deadline,
        unshrinkSchedule d c σ' δ e.1 τ = ((d :: ds)[e].amount : ℚ)) := by
  by_cases heq : d.amount = c
  · have hsh : shrinkHead d ds c = ds := by simp [shrinkHead, heq]
    have hlen : (shrinkHead d ds c).length = ds.length := by rw [hsh]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨idx, hidx⟩ t
      simp only [unshrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero => simp only [↓reduceIte]; exact hδ_pp t
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact hpp ⟨m, by rw [hlen]; simpa using hidx⟩ t
    · rintro ⟨idx, hidx⟩ t hout
      simp only [Fin.getElem_fin] at hout
      simp only [unshrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hout
        simp only [↓reduceIte]; exact hδ_supp t hout
      | succ m =>
        simp only [List.getElem_cons_succ] at hout
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hm : m < (shrinkHead d ds c).length := by rw [hlen]; simpa using hidx
        have h0 := hsupp ⟨m, hm⟩ t
        simp only [Fin.getElem_fin, hsh] at h0
        exact h0 hout
    · rintro ⟨idx, hidx⟩
      simp only [Fin.getElem_fin, unshrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero => simp only [List.getElem_cons_zero, ↓reduceIte, heq]; exact hδ_tot
      | succ m =>
        simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hm : m < (shrinkHead d ds c).length := by rw [hlen]; simpa using hidx
        have h0 := htot ⟨m, hm⟩
        simp only [Fin.getElem_fin, hsh] at h0
        exact h0
  · have hsh : shrinkHead d ds c =
        ⟨d.debtor, d.creditor, d.amount - c, d.start, d.deadline⟩ :: ds := by
      simp [shrinkHead, heq]
    have hlen : (shrinkHead d ds c).length = (d :: ds).length := by simp [hsh]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨idx, hidx⟩ t
      simp only [unshrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero =>
        simp only [↓reduceIte]
        obtain ⟨n1, hn1⟩ := hpp ⟨0, by rw [hlen]; simp⟩ t
        obtain ⟨n2, hn2⟩ := hδ_pp t
        exact ⟨n1 + n2, by push_cast; rw [hn1, hn2]⟩
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact hpp ⟨m + 1, by rw [hlen]; exact hidx⟩ t
    · rintro ⟨idx, hidx⟩ t hout
      simp only [Fin.getElem_fin] at hout
      simp only [unshrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hout
        simp only [↓reduceIte]
        have h0 := hsupp ⟨0, by rw [hlen]; simp⟩ t
        simp only [Fin.getElem_fin, hsh, List.getElem_cons_zero] at h0
        rw [h0 hout, hδ_supp t hout, add_zero]
      | succ m =>
        simp only [List.getElem_cons_succ] at hout
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have h0 := hsupp ⟨m + 1, by rw [hlen]; exact hidx⟩ t
        simp only [Fin.getElem_fin, hsh, List.getElem_cons_succ] at h0
        exact h0 hout
    · rintro ⟨idx, hidx⟩
      simp only [Fin.getElem_fin, unshrinkSchedule, heq, ↓reduceIte]
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, ↓reduceIte, Finset.sum_add_distrib]
        have h0 := htot ⟨0, by rw [hlen]; simp⟩
        simp only [Fin.getElem_fin, hsh, List.getElem_cons_zero] at h0
        rw [h0, hδ_tot, Nat.cast_sub hcle]; ring
      | succ m =>
        simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        have h0 := htot ⟨m + 1, by rw [hlen]; exact hidx⟩
        simp only [Fin.getElem_fin, hsh, List.getElem_cons_succ] at h0
        exact h0

/-! ## Base Case: Every Debt Leaves the Root -/

public lemma outTree_base_case {I : IDMInstance} (hI : I.IsWellFormed)
    {root : ℕ} (hroot : root < I.numNodes)
    (hnoin : ∀ d ∈ I.debts, d.creditor ≠ root)
    (hall : ∀ d ∈ I.debts, d.debtor = root)
    {b : ℕ} (hfp : HasCleanPerfect I .FP b) :
    HasCleanPerfect I .PP b := by
  rcases hfp with ⟨B, σ, hB, hcl⟩
  let tot : ℕ := (I.debts.map (·.amount)).sum
  have htot_sum : (tot : ℚ) = ∑ e : Fin I.debts.length, (I.debts[e].amount : ℚ) := by
    dsimp only [tot]
    have : ∀ l : List Debt,
        (((l.map (·.amount)).sum : ℕ) : ℚ) = ∑ e : Fin l.length, (l[e].amount : ℚ) := by
      intro l
      induction l with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
          Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ, ih]
    exact this I.debts
  have htot_le : tot ≤ I.initAsset root + b := by
    have hc := hcl.2.2.2 root hroot I.lifetime
    rw [cashWithBailout_eq_cum] at hc
    have hin0 : (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = root then IDMInstance.paidBy σ e.1 I.lifetime else 0) = 0 :=
      Finset.sum_eq_zero fun e _ => by
        have hne := hnoin I.debts[e] (List.getElem_mem e.2)
        simp only [hne, ↓reduceIte]
    have hout_eq : (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = root then IDMInstance.paidBy σ e.1 I.lifetime else 0) =
          (tot : ℚ) := by
      rw [htot_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hd := hall I.debts[e] (List.getElem_mem e.2)
      simp only [hd, ↓reduceIte]
      exact paidBy_eq_amount_of_ge hI hcl e (I.le_lifetime_of_mem (List.getElem_mem e.2))
    have hB_le : B root ≤ (b : ℚ) :=
      (Finset.single_le_sum (fun w hw => hB.1 w (Finset.mem_range.mp hw))
        (Finset.mem_range.mpr hroot)).trans hB.2
    have hq : (tot : ℚ) ≤ (I.initAsset root : ℚ) + (b : ℚ) := by linarith
    exact_mod_cast hq
  let B' : ℕ → ℚ := fun w => if w = root then ((tot - I.initAsset root : ℕ) : ℚ) else 0
  let σ' : Schedule := fun e t =>
    if h : e < I.debts.length then
      if t = I.debts[e].deadline then (I.debts[e].amount : ℚ) else 0
    else 0
  have hB'_valid : I.IsValidBailout .PP b B' := by
    refine ⟨fun w _ => ?_, ?_⟩
    · dsimp only [B']; split_ifs
      · exact ⟨tot - I.initAsset root, rfl⟩
      · exact ⟨0, by simp⟩
    · have hsum : ∑ w ∈ Finset.range I.numNodes, B' w = ((tot - I.initAsset root : ℕ) : ℚ) := by
        dsimp only [B']
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr hroot]
      rw [hsum]
      exact_mod_cast (show tot - I.initAsset root ≤ b by omega)
  have hcl' : IsCleanPerfect I .PP B' σ' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e t
      dsimp only [σ']; simp only [e.2, ↓reduceDIte]
      split_ifs
      · exact ⟨I.debts[e.1].amount, rfl⟩
      · exact ⟨0, by simp⟩
    · intro e t hout
      dsimp only [σ']; simp only [e.2, ↓reduceDIte]
      have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
      have hne : t ≠ I.debts[e.1].deadline := by simp only [Fin.getElem_fin] at hd hout; omega
      simp only [hne, ↓reduceIte]
    · intro e
      have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
      have hmem : I.debts[e].deadline ∈ Finset.Icc I.debts[e].start I.debts[e].deadline :=
        Finset.mem_Icc.mpr ⟨hd.2.2.2.2, le_rfl⟩
      have hterm : ∀ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline,
          σ' e.1 τ = if τ = I.debts[e].deadline then (I.debts[e].amount : ℚ) else 0 := by
        intro τ _; dsimp only [σ']; simp only [e.2, ↓reduceDIte]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hmem, ↓reduceIte]
    · intro w hw t
      rw [cashWithBailout_eq_cum]
      have hpaid_le : ∀ e : Fin I.debts.length,
          0 ≤ IDMInstance.paidBy σ' e.1 t ∧
            IDMInstance.paidBy σ' e.1 t ≤ (I.debts[e].amount : ℚ) := by
        intro e
        have hterm : ∀ τ ∈ Finset.Icc 1 t,
            σ' e.1 τ = if τ = I.debts[e].deadline then (I.debts[e].amount : ℚ) else 0 := by
          intro τ _; dsimp only [σ']; simp only [e.2, ↓reduceDIte]; rfl
        dsimp only [IDMInstance.paidBy_eq]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs <;> [exact ⟨Nat.cast_nonneg _, le_rfl⟩; exact ⟨le_rfl, Nat.cast_nonneg _⟩]
      by_cases hwr : w = root
      · subst hwr
        have hout_le : (∑ e : Fin I.debts.length,
            if I.debts[e].debtor = w then IDMInstance.paidBy σ' e.1 t else 0) ≤ (tot : ℚ) := by
          rw [htot_sum]
          refine Finset.sum_le_sum fun e _ => ?_
          split_ifs
          · exact (hpaid_le e).2
          · exact Nat.cast_nonneg _
        have hin_nn : 0 ≤ ∑ e : Fin I.debts.length,
            if I.debts[e].creditor = w then IDMInstance.paidBy σ' e.1 t else 0 :=
          Finset.sum_nonneg fun e _ => by split_ifs <;> [exact (hpaid_le e).1; exact le_rfl]
        have hBw : (I.initAsset w : ℚ) + B' w ≥ (tot : ℚ) := by
          dsimp only [B']; simp only [↓reduceIte]
          have : tot ≤ I.initAsset w + (tot - I.initAsset w) := by omega
          exact_mod_cast this
        linarith
      · have hout0 : (∑ e : Fin I.debts.length,
            if I.debts[e].debtor = w then IDMInstance.paidBy σ' e.1 t else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            have hd := hall I.debts[e] (List.getElem_mem e.2)
            have hne : I.debts[e].debtor ≠ w := by omega
            simp only [hne, ↓reduceIte]
        have hin_nn : 0 ≤ ∑ e : Fin I.debts.length,
            if I.debts[e].creditor = w then IDMInstance.paidBy σ' e.1 t else 0 :=
          Finset.sum_nonneg fun e _ => by split_ifs <;> [exact (hpaid_le e).1; exact le_rfl]
        have hBnn : 0 ≤ B' w := by dsimp only [B']; simp [hwr]
        have hInn : (0 : ℚ) ≤ (I.initAsset w : ℚ) := Nat.cast_nonneg _
        linarith
  exact ⟨B', σ', hB'_valid, hcl'⟩

/-! ## Step 3a: Swapping Incoming Payments on `u → v` to Saturate `d_u` by `t_new` -/

private def swapIncomingSchedule (I : IDMInstance) (v t' : ℕ)
    (gap α γ otherAt : ℚ) (σ₀ : Schedule) : Schedule := fun e τ =>
  if h : e < I.debts.length then
    if e = 1 then
      if τ = t' then σ₀ 1 t' + gap
      else if t' < τ then (1 - α) * σ₀ 1 τ
      else 0
    else if I.debts[e].creditor = v then
      if τ = t' then (1 - γ) * σ₀ e t'
      else if t' < τ then σ₀ e τ + (σ₀ e t' / otherAt) * (α * σ₀ 1 τ)
      else 0
    else σ₀ e τ
  else 0

private lemma swapIncomingSchedule_other {I : IDMInstance} {v t' : ℕ}
    {gap α γ otherAt : ℚ} {σ₀ : Schedule}
    (h1lt : 1 < I.debts.length) (h1cred : I.debts[1].creditor = v)
    (e : Fin I.debts.length) (τ : ℕ) (hnc : I.debts[e].creditor ≠ v) :
    swapIncomingSchedule I v t' gap α γ otherAt σ₀ e.1 τ = σ₀ e.1 τ := by
  have hnc' : I.debts[e.1].creditor ≠ v := hnc
  have hne1 : e.1 ≠ 1 := fun h => by
    have : I.debts[e.1].creditor = v := by simp [h, h1cred]
    exact hnc' this
  dsimp only [swapIncomingSchedule]
  simp only [e.2, ↓reduceDIte, hne1, hnc', ↓reduceIte]

private lemma swapIncomingSchedule_sum_in {I : IDMInstance} {v t' : ℕ}
    {gap α γ otherAt : ℚ} {σ₀ : Schedule}
    (h1lt : 1 < I.debts.length) (h1cred : I.debts[1].creditor = v)
    (hotherAt_def : otherAt = ∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₀ e.1 t' else 0)
    (hotherAt_pos : 0 < otherAt) (hγ_eq : γ = gap / otherAt)
    (hσ₀_zero_lt : ∀ e : Fin I.debts.length, I.debts[e].creditor = v →
      ∀ τ < t', σ₀ e.1 τ = 0) (τ : ℕ) :
    (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then
        swapIncomingSchedule I v t' gap α γ otherAt σ₀ e.1 τ
      else 0) =
    ∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v then σ₀ e.1 τ else 0 := by
  let e1 : Fin I.debts.length := ⟨1, h1lt⟩
  let σ₁ := swapIncomingSchedule I v t' gap α γ otherAt σ₀
  have hsplit_e1 : ∀ f : Fin I.debts.length → ℚ,
      (∑ e : Fin I.debts.length, if I.debts[e].creditor = v then f e else 0) =
      f e1 + ∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v ∧ e.1 ≠ 1 then f e else 0 := by
    intro f
    have hmem : e1 ∈ Finset.univ := Finset.mem_univ e1
    rw [← Finset.add_sum_erase _ _ hmem]
    have hc1 : I.debts[e1].creditor = v := h1cred
    simp only [hc1, ↓reduceIte]
    congr 1
    rw [← Finset.add_sum_erase _ _ hmem]
    have hnotne : ¬(I.debts[e1].creditor = v ∧ e1.1 ≠ 1) := by simp [e1]
    simp only [hnotne, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : e.1 ≠ 1 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
    simp [hne]
  change (∑ e : Fin I.debts.length, if I.debts[e].creditor = v then σ₁ e.1 τ else 0) = _
  rw [hsplit_e1 (fun e => σ₁ e.1 τ), hsplit_e1 (fun e => σ₀ e.1 τ)]
  rcases lt_trichotomy τ t' with hlt | rfl | hgt
  · have h1 : σ₁ e1.1 τ = 0 := by
      dsimp only [σ₁, swapIncomingSchedule, e1]
      simp only [h1lt, ↓reduceDIte, ↓reduceIte, hlt.ne, not_lt.mpr hlt.le]
    have h10 : σ₀ e1.1 τ = 0 := hσ₀_zero_lt e1 h1cred τ hlt
    have hrest : ∀ e : Fin I.debts.length, I.debts[e].creditor = v → e.1 ≠ 1 →
        σ₁ e.1 τ = 0 ∧ σ₀ e.1 τ = 0 := by
      intro e hc hne
      have hc' : I.debts[e.1].creditor = v := hc
      refine ⟨?_, hσ₀_zero_lt e hc τ hlt⟩
      dsimp only [σ₁, swapIncomingSchedule]
      simp only [e.2, ↓reduceDIte, hne, hc', hlt.ne, not_lt.mpr hlt.le, ↓reduceIte]
    rw [h1, h10]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [(hrest e h.1 h.2).1, (hrest e h.1 h.2).2]
    · rfl
  · have h1 : σ₁ e1.1 τ = σ₀ 1 τ + gap := by
      dsimp only [σ₁, swapIncomingSchedule, e1]; simp only [h1lt, ↓reduceDIte, ↓reduceIte]
    have hrest : (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₁ e.1 τ else 0) =
        (1 - γ) * otherAt := by
      rw [hotherAt_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · have hc' : I.debts[e.1].creditor = v := h.1
        dsimp only [σ₁, swapIncomingSchedule]
        simp only [e.2, ↓reduceDIte, h.2, hc', ↓reduceIte]
      · ring
    rw [h1, hrest, ← hotherAt_def]
    have hγ_mul : γ * otherAt = gap := by rw [hγ_eq]; exact div_mul_cancel₀ _ hotherAt_pos.ne'
    dsimp only [e1]
    linarith
  · have hne_t : τ ≠ t' := hgt.ne'
    have h1 : σ₁ e1.1 τ = (1 - α) * σ₀ 1 τ := by
      dsimp only [σ₁, swapIncomingSchedule, e1]
      simp only [h1lt, ↓reduceDIte, hne_t, hgt, ↓reduceIte]
    have hrest : (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₁ e.1 τ else 0) =
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₀ e.1 τ else 0) +
        α * σ₀ 1 τ := by
      have hterm : ∀ e : Fin I.debts.length,
          (if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₁ e.1 τ else 0) =
          (if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₀ e.1 τ else 0) +
          (if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₀ e.1 t' else 0) *
            (α * σ₀ 1 τ / otherAt) := by
        intro e
        split_ifs with h
        · have hc' : I.debts[e.1].creditor = v := h.1
          dsimp only [σ₁, swapIncomingSchedule]
          simp only [e.2, ↓reduceDIte, h.2, hc', hne_t, hgt, ↓reduceIte]
          ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hotherAt_def]
      have hmul : otherAt * (α * σ₀ 1 τ / otherAt) = α * σ₀ 1 τ := by
        field_simp [hotherAt_pos.ne']
      rw [hmul]
    rw [h1, hrest]; dsimp only [e1]; ring

private lemma swapIncomingSchedule_tot {I : IDMInstance} (hI : I.IsWellFormed)
    {d_u : Debt} {v t' : ℕ} {gap α γ otherAt rem₁ : ℚ} {B : ℕ → ℚ} {σ₀ : Schedule}
    (h1lt : 1 < I.debts.length) (he1 : I.debts[1] = d_u)
    (hdu_cred : d_u.creditor = v) (hdu_st : d_u.start ≤ t') (hdl_lt : t' < d_u.deadline)
    (hdu_min : ∀ d ∈ I.debts, d.creditor = v → d.start ≤ t' → d_u.deadline ≤ d.deadline)
    (hσ₀_cl : IsCleanPerfect I .FP B σ₀)
    (hσ₀_zero_lt : ∀ e : Fin I.debts.length, I.debts[e].creditor = v →
      ∀ τ < t', σ₀ e.1 τ = 0)
    (hrem₁_def : rem₁ = ∑ τ ∈ Finset.Icc (t' + 1) d_u.deadline, σ₀ 1 τ)
    (hrem₁_eq : σ₀ 1 t' + rem₁ = (d_u.amount : ℚ))
    (hrem₁_pos : 0 < rem₁) (hα_eq : α = gap / rem₁) (hγ_eq : γ = gap / otherAt)
    (e : Fin I.debts.length) :
    ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline,
      swapIncomingSchedule I v t' gap α γ otherAt σ₀ e.1 τ = (I.debts[e].amount : ℚ) := by
  let e1 : Fin I.debts.length := ⟨1, h1lt⟩
  let σ₁ := swapIncomingSchedule I v t' gap α γ otherAt σ₀
  have h1cred : I.debts[1].creditor = v := by rw [he1]; exact hdu_cred
  have hdu_wf := hI.2 d_u (he1 ▸ List.getElem_mem h1lt)
  have he_wf := hI.2 I.debts[e] (List.getElem_mem e.2)
  have hα_mul : α * rem₁ = gap := by rw [hα_eq]; exact div_mul_cancel₀ _ hrem₁_pos.ne'
  change ∑ τ ∈ Finset.Icc I.debts[e].start I.debts[e].deadline, σ₁ e.1 τ = _
  by_cases he1_eq : e.1 = 1
  · have he_eq : e = e1 := Fin.ext he1_eq
    subst he_eq
    have he1' : I.debts[e1] = d_u := he1
    rw [he1']
    have hU : Finset.Icc d_u.start d_u.deadline =
        (Finset.Icc d_u.start (t' - 1) ∪ {t'}) ∪ Finset.Icc (t' + 1) d_u.deadline := by
      ext τ; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hU, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · have hA : ∑ τ ∈ Finset.Icc d_u.start (t' - 1), σ₁ 1 τ = 0 :=
        Finset.sum_eq_zero fun τ hτ => by
          simp only [Finset.mem_Icc] at hτ
          dsimp only [σ₁, swapIncomingSchedule]
          have hne : τ ≠ t' := by omega
          have hng : ¬(t' < τ) := by omega
          simp only [h1lt, ↓reduceDIte, hne, hng, ↓reduceIte]
      have hB1 : σ₁ 1 t' = σ₀ 1 t' + gap := by
        dsimp only [σ₁, swapIncomingSchedule]; simp only [h1lt, ↓reduceDIte, ↓reduceIte]
      have hC : ∑ τ ∈ Finset.Icc (t' + 1) d_u.deadline, σ₁ 1 τ = (1 - α) * rem₁ := by
        rw [hrem₁_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        simp only [Finset.mem_Icc] at hτ
        have hne : τ ≠ t' := by omega
        have hgt : t' < τ := by omega
        dsimp only [σ₁, swapIncomingSchedule]
        simp only [h1lt, ↓reduceDIte, hne, hgt, ↓reduceIte]
      dsimp only [e1]
      rw [hA, zero_add, hB1, hC]
      linarith [hrem₁_eq, hα_mul]
    · rw [Finset.disjoint_left]; intro τ hA hB
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
    · rw [Finset.disjoint_left]; intro τ hA hB
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
  · by_cases hc : I.debts[e].creditor = v
    · have hc' : I.debts[e.1].creditor = v := hc
      by_cases hst : I.debts[e].start ≤ t'
      · have hdl_ge : d_u.deadline ≤ I.debts[e].deadline :=
          hdu_min I.debts[e] (List.getElem_mem e.2) hc hst
        have hU : Finset.Icc I.debts[e].start I.debts[e].deadline =
            (Finset.Icc I.debts[e].start (t' - 1) ∪ {t'}) ∪
              Finset.Icc (t' + 1) I.debts[e].deadline := by
          ext τ; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hU, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
        · have hA1 : ∑ τ ∈ Finset.Icc I.debts[e].start (t' - 1), σ₁ e.1 τ = 0 :=
            Finset.sum_eq_zero fun τ hτ => by
              simp only [Finset.mem_Icc] at hτ
              have hne : τ ≠ t' := by omega
              have hng : ¬(t' < τ) := by omega
              dsimp only [σ₁, swapIncomingSchedule]
              simp only [e.2, ↓reduceDIte, he1_eq, hc', hne, hng, ↓reduceIte]
          have hA0 : ∑ τ ∈ Finset.Icc I.debts[e].start (t' - 1), σ₀ e.1 τ = 0 :=
            Finset.sum_eq_zero fun τ hτ => by
              simp only [Finset.mem_Icc] at hτ
              exact hσ₀_zero_lt e hc τ (by omega)
          have hB1 : σ₁ e.1 t' = (1 - γ) * σ₀ e.1 t' := by
            dsimp only [σ₁, swapIncomingSchedule]
            simp only [e.2, ↓reduceDIte, he1_eq, hc', ↓reduceIte]
          have hC : ∑ τ ∈ Finset.Icc (t' + 1) I.debts[e].deadline, σ₁ e.1 τ =
              (∑ τ ∈ Finset.Icc (t' + 1) I.debts[e].deadline, σ₀ e.1 τ) +
              (σ₀ e.1 t' / otherAt) * (α * rem₁) := by
            have hterm : ∀ τ ∈ Finset.Icc (t' + 1) I.debts[e].deadline,
                σ₁ e.1 τ = σ₀ e.1 τ + (σ₀ e.1 t' / otherAt) * (α * σ₀ 1 τ) := by
              intro τ hτ
              simp only [Finset.mem_Icc] at hτ
              have hne : τ ≠ t' := by omega
              have hgt : t' < τ := by omega
              dsimp only [σ₁, swapIncomingSchedule]
              simp only [e.2, ↓reduceDIte, he1_eq, hc', hne, hgt, ↓reduceIte]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
            congr 3
            rw [hrem₁_def]
            symm
            refine Finset.sum_subset (fun τ hτ => by
                simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hτ.1, hτ.2.trans hdl_ge⟩)
              (fun τ hτ hnot => by
                simp only [Finset.mem_Icc] at hτ hnot
                have hgt : d_u.deadline < τ := by omega
                have h1' : I.debts[e1] = d_u := he1
                exact hσ₀_cl.2.1 e1 τ (Or.inr (by rw [h1']; exact hgt)))
          have htot0 := hσ₀_cl.2.2.1 e
          rw [hU, Finset.sum_union, Finset.sum_union, Finset.sum_singleton, hA0,
            zero_add] at htot0
          · rw [hA1, zero_add, hB1, hC, hα_mul]
            have hγ_eq' : (σ₀ e.1 t' / otherAt) * gap = γ * σ₀ e.1 t' := by
              rw [hγ_eq]; ring
            rw [hγ_eq']
            linarith
          · rw [Finset.disjoint_left]; intro τ hA hB
            simp only [Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
          · rw [Finset.disjoint_left]; intro τ hA hB
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
        · rw [Finset.disjoint_left]; intro τ hA hB
          simp only [Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
        · rw [Finset.disjoint_left]; intro τ hA hB
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
      · have h0_t' := hσ₀_cl.2.1 e t' (Or.inl (by omega))
        rw [← hσ₀_cl.2.2.1 e]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        simp only [Finset.mem_Icc] at hτ
        have hgt : t' < τ := by omega
        have hne : τ ≠ t' := by omega
        dsimp only [σ₁, swapIncomingSchedule]
        simp only [e.2, ↓reduceDIte, he1_eq, hc', hne, hgt, ↓reduceIte, h0_t',
          zero_div, zero_mul, add_zero]
    · rw [← hσ₀_cl.2.2.1 e]
      exact Finset.sum_congr rfl fun τ _ => swapIncomingSchedule_other h1lt h1cred e τ hc

private lemma outTree_step3a_phase2 {I : IDMInstance} (hI : I.IsWellFormed)
    {d_v d_u : Debt} {ds' : List Debt} (hdebts : I.debts = d_v :: d_u :: ds')
    {u v : ℕ} (hv : v < I.numNodes)
    (hinit0 : I.initAsset v = 0)
    (hin_u : ∀ d ∈ I.debts, d.creditor = v → d.debtor = u)
    (hdv_deb : d_v.debtor = v) (hdu_cred : d_u.creditor = v) (hdu_st : d_u.start ≤ d_v.deadline)
    (hdu_min : ∀ d ∈ I.debts, d.creditor = v → d.start ≤ d_v.deadline →
      d_u.deadline ≤ d.deadline)
    (hdl_le : d_v.deadline < d_u.deadline)
    {B : ℕ → ℚ} {σ₀ : Schedule} (hσ₀_cl : IsCleanPerfect I .FP B σ₀) (hBv0 : B v = 0)
    (hσ₀_zero_lt : ∀ e : Fin I.debts.length, I.debts[e].creditor = v →
      ∀ τ < d_v.deadline, σ₀ e.1 τ = 0) :
    ∃ σ₁ : Schedule,
      IsCleanPerfect I .FP B σ₁ ∧
      (min d_u.amount d_v.amount : ℚ) ≤ IDMInstance.paidBy σ₁ 1 d_v.deadline := by
  set t' := d_v.deadline
  set c := min d_u.amount d_v.amount
  have hlen_ge2 : 2 ≤ I.debts.length := by rw [hdebts]; simp
  have h1lt : 1 < I.debts.length := by omega
  let e0 : Fin I.debts.length := ⟨0, by omega⟩
  let e1 : Fin I.debts.length := ⟨1, h1lt⟩
  have he0 : I.debts[e0] = d_v := by simp [e0, hdebts]
  have he1 : I.debts[e1] = d_u := by simp [e1, hdebts]
  have he1' : I.debts[1] = d_u := he1
  have h1cred : I.debts[1].creditor = v := by rw [he1']; exact hdu_cred
  have hdv_wf := hI.2 d_v (by rw [hdebts]; simp)
  have hdu_wf := hI.2 d_u (by rw [hdebts]; simp)
  have hpaid_eq_at : ∀ e : Fin I.debts.length, I.debts[e].creditor = v →
      IDMInstance.paidBy σ₀ e.1 t' = σ₀ e.1 t' := by
    intro e hc
    dsimp only [IDMInstance.paidBy_eq]
    have hmem : t' ∈ Finset.Icc 1 t' := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ τ ∈ (Finset.Icc 1 t').erase t', σ₀ e.1 τ = 0 :=
      Finset.sum_eq_zero fun τ hτ => by
        have hne := (Finset.mem_erase.mp hτ).1
        have hle := (Finset.mem_Icc.mp (Finset.mem_erase.mp hτ).2).2
        exact hσ₀_zero_lt e hc τ (by omega)
    rw [hrest, add_zero]
  have hx₁_eq : IDMInstance.paidBy σ₀ 1 t' = σ₀ 1 t' :=
    hpaid_eq_at e1 (by rw [he1]; exact hdu_cred)
  by_cases hge : (c : ℚ) ≤ σ₀ 1 t'
  · exact ⟨σ₀, hσ₀_cl, by rw [hx₁_eq]; simpa [c, Nat.cast_min] using hge⟩
  · push Not at hge
    set x₁ : ℚ := σ₀ 1 t'
    set gap : ℚ := (c : ℚ) - x₁
    have hgap_pos : 0 < gap := sub_pos.mpr hge
    set rem₁ : ℚ := ∑ τ ∈ Finset.Icc (t' + 1) d_u.deadline, σ₀ 1 τ
    have hrem₁_eq : x₁ + rem₁ = (d_u.amount : ℚ) := by
      have htot1 := hσ₀_cl.2.2.1 e1
      rw [he1] at htot1
      have hsplit : ∑ τ ∈ Finset.Icc d_u.start d_u.deadline, σ₀ 1 τ =
          ∑ τ ∈ Finset.Icc d_u.start (t' - 1), σ₀ 1 τ + σ₀ 1 t' + rem₁ := by
        dsimp only [rem₁]
        have hU : Finset.Icc d_u.start d_u.deadline =
            (Finset.Icc d_u.start (t' - 1) ∪ {t'}) ∪ Finset.Icc (t' + 1) d_u.deadline := by
          ext τ; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hU, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
        · rw [Finset.disjoint_left]; intro τ hA hB
          simp only [Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
        · rw [Finset.disjoint_left]; intro τ hA hB
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
      have hlt0 : ∑ τ ∈ Finset.Icc d_u.start (t' - 1), σ₀ 1 τ = 0 :=
        Finset.sum_eq_zero fun τ hτ => by
          simp only [Finset.mem_Icc] at hτ
          exact hσ₀_zero_lt e1 (by rw [he1]; exact hdu_cred) τ (by omega)
      dsimp only [e1] at htot1
      rw [hsplit, hlt0, zero_add] at htot1
      exact htot1
    have hrem₁_ge : gap ≤ rem₁ := by
      have hc_le_du : (c : ℚ) ≤ (d_u.amount : ℚ) := by
        exact_mod_cast min_le_left d_u.amount d_v.amount
      linarith
    have hrem₁_pos : 0 < rem₁ := hgap_pos.trans_le hrem₁_ge
    set otherAt : ℚ := ∑ e : Fin I.debts.length,
      if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₀ e.1 t' else 0
    have hotherAt_ge : gap ≤ otherAt := by
      have hc_v := hσ₀_cl.2.2.2 v hv t'
      rw [cashWithBailout_eq_cum, hinit0, Nat.cast_zero, hBv0, zero_add, zero_add] at hc_v
      have hin_split : (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then IDMInstance.paidBy σ₀ e.1 t' else 0) =
          x₁ + otherAt := by
        have hterm : ∀ e : Fin I.debts.length,
            (if I.debts[e].creditor = v then IDMInstance.paidBy σ₀ e.1 t' else 0) =
              (if e = e1 then x₁ else 0) +
              (if I.debts[e].creditor = v ∧ e.1 ≠ 1 then σ₀ e.1 t' else 0) := by
          intro e
          by_cases he : e = e1
          · subst he
            simp [h1cred, e1, hx₁_eq]
          · have hne1 : e.1 ≠ 1 := fun h => he (Fin.ext h)
            by_cases hc : I.debts[e].creditor = v
            · have hc' : I.debts[e.1].creditor = v := hc
              simp [hc', he, hne1, hpaid_eq_at e hc]
            · simp only [he, hc, false_and, ↓reduceIte, add_zero]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [Finset.mem_univ, otherAt]
      have hout_ge : (c : ℚ) ≤ ∑ e : Fin I.debts.length,
          if I.debts[e].debtor = v then IDMInstance.paidBy σ₀ e.1 t' else 0 := by
        have h0_ge : (d_v.amount : ℚ) ≤
            if I.debts[e0].debtor = v then IDMInstance.paidBy σ₀ e0.1 t' else 0 := by
          have hd0 : I.debts[e0].debtor = v := by rw [he0]; exact hdv_deb
          simp only [hd0, ↓reduceIte]
          have hp0 := paidBy_eq_amount_of_ge hI hσ₀_cl e0 (by rw [he0])
          rw [he0] at hp0; linarith
        have hsingle := Finset.single_le_sum
          (f := fun e : Fin I.debts.length =>
            if I.debts[e].debtor = v then IDMInstance.paidBy σ₀ e.1 t' else 0)
          (fun e _ => by
            split_ifs
            · exact Finset.sum_nonneg fun τ _ => hσ₀_cl.1 e τ
            · exact le_rfl)
          (Finset.mem_univ e0)
        have hc_le_dv : (c : ℚ) ≤ (d_v.amount : ℚ) := by
          exact_mod_cast min_le_right d_u.amount d_v.amount
        linarith
      linarith
    have hotherAt_pos : 0 < otherAt := hgap_pos.trans_le hotherAt_ge
    set α : ℚ := gap / rem₁
    set γ : ℚ := gap / otherAt
    have hα_pos : 0 < α := div_pos hgap_pos hrem₁_pos
    have hα_le1 : α ≤ 1 := (div_le_one hrem₁_pos).mpr hrem₁_ge
    have hγ_pos : 0 < γ := div_pos hgap_pos hotherAt_pos
    have hγ_le1 : γ ≤ 1 := (div_le_one hotherAt_pos).mpr hotherAt_ge
    let σ₁ : Schedule := swapIncomingSchedule I v t' gap α γ otherAt σ₀
    have hsum_in_τ : ∀ τ : ℕ,
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then σ₁ e.1 τ else 0) =
        ∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then σ₀ e.1 τ else 0 :=
      swapIncomingSchedule_sum_in h1lt h1cred rfl hotherAt_pos rfl hσ₀_zero_lt
    have hσ₁_other : ∀ (e : Fin I.debts.length) (τ : ℕ),
        I.debts[e].creditor ≠ v → σ₁ e.1 τ = σ₀ e.1 τ :=
      swapIncomingSchedule_other h1lt h1cred
    have hσ₁_cl : IsCleanPerfect I .FP B σ₁ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e τ
        dsimp only [σ₁, swapIncomingSchedule]; simp only [e.2, ↓reduceDIte]
        split_ifs
        · have := hσ₀_cl.1 e1 t'; dsimp only [e1] at this; linarith
        · have := hσ₀_cl.1 e1 τ; dsimp only [e1] at this; nlinarith
        · exact le_rfl
        · have := hσ₀_cl.1 e t'; nlinarith
        · have h1 := hσ₀_cl.1 e τ
          have h2 := hσ₀_cl.1 e t'
          have h3 := hσ₀_cl.1 e1 τ
          dsimp only [e1] at h3
          have hfrac : 0 ≤ (σ₀ e.1 t' / otherAt) * (α * σ₀ 1 τ) :=
            mul_nonneg (div_nonneg h2 hotherAt_pos.le) (mul_nonneg hα_pos.le h3)
          linarith
        · exact le_rfl
        · exact hσ₀_cl.1 e τ
      · intro e τ hout
        by_cases he1_eq : e.1 = 1
        · have he_eq : e = e1 := Fin.ext he1_eq
          subst he_eq
          rw [he1] at hout
          dsimp only [σ₁, swapIncomingSchedule, e1]; simp only [h1lt, ↓reduceDIte, ↓reduceIte]
          split_ifs with ht' hgt
          · exfalso; omega
          · have h0 := hσ₀_cl.2.1 e1 τ (by rw [he1]; exact hout)
            dsimp only [e1] at h0; rw [h0, mul_zero]
          · rfl
        · by_cases hc : I.debts[e].creditor = v
          · have hc' : I.debts[e.1].creditor = v := hc
            dsimp only [σ₁, swapIncomingSchedule]
            simp only [e.2, ↓reduceDIte, he1_eq, hc', ↓reduceIte]
            split_ifs with ht' hgt
            · subst ht'; rw [hσ₀_cl.2.1 e t' hout, mul_zero]
            · have h0 := hσ₀_cl.2.1 e τ hout
              rw [h0, zero_add]
              by_cases hst : I.debts[e].start ≤ t'
              · have hdl_le_e := hdu_min I.debts[e] (List.getElem_mem e.2) hc hst
                have hgt_du : d_u.deadline < τ := by
                  rcases hout with hlt_s | hgt_dl <;> omega
                have h1_0 := hσ₀_cl.2.1 e1 τ (Or.inr (by rw [he1]; exact hgt_du))
                dsimp only [e1] at h1_0; rw [h1_0]; ring
              · have h0_t' := hσ₀_cl.2.1 e t' (Or.inl (by omega))
                rw [h0_t']; ring
            · rfl
          · rw [hσ₁_other e τ hc]; exact hσ₀_cl.2.1 e τ hout
      · exact swapIncomingSchedule_tot hI h1lt he1' hdu_cred hdu_st hdl_le hdu_min hσ₀_cl
          hσ₀_zero_lt rfl hrem₁_eq hrem₁_pos rfl rfl
      · intro w hw t
        have hcash_eq : I.cashWithBailout B σ₁ w t = I.cashWithBailout B σ₀ w t := by
          dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
            IDMInstance.outgoing_eq]
          congr 1
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hin_eq : (∑ e : Fin I.debts.length,
              if I.debts[e].creditor = w then σ₁ e.1 τ else 0) =
              ∑ e : Fin I.debts.length,
                if I.debts[e].creditor = w then σ₀ e.1 τ else 0 := by
            by_cases hwv : w = v
            · subst hwv; exact hsum_in_τ τ
            · exact Finset.sum_congr rfl fun e _ => by
                split_ifs with hc
                · exact hσ₁_other e τ (by omega)
                · rfl
          have hout_eq : (∑ e : Fin I.debts.length,
              if I.debts[e].debtor = w then σ₁ e.1 τ else 0) =
              ∑ e : Fin I.debts.length,
                if I.debts[e].debtor = w then σ₀ e.1 τ else 0 := by
            by_cases hwu : w = u
            · subst hwu
              have hsp : ∀ τσ : Schedule,
                  (∑ e : Fin I.debts.length, if I.debts[e].debtor = w then τσ e.1 τ else 0) =
                  (∑ e : Fin I.debts.length, if I.debts[e].creditor = v then τσ e.1 τ else 0) +
                  (∑ e : Fin I.debts.length,
                    if I.debts[e].debtor = w ∧ I.debts[e].creditor ≠ v then τσ e.1 τ else 0) := by
                intro τσ
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e _ => ?_
                by_cases hc : I.debts[e].creditor = v
                · have hd := hin_u I.debts[e] (List.getElem_mem e.2) hc
                  have hc' : I.debts[e.1].creditor = v := hc
                  have hd' : I.debts[e.1].debtor = w := hd
                  simp [hc', hd']
                · have hc' : I.debts[e.1].creditor ≠ v := hc
                  by_cases hd : I.debts[e].debtor = w
                  · have hd' : I.debts[e.1].debtor = w := hd
                    simp [hc', hd']
                  · have hd' : I.debts[e.1].debtor ≠ w := hd
                    simp [hc', hd']
              rw [hsp σ₁, hsp σ₀, hsum_in_τ τ]
              congr 1
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs with h
              · exact hσ₁_other e τ h.2
              · rfl
            · exact Finset.sum_congr rfl fun e _ => by
                split_ifs with hd
                · have hnc : I.debts[e].creditor ≠ v := fun hc => by
                    have := hin_u I.debts[e] (List.getElem_mem e.2) hc; omega
                  exact hσ₁_other e τ hnc
                · rfl
          rw [hin_eq, hout_eq]
        rw [hcash_eq]; exact hσ₀_cl.2.2.2 w hw t
    have hpaid1 : IDMInstance.paidBy σ₁ 1 t' = (c : ℚ) := by
      dsimp only [IDMInstance.paidBy_eq]
      have hmem : t' ∈ Finset.Icc 1 t' := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hat : σ₁ 1 t' = x₁ + gap := by
        dsimp only [σ₁, swapIncomingSchedule, x₁]; simp only [h1lt, ↓reduceDIte, ↓reduceIte]
      have hrest : ∑ τ ∈ (Finset.Icc 1 t').erase t', σ₁ 1 τ = 0 :=
        Finset.sum_eq_zero fun τ hτ => by
          have hne := (Finset.mem_erase.mp hτ).1
          have hle := (Finset.mem_Icc.mp (Finset.mem_erase.mp hτ).2).2
          have hng : ¬(t' < τ) := by omega
          dsimp only [σ₁, swapIncomingSchedule]
          simp only [h1lt, ↓reduceDIte, hne, hng, ↓reduceIte]
      rw [hat, hrest, add_zero]; dsimp only [gap]; ring
    exact ⟨σ₁, hσ₁_cl, by rw [hpaid1]; simp [c, Nat.cast_min]⟩

/-- Given a `.FP` clean-perfect schedule `(B, σ)` on `I` with `I.debts = d_v :: d_u :: ds'`,
`B v = 0`, `initAsset v = 0`, all incoming debts of `v` from `u ≠ v`, all outgoing debts of `v`
having exact deadlines `≥ d_v.deadline`, and `d_u` having minimum deadline among incoming debts
of `v` with `start ≤ d_v.deadline`, produce a `.FP` clean-perfect schedule `σ₁` with the same `B`
such that `paidBy σ₁ 1 (min d_u.deadline d_v.deadline) ≥ min d_u.amount d_v.amount`. -/
public lemma outTree_step3a_swap {I : IDMInstance} (hI : I.IsWellFormed)
    {d_v d_u : Debt} {ds' : List Debt} (hdebts : I.debts = d_v :: d_u :: ds')
    {u v : ℕ} (hv : v < I.numNodes) (huv : u ≠ v)
    (hinit0 : I.initAsset v = 0)
    (hin_u : ∀ d ∈ I.debts, d.creditor = v → d.debtor = u)
    (hout_ex : ∀ d ∈ I.debts, d.debtor = v → d.start = d.deadline)
    (hdv_deb : d_v.debtor = v) (hdv_min : ∀ d ∈ I.debts, d.debtor = v → d_v.deadline ≤ d.deadline)
    (hdu_cred : d_u.creditor = v) (hdu_st : d_u.start ≤ d_v.deadline)
    (hdu_min : ∀ d ∈ I.debts, d.creditor = v → d.start ≤ d_v.deadline →
      d_u.deadline ≤ d.deadline)
    {B : ℕ → ℚ} {σ : Schedule} (hcl : IsCleanPerfect I .FP B σ) (hBv0 : B v = 0) :
    ∃ σ₁ : Schedule,
      IsCleanPerfect I .FP B σ₁ ∧
      (min d_u.amount d_v.amount : ℚ) ≤
        IDMInstance.paidBy σ₁ 1 (min d_u.deadline d_v.deadline) := by
  set t' := d_v.deadline
  set c := min d_u.amount d_v.amount
  have hlen_ge2 : 2 ≤ I.debts.length := by rw [hdebts]; simp
  let e0 : Fin I.debts.length := ⟨0, by omega⟩
  let e1 : Fin I.debts.length := ⟨1, by omega⟩
  have he0 : I.debts[e0] = d_v := by simp [e0, hdebts]
  have he1 : I.debts[e1] = d_u := by simp [e1, hdebts]
  have hdv_wf := hI.2 d_v (by rw [hdebts]; simp)
  have hdu_wf := hI.2 d_u (by rw [hdebts]; simp)
  have hdv_not_cred : d_v.creditor ≠ v := fun hc => by
    have := hin_u d_v (by rw [hdebts]; simp) hc; omega
  by_cases hdl_le : d_u.deadline ≤ t'
  · refine ⟨σ, hcl, ?_⟩
    rw [min_eq_left hdl_le]
    have hp := paidBy_eq_amount_of_ge hI hcl e1 (by rw [he1])
    rw [he1] at hp
    dsimp only [e1] at hp
    rw [hp]
    exact_mod_cast min_le_left d_u.amount d_v.amount
  · push Not at hdl_le
    rw [min_eq_right hdl_le.le]
    -- Phase 1: delay all `< t'` payments of incoming debts of `v` to `t'`.
    have hall_dl_gt : ∀ e : Fin I.debts.length,
        I.debts[e].creditor = v → I.debts[e].start ≤ t' → t' < I.debts[e].deadline := by
      intro e hc hs
      have hmin := hdu_min I.debts[e] (List.getElem_mem e.2) hc hs
      omega
    let σ₀ : Schedule := fun e τ =>
      if h : e < I.debts.length then
        if I.debts[e].creditor = v then
          if τ < t' then 0
          else if τ = t' then IDMInstance.paidBy σ e t'
          else σ e τ
        else σ e τ
      else 0
    have hσ₀_in_paidBy : ∀ (e : Fin I.debts.length) (t : ℕ),
        I.debts[e].creditor = v →
        IDMInstance.paidBy σ₀ e.1 t =
          if t < t' then 0 else IDMInstance.paidBy σ e.1 t := by
      intro e t hc
      have hc' : I.debts[e.1].creditor = v := hc
      dsimp only [IDMInstance.paidBy_eq]
      by_cases hlt : t < t'
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        simp only [Finset.mem_Icc] at hτ
        dsimp only [σ₀]
        have hltτ : τ < t' := by omega
        simp only [e.2, ↓reduceDIte, hc', hltτ, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hsplit : ∀ f : ℕ → ℚ,
            ∑ τ ∈ Finset.Icc 1 t, f τ =
              ∑ τ ∈ Finset.Icc 1 (t' - 1), f τ + f t' + ∑ τ ∈ Finset.Icc (t' + 1) t, f τ := by
          intro f
          have h1 : Finset.Icc 1 t =
              (Finset.Icc 1 (t' - 1) ∪ {t'}) ∪ Finset.Icc (t' + 1) t := by
            ext τ; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
          rw [h1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
          · rw [Finset.disjoint_left]; intro τ hA hB
            simp only [Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
          · rw [Finset.disjoint_left]; intro τ hA hB
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hA hB; omega
        rw [hsplit (σ₀ e.1)]
        have hA : ∑ τ ∈ Finset.Icc 1 (t' - 1), σ₀ e.1 τ = 0 :=
          Finset.sum_eq_zero fun τ hτ => by
            simp only [Finset.mem_Icc] at hτ
            dsimp only [σ₀]
            have hltτ : τ < t' := by omega
            simp only [e.2, ↓reduceDIte, hc', hltτ, ↓reduceIte]
        have hB0 : σ₀ e.1 t' = IDMInstance.paidBy σ e.1 t' := by
          dsimp only [σ₀]; simp only [e.2, ↓reduceDIte, hc', lt_irrefl, ↓reduceIte]
        have hC : ∑ τ ∈ Finset.Icc (t' + 1) t, σ₀ e.1 τ =
            ∑ τ ∈ Finset.Icc (t' + 1) t, σ e.1 τ :=
          Finset.sum_congr rfl fun τ hτ => by
            simp only [Finset.mem_Icc] at hτ
            dsimp only [σ₀]
            have hnotlt : ¬(τ < t') := by omega
            have hne : τ ≠ t' := by omega
            simp only [e.2, ↓reduceDIte, hc', hnotlt, hne, ↓reduceIte]
        rw [hA, zero_add, hB0, hC]
        dsimp only [IDMInstance.paidBy_eq]
        rw [← Finset.sum_union]
        · congr 1; ext τ; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        · rw [Finset.disjoint_left]; intro τ h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
    have hσ₀_other : ∀ (e : Fin I.debts.length) (τ : ℕ),
        I.debts[e].creditor ≠ v → σ₀ e.1 τ = σ e.1 τ := by
      intro e τ hne
      have hne' : I.debts[e.1].creditor ≠ v := hne
      dsimp only [σ₀]; simp only [e.2, ↓reduceDIte, hne', ↓reduceIte]
    have hσ₀_cl : IsCleanPerfect I .FP B σ₀ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e τ
        dsimp only [σ₀]; simp only [e.2, ↓reduceDIte]
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun s _ => hcl.1 e s
        · exact hcl.1 e τ
        · exact hcl.1 e τ
      · intro e τ hout
        by_cases hc : I.debts[e].creditor = v
        · have hc' : I.debts[e.1].creditor = v := hc
          dsimp only [σ₀]; simp only [e.2, ↓reduceDIte, hc', ↓reduceIte]
          split_ifs with hlt heq
          · rfl
          · subst heq
            rcases hout with hlt_s | hgt_dl
            · exact paidBy_eq_zero_of_lt_start hcl e hlt_s
            · exfalso
              have hle_s : I.debts[e].start ≤ t' := by
                have hd := hI.2 I.debts[e] (List.getElem_mem e.2); omega
              have := hall_dl_gt e hc hle_s; omega
          · exact hcl.2.1 e τ hout
        · rw [hσ₀_other e τ hc]; exact hcl.2.1 e τ hout
      · intro e
        by_cases hc : I.debts[e].creditor = v
        · have hd := hI.2 I.debts[e] (List.getElem_mem e.2)
          have hpaid := hσ₀_in_paidBy e I.debts[e].deadline hc
          have hdl_not_lt : ¬(I.debts[e].deadline < t') := by
            intro hlt
            have hle_s : I.debts[e].start ≤ t' := by omega
            have := hall_dl_gt e hc hle_s; omega
          simp only [hdl_not_lt, ↓reduceIte] at hpaid
          have heq_orig := paidBy_eq_amount_of_ge hI hcl e le_rfl
          rw [heq_orig] at hpaid
          rw [← hpaid]
          dsimp only [IDMInstance.paidBy_eq]
          refine Finset.sum_subset (fun τ hτ => by
              simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hd.2.2.2.1.trans hτ.1, hτ.2⟩)
            (fun τ hτ hnot => by
              simp only [Finset.mem_Icc, not_and_or, not_le] at hτ hnot
              have hlt_s : τ < I.debts[e].start := by omega
              dsimp only [σ₀]; have hc' : I.debts[e.1].creditor = v := hc
              simp only [e.2, ↓reduceDIte, hc', ↓reduceIte]
              split_ifs with hlt heq
              · rfl
              · subst heq; exact paidBy_eq_zero_of_lt_start hcl e hlt_s
              · exact hcl.2.1 e τ (Or.inl hlt_s))
        · rw [← hcl.2.2.1 e]
          exact Finset.sum_congr rfl fun τ _ => hσ₀_other e τ hc
      · intro w hw t
        rw [cashWithBailout_eq_cum]
        by_cases hwv : w = v
        · rcases hwv with rfl
          by_cases hlt : t < t'
          · have hout0 : (∑ e : Fin I.debts.length,
                if I.debts[e].debtor = w then IDMInstance.paidBy σ₀ e.1 t else 0) = 0 :=
              Finset.sum_eq_zero fun e _ => by
                split_ifs with hd
                · have hnc : I.debts[e].creditor ≠ w := fun hc => by
                    have := hin_u I.debts[e] (List.getElem_mem e.2) hc; omega
                  have hmin := hdv_min I.debts[e] (List.getElem_mem e.2) hd
                  have hex := hout_ex I.debts[e] (List.getElem_mem e.2) hd
                  have hp : IDMInstance.paidBy σ₀ e.1 t = IDMInstance.paidBy σ e.1 t :=
                    Finset.sum_congr rfl fun τ _ => hσ₀_other e τ hnc
                  rw [hp]; exact paidBy_eq_zero_of_lt_start hcl e (by omega)
                · rfl
            have hin_nn : 0 ≤ ∑ e : Fin I.debts.length,
                if I.debts[e].creditor = w then IDMInstance.paidBy σ₀ e.1 t else 0 :=
              Finset.sum_nonneg fun e _ => by
                split_ifs with hc
                · rw [hσ₀_in_paidBy e t hc]; simp [hlt]
                · exact le_rfl
            have hInn : (0 : ℚ) ≤ (I.initAsset w : ℚ) := Nat.cast_nonneg _
            linarith
          · have hin_eq : (∑ e : Fin I.debts.length,
                if I.debts[e].creditor = w then IDMInstance.paidBy σ₀ e.1 t else 0) =
                ∑ e : Fin I.debts.length,
                  if I.debts[e].creditor = w then IDMInstance.paidBy σ e.1 t else 0 :=
              Finset.sum_congr rfl fun e _ => by
                split_ifs with hc
                · rw [hσ₀_in_paidBy e t hc]; simp [hlt]
                · rfl
            have hout_eq : (∑ e : Fin I.debts.length,
                if I.debts[e].debtor = w then IDMInstance.paidBy σ₀ e.1 t else 0) =
                ∑ e : Fin I.debts.length,
                  if I.debts[e].debtor = w then IDMInstance.paidBy σ e.1 t else 0 :=
              Finset.sum_congr rfl fun e _ => by
                split_ifs with hd
                · have hnc : I.debts[e].creditor ≠ w := fun hc => by
                    have := hin_u I.debts[e] (List.getElem_mem e.2) hc; omega
                  exact Finset.sum_congr rfl fun τ _ => hσ₀_other e τ hnc
                · rfl
            have horig := hcl.2.2.2 w hw t
            rw [cashWithBailout_eq_cum] at horig
            rw [hin_eq, hout_eq]; exact horig
        · have hin_eq : (∑ e : Fin I.debts.length,
              if I.debts[e].creditor = w then IDMInstance.paidBy σ₀ e.1 t else 0) =
              ∑ e : Fin I.debts.length,
                if I.debts[e].creditor = w then IDMInstance.paidBy σ e.1 t else 0 :=
            Finset.sum_congr rfl fun e _ => by
              split_ifs with hc
              · exact Finset.sum_congr rfl fun τ _ => hσ₀_other e τ (by omega)
              · rfl
          have hout_le : (∑ e : Fin I.debts.length,
              if I.debts[e].debtor = w then IDMInstance.paidBy σ₀ e.1 t else 0) ≤
              ∑ e : Fin I.debts.length,
                if I.debts[e].debtor = w then IDMInstance.paidBy σ e.1 t else 0 :=
            Finset.sum_le_sum fun e _ => by
              split_ifs with hd
              · by_cases hc : I.debts[e].creditor = v
                · rw [hσ₀_in_paidBy e t hc]
                  split_ifs
                  · exact Finset.sum_nonneg fun τ _ => hcl.1 e τ
                  · exact le_rfl
                · exact le_of_eq (Finset.sum_congr rfl fun τ _ => hσ₀_other e τ hc)
              · exact le_rfl
          have horig := hcl.2.2.2 w hw t
          rw [cashWithBailout_eq_cum] at horig
          linarith
    have hσ₀_zero_lt : ∀ e : Fin I.debts.length, I.debts[e].creditor = v →
        ∀ τ < t', σ₀ e.1 τ = 0 := by
      intro e hc τ hτ
      have hc' : I.debts[e.1].creditor = v := hc
      dsimp only [σ₀]; simp only [e.2, ↓reduceDIte, hc', hτ, ↓reduceIte]
    exact outTree_step3a_phase2 hI hdebts hv hinit0 hin_u hdv_deb hdu_cred hdu_st hdu_min hdl_le
      hσ₀_cl hBv0 hσ₀_zero_lt

end Papers.arxiv_2403_02198
