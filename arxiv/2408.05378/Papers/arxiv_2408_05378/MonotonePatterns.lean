module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgis Kemeklis, "Fertility Numbers of
   Consecutive $S_3$ Pattern-Avoiding Stack-Sorting maps", arXiv:2408.05378 (v2),
   https://arxiv.org/abs/2408.05378v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05378.TraceSymmetry

/-!
# Fertility of Monotone Patterns $123$ and $321$ (`arXiv:2408.05378v2`, Section 3)

Formalizes Theorem 3.7 and its $\sigma = 321$ complement corollary from
Section 3 (`proofs.tex:8-11, 72-100`) of Jurgis Kemeklis, *Fertility Numbers of Consecutive $S_3$
Pattern-Avoiding Stack-Sorting maps* (`arXiv:2408.05378v2`):
- Target permutations `targetPerm123` ($\pi = n(n-1)\cdots 21(n+1)$) and `targetPerm321`
  ($\mathrm{comp}(\pi) = 234\cdots n(n+1)1$), and explicit `CRO`-indexed preimage family
  `preimage123` ($\tau^{(m)} = (n+1)n\cdots(n-m+1)12\cdots(n-m)$) with `scMap_preimage123` and
  `croCount_preimage123`.
- Uniqueness per `CRO` value (`eq_preimage123_croCount`, `eq_preimage123_of_scMap_eq`,
  `filter_scMap_eq_targetPerm123`), **Theorem 3.7** (`theorem3_fertility_perm123`),
  `fertility_targetPerm321`, `isFertilityNumber_perm123`, and `isFertilityNumber_perm321`.

## Main declarations

- `targetPerm123`, `targetPerm123_def`, `targetPerm123_apply_of_lt`, `targetPerm123_last`,
  `toWord_targetPerm123`, `targetPerm321`, `targetPerm321_def`, `targetPerm321_apply_of_lt`,
  `targetPerm321_last`, `toWord_targetPerm321`.
- `preimage123`, `preimage123_def`, `preimage123_zero`, `preimage123_apply_of_le`,
  `preimage123_apply_of_gt`, `toWord_preimage123`, `preimage123_injective`, `scMap_preimage123`,
  `croCount_preimage123`.
- `eq_preimage123_croCount`, `eq_preimage123_of_scMap_eq`, `filter_scMap_eq_targetPerm123`,
  `theorem3_fertility_perm123`, `fertility_targetPerm321`, `isFertilityNumber_perm123`,
  `isFertilityNumber_perm321`.

## Source correspondence

Corresponds to `proofs.tex` in `arXiv:2408.05378v2`:
- `proofs.tex:8-11, 72`: summary chart entries and Corollary 3.6 complement transfer
  (`targetPerm123`, `targetPerm321`, `fertility_targetPerm321`, `isFertilityNumber_perm321`).
- `proofs.tex:73-100`: `preimage123`, `scMap_preimage123`,
  `croCount_preimage123`, `eq_preimage123_of_scMap_eq`, `theorem3_fertility_perm123`,
  `isFertilityNumber_perm123`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_05378

/-! ### 1. Target permutations for $\sigma = 123$ and $\sigma = 321$ -/

/-- Target permutation $\pi = n(n-1)\cdots 21(n+1) \in S_{n+1}$ for $\sigma = 123$ in Theorem 3.7
(`proofs.tex:8, 76`), reversing `0, \dots, n - 1` and fixing `Fin.last n`. -/
def targetPerm123 (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if i.val < n then ⟨n - 1 - i.val, by omega⟩ else Fin.last n
  invFun i := if i.val < n then ⟨n - 1 - i.val, by omega⟩ else Fin.last n
  left_inv i := by have := i.isLt; ext; dsimp only; split_ifs <;> simp at * <;> omega
  right_inv i := by have := i.isLt; ext; dsimp only; split_ifs <;> simp at * <;> omega

theorem targetPerm123_def (n : ℕ) (i : Fin (n + 1)) :
    targetPerm123 n i = if i.val < n then ⟨n - 1 - i.val, by omega⟩ else Fin.last n := by rfl

@[simp] theorem targetPerm123_apply_of_lt {n : ℕ} {i : Fin (n + 1)} (hi : i.val < n) :
    targetPerm123 n i = ⟨n - 1 - i.val, by omega⟩ := by simp [targetPerm123_def, hi]

@[simp] theorem targetPerm123_last (n : ℕ) :
    targetPerm123 n (Fin.last n) = Fin.last n := by simp [targetPerm123_def]

/-- Explicit one-line word of `targetPerm123 n`: `[n - 1, ..., 1, 0, n]` in `Fin (n + 1)`. -/
theorem toWord_targetPerm123 (n : ℕ) :
    (targetPerm123 n).toWord = ((List.finRange n).map Fin.castSucc).reverse ++ [Fin.last n] := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  rw [Equiv.Perm.getElem_toWord]
  by_cases hi : i < n
  · rw [targetPerm123_apply_of_lt hi, List.getElem_append_left (by simp; omega)]; ext; simp
  · have hlast : (⟨i, (targetPerm123 n).length_toWord ▸ h₁⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp at h₁ ⊢; omega
    rw [hlast, targetPerm123_last, List.getElem_append_right (by simp; omega)]
    simp [show i - n = 0 by simp at h₁; omega]

/-- Target permutation $\mathrm{comp}(\pi) = 234\cdots n(n+1)1 \in S_{n+1}$ for $\sigma = 321$
(`proofs.tex:10, 72`). -/
def targetPerm321 (n : ℕ) : Equiv.Perm (Fin (n + 1)) := permComp (targetPerm123 n)

theorem targetPerm321_def (n : ℕ) : targetPerm321 n = permComp (targetPerm123 n) := by rfl

@[simp] theorem targetPerm321_apply_of_lt {n : ℕ} {i : Fin (n + 1)} (hi : i.val < n) :
    targetPerm321 n i = ⟨i.val + 1, by omega⟩ := by
  rw [targetPerm321_def, permComp_apply, targetPerm123_apply_of_lt hi]
  ext; simp [Fin.val_rev]; omega

@[simp] theorem targetPerm321_last (n : ℕ) : targetPerm321 n (Fin.last n) = 0 := by
  rw [targetPerm321_def, permComp_apply, targetPerm123_last]; ext; simp

/-- Explicit one-line word of `targetPerm321 n`: `[1, 2, ..., n, 0]` in `Fin (n + 1)`. -/
theorem toWord_targetPerm321 (n : ℕ) :
    (targetPerm321 n).toWord = (List.finRange n).map Fin.succ ++ [0] := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  rw [Equiv.Perm.getElem_toWord]
  by_cases hi : i < n
  · rw [targetPerm321_apply_of_lt hi, List.getElem_append_left (by simp; omega)]; ext; simp
  · have hlast : (⟨i, (targetPerm321 n).length_toWord ▸ h₁⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp at h₁ ⊢; omega
    rw [hlast, targetPerm321_last, List.getElem_append_right (by simp; omega)]
    simp [show i - n = 0 by simp at h₁; omega]

/-! ### 2. Explicit `CRO`-indexed preimage family `preimage123` -/

/-- Explicit preimage $\tau^{(m)} = (n+1)n\cdots(n-m+1)12\cdots(n-m) \in S_{n+1}$ of
`targetPerm123 n` under $\mathrm{SC}_{123}$ with $\mathrm{CRO} = m$ (`proofs.tex:90, 93-99`). -/
def preimage123 (n : ℕ) (m : Fin n) : Equiv.Perm (Fin (n + 1)) where
  toFun j := if j.val ≤ m.val then ⟨n - j.val, by omega⟩ else ⟨j.val - (m.val + 1), by omega⟩
  invFun v :=
    if h : v.val < n - m.val then ⟨v.val + m.val + 1, by omega⟩ else ⟨n - v.val, by omega⟩
  left_inv j := by
    have := m.isLt; have := j.isLt
    ext; dsimp only; by_cases hj : j.val ≤ m.val <;> simp [hj] <;> split_ifs with h <;>
      simp at h ⊢ <;> omega
  right_inv v := by
    have := m.isLt; have := v.isLt; ext; dsimp only; split_ifs <;> simp at * <;> omega

theorem preimage123_def (n : ℕ) (m : Fin n) (j : Fin (n + 1)) :
    preimage123 n m j =
      if j.val ≤ m.val then ⟨n - j.val, by omega⟩ else ⟨j.val - (m.val + 1), by omega⟩ := by rfl

@[simp] theorem preimage123_zero (n : ℕ) (m : Fin n) : preimage123 n m 0 = Fin.last n := by
  rw [preimage123_def]; ext; simp

theorem preimage123_apply_of_le {n : ℕ} (m : Fin n) {j : Fin (n + 1)} (hj : j.val ≤ m.val) :
    preimage123 n m j = ⟨n - j.val, by omega⟩ := by simp [preimage123_def, hj]

theorem preimage123_apply_of_gt {n : ℕ} (m : Fin n) {j : Fin (n + 1)} (hj : m.val < j.val) :
    preimage123 n m j = ⟨j.val - (m.val + 1), by omega⟩ := by
  rw [preimage123_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr hj)

/-- Explicit word decomposition of `preimage123 n m` into `Fin.last n`, descending prefix
`[n - 1, ..., n - m]`, and ascending suffix `[0, 1, ..., n - m - 1]`. -/
theorem toWord_preimage123 (n : ℕ) (m : Fin n) :
    (preimage123 n m).toWord =
      Fin.last n :: (((List.finRange n).map Fin.castSucc).reverse.take m.val ++
        ((List.finRange n).map Fin.castSucc).take (n - m.val)) := by
  have hm := m.isLt
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  rw [Equiv.Perm.getElem_toWord]
  cases i with
  | zero =>
    have h0 : (⟨0, (preimage123 n m).length_toWord ▸ h₁⟩ : Fin (n + 1)) = 0 := rfl
    simp [h0]
  | succ k =>
    simp only [List.getElem_cons_succ]
    by_cases hk : k < m.val
    · rw [preimage123_apply_of_le m (by simp; omega), List.getElem_append_left (by simp; omega)]
      ext; simp; omega
    · rw [preimage123_apply_of_gt m (by simp; omega), List.getElem_append_right (by simp; omega)]
      ext; simp

/-- Distinct `CRO` indices `m : Fin n` yield distinct permutations `preimage123 n m`. -/
theorem preimage123_injective (n : ℕ) : Function.Injective (preimage123 n) := by
  intro m₁ m₂ h
  have hm₁ := m₁.isLt; have hm₂ := m₂.isLt
  let idx : Fin (n + 1) := ⟨m₁.val + 1, by omega⟩
  have heval := congrArg (fun π ↦ (π idx).val) h
  rw [preimage123_apply_of_gt m₁ (by simp [idx])] at heval
  by_cases hle : m₁.val + 1 ≤ m₂.val
  · rw [preimage123_apply_of_le m₂ hle] at heval; simp [idx] at heval; omega
  · rw [preimage123_apply_of_gt m₂ (by simp [idx]; omega)] at heval
    simp [idx] at heval; ext; omega

/-! ### 3. Forward execution of $\mathrm{SC}_{123}$ on `preimage123` -/

private lemma croAux_and_runState_of_pairwise_lt {α : Type*} [LinearOrder α] {a : α}
    (asc s outRev : List α) (hpw : List.Pairwise (· < ·) (a :: asc)) :
    croAux PatternPerm.perm123 asc (a :: s) = 0 ∧
      runState PatternPerm.perm123 asc (a :: s) outRev =
        outRev.reverse ++ asc.reverse ++ (a :: s) := by
  induction asc generalizing a s outRev with
  | nil => simp [runState_nil]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hax, hpw_xs⟩
    have hlt : a < x := hax x List.mem_cons_self
    have hnot : ¬ List.HasConsecutiveTop PatternPerm.perm123 x (a :: s) := by
      cases s with
      | nil => exact List.hasConsecutiveTop_of_length_lt (by simp [PatternPerm.size_perm123])
      | cons b s' =>
        exact fun h ↦ lt_asymm hlt ((List.hasConsecutiveTop_perm123_iff _ _ _ _).mp h).1
    rw [croAux_cons_cons_neg _ hnot, runState_cons_cons_neg _ hnot]
    obtain ⟨hc, hr⟩ := ih (a := x) (a :: s) outRev hpw_xs
    exact ⟨hc, by rw [hr]; simp [List.append_assoc]⟩

private lemma croAux_and_runState_desc_step {α : Type*} [LinearOrder α] {M top d : α}
    (inp outRev : List α) (hd : d < top) (htop : top < M) :
    croAux PatternPerm.perm123 (d :: inp) [top, M] =
      1 + croAux PatternPerm.perm123 inp [d, M] ∧
      runState PatternPerm.perm123 (d :: inp) [top, M] outRev =
        runState PatternPerm.perm123 inp [d, M] (top :: outRev) := by
  have hpos := (List.hasConsecutiveTop_perm123_iff d top M []).mpr ⟨hd, htop⟩
  have hneg : ¬ List.HasConsecutiveTop PatternPerm.perm123 d [M] :=
    List.hasConsecutiveTop_of_length_lt (by simp [PatternPerm.size_perm123])
  rw [croAux_cons_cons_pos _ hpos, croAux_cons_cons_neg _ hneg,
    runState_cons_cons_pos _ hpos, runState_cons_cons_neg _ hneg]
  exact ⟨rfl, rfl⟩

private lemma croAux_and_runState_of_pairwise_gt {α : Type*} [LinearOrder α] {M top x₀ : α}
    (ds inp outRev : List α) (htop : top < M)
    (hpw : List.Pairwise (· > ·) (top :: (ds ++ [x₀]))) :
    croAux PatternPerm.perm123 (ds ++ x₀ :: inp) [top, M] =
      (ds.length + 1) + croAux PatternPerm.perm123 inp [x₀, M] ∧
      runState PatternPerm.perm123 (ds ++ x₀ :: inp) [top, M] outRev =
        runState PatternPerm.perm123 inp [x₀, M] ((top :: ds).reverse ++ outRev) := by
  induction ds generalizing top outRev with
  | nil =>
    simpa using croAux_and_runState_desc_step inp outRev
      ((List.pairwise_cons.mp hpw).1 x₀ List.mem_cons_self) htop
  | cons d ds' ih =>
    simp only [List.cons_append] at hpw ⊢
    rcases List.pairwise_cons.mp hpw with ⟨htop_gt, hpw'⟩
    have hd_lt : d < top := htop_gt d List.mem_cons_self
    obtain ⟨hc, hr⟩ := croAux_and_runState_desc_step (ds' ++ x₀ :: inp) outRev hd_lt htop
    obtain ⟨hc', hr'⟩ := ih (top := d) (top :: outRev) (hd_lt.trans htop) hpw'
    exact ⟨by rw [hc, hc']; simp; omega, by rw [hr, hr']; simp [List.append_assoc]⟩

private lemma pairwise_lt_map_castSucc_finRange (n : ℕ) :
    List.Pairwise (· < ·) ((List.finRange n).map (Fin.castSucc : Fin n → Fin (n + 1))) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa [Fin.lt_def] using hij

private lemma preimage123_eval (n : ℕ) (m : Fin n) :
    croCount PatternPerm.perm123 (preimage123 n m) = m.val ∧
      (scMap PatternPerm.perm123 (preimage123 n m)).toWord = (targetPerm123 n).toWord := by
  have hm := m.isLt
  set L := (List.finRange n).map (Fin.castSucc : Fin n → Fin (n + 1))
  have hpwL : List.Pairwise (· < ·) L := pairwise_lt_map_castSucc_finRange n
  rw [croCount_def, listCroCount_def, toWord_scMap, ← runState_init, toWord_preimage123,
    toWord_targetPerm123]
  change croAux PatternPerm.perm123
      (Fin.last n :: (L.reverse.take m.val ++ L.take (n - m.val))) [] = m.val ∧
    runState PatternPerm.perm123
      (Fin.last n :: (L.reverse.take m.val ++ L.take (n - m.val))) [] [] =
      L.reverse ++ [Fin.last n]
  rw [croAux_cons_nil, runState_cons_nil]
  have hasc_len : (L.take (n - m.val)).length = n - m.val := by simp [L]
  cases hasc : L.take (n - m.val) with
  | nil => rw [hasc] at hasc_len; simp at hasc_len; omega
  | cons a₀ asc_tail =>
    have hpw_asc : List.Pairwise (· < ·) (a₀ :: asc_tail) :=
      hasc ▸ hpwL.sublist (List.take_sublist _ _)
    cases hm_val : m.val with
    | zero =>
      simp only [List.take_zero, List.nil_append]
      have hnot0 : ¬ List.HasConsecutiveTop PatternPerm.perm123 a₀ [Fin.last n] :=
        List.hasConsecutiveTop_of_length_lt (by simp [PatternPerm.size_perm123])
      rw [croAux_cons_cons_neg _ hnot0, runState_cons_cons_neg _ hnot0]
      obtain ⟨hc, hr⟩ := croAux_and_runState_of_pairwise_lt asc_tail [Fin.last n] [] hpw_asc
      have hasc_full : a₀ :: asc_tail = L := by
        rw [← hasc, hm_val, Nat.sub_zero, List.take_of_length_le (by simp [L])]
      refine ⟨hc, ?_⟩
      rw [hr]
      simpa [List.append_assoc] using congrArg (fun w ↦ w.reverse ++ [Fin.last n]) hasc_full
    | succ k =>
      have hdesc_len : (L.reverse.take (k + 1)).length = k + 1 := by simp [L]; omega
      cases hdesc : L.reverse.take (k + 1) with
      | nil => rw [hdesc] at hdesc_len; simp at hdesc_len
      | cons d₀ ds =>
        have hds_len : ds.length = k := by simpa [hdesc] using hdesc_len
        have ha₀_zero : a₀ = 0 := by
          have h0 := congrArg (fun w ↦ w[0]?) hasc
          simp [L, show 0 < n - m.val by omega] at h0; exact h0.symm
        subst ha₀_zero
        have hasc' : L.take (n - (k + 1)) = 0 :: asc_tail := hm_val ▸ hasc
        have hjoin : L.reverse = (d₀ :: ds) ++ (asc_tail.reverse ++ [0]) := by
          have h := (List.take_append_drop (k + 1) L.reverse).symm
          rwa [List.drop_reverse, show L.length = n by simp [L], hdesc, hasc',
            List.reverse_cons] at h
        have hd₀_lt : d₀ < Fin.last n := by
          have hd₀_mem : d₀ ∈ L := List.mem_reverse.mp (hjoin ▸ List.mem_cons_self)
          rcases List.mem_map.mp hd₀_mem with ⟨u, _, rfl⟩
          exact Fin.castSucc_lt_last u
        have hpw_desc : List.Pairwise (· > ·) (d₀ :: (ds ++ [0])) := by
          have hsub : (d₀ :: (ds ++ [0])).Sublist L.reverse := by
            rw [hjoin, ← List.cons_append]
            exact (List.sublist_append_right asc_tail.reverse [0]).append_left (d₀ :: ds)
          exact (List.pairwise_reverse.mpr hpwL).sublist hsub
        have hnot_d₀ : ¬ List.HasConsecutiveTop PatternPerm.perm123 d₀ [Fin.last n] :=
          List.hasConsecutiveTop_of_length_lt (by simp [PatternPerm.size_perm123])
        simp only [List.cons_append]
        rw [croAux_cons_cons_neg _ hnot_d₀, runState_cons_cons_neg _ hnot_d₀]
        obtain ⟨hc1, hr1⟩ := croAux_and_runState_of_pairwise_gt ds asc_tail [] hd₀_lt hpw_desc
        obtain ⟨hc2, hr2⟩ := croAux_and_runState_of_pairwise_lt asc_tail [Fin.last n]
          ((d₀ :: ds).reverse ++ []) hpw_asc
        refine ⟨by rw [hc1, hc2, hds_len], ?_⟩
        rw [hr1, hr2]
        simpa [List.append_assoc] using congrArg (fun w ↦ w ++ [Fin.last n]) hjoin.symm

/-- Every `preimage123 n m` (`m : Fin n`) maps to `targetPerm123 n` under $\mathrm{SC}_{123}$
(`proofs.tex:90-99`). -/
@[simp] theorem scMap_preimage123 (n : ℕ) (m : Fin n) :
    scMap PatternPerm.perm123 (preimage123 n m) = targetPerm123 n :=
  Equiv.Perm.toWord_injective (preimage123_eval n m).2

/-- `preimage123 n m` (`m : Fin n`) triggers exactly `m.val` `CRO` pops under $\mathrm{SC}_{123}$
(`proofs.tex:90-92`). -/
@[simp] theorem croCount_preimage123 (n : ℕ) (m : Fin n) :
    croCount PatternPerm.perm123 (preimage123 n m) = m.val :=
  (preimage123_eval n m).1

/-! ### 4. Uniqueness of the preimage for each `CRO` value (`proofs.tex:80-91`) -/

private lemma mem_drop_toWord_targetPerm123 {n i : ℕ} (hi : i < n) {u : Fin (n + 1)}
    (hu : u ∈ (targetPerm123 n).toWord.drop i) :
    u ≤ ⟨n - 1 - i, by omega⟩ ∨ u = Fin.last n := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hu
  rw [List.getElem_drop, Equiv.Perm.getElem_toWord] at hget
  have hik_lt : i + k < n + 1 := by simp at hk; omega
  by_cases hlt : i + k < n
  · left; rw [← hget, targetPerm123_apply_of_lt hlt, Fin.le_iff_val_le_val]; dsimp only; omega
  · right
    have heq : (⟨i + k, hik_lt⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
    rw [← hget, heq, targetPerm123_last]

private lemma reverse_drop_toWord_targetPerm123 {n m : ℕ} (hm : m ≤ n) :
    ((targetPerm123 n).toWord.drop m).reverse =
      Fin.last n :: ((List.finRange n).map Fin.castSucc).take (n - m) := by
  rw [toWord_targetPerm123, List.drop_append_of_le_length (by simp [hm]), List.drop_reverse]
  simp

private lemma perm123_croPop_step_eq {n : ℕ} {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm123 τ = targetPerm123 n) {i : ℕ}
    (hi : i < croCount PatternPerm.perm123 τ) (hi_n : i < n) :
    let st := stateAfterPops PatternPerm.perm123 i τ.toWord [] []
    ∃ (pushed : List (Fin (n + 1))) (x : Fin (n + 1)) (xs : List (Fin (n + 1))),
      st.1 = pushed ++ x :: xs ∧
        pushed.reverse ++ st.2.1 = [⟨n - 1 - i, by omega⟩, Fin.last n] ∧
        stateAfterPops PatternPerm.perm123 (i + 1) τ.toWord [] [] =
          (x :: xs, [Fin.last n], ⟨n - 1 - i, by omega⟩ :: st.2.2) := by
  set σ := PatternPerm.perm123
  set st := stateAfterPops σ i τ.toWord [] []
  have hτ0 : τ 0 = Fin.last n := by rw [lemma5_first_eq_last (by decide) hπ, targetPerm123_last]
  have hw0 : τ.toWord = Fin.last n :: ((List.finRange n).map fun j : Fin n ↦ τ j.succ) := by
    rw [← hτ0]; simp [Equiv.Perm.toWord_def, List.finRange_succ, List.map_map]
  obtain ⟨hcro, _⟩ := croAux_stateAfterPops σ (k := i) (inp := τ.toWord) (stack := []) []
    (Nat.le_of_lt hi)
  have hpos : 0 < croAux σ st.1 st.2.1 := by
    change croAux σ st.1 st.2.1 + i = croCount σ τ at hcro; omega
  obtain ⟨pushed, x, y, z, xs, s', hinp, hst_comb, htop, hst1⟩ :=
    exists_one_croPop_step (σ := σ) (by decide) st.2.2 hpos
  have hxyz : x < y ∧ y < z := (List.hasConsecutiveTop_perm123_iff x y z s').mp htop
  have hy_eq : y = ⟨n - 1 - i, by omega⟩ := by
    have hp := next_pop_outRev_eq σ τ ⟨i, by omega⟩; dsimp only at hp
    rw [hst1, hπ, targetPerm123_apply_of_lt (by simp; omega)] at hp
    exact (List.cons.inj hp).1
  have hcomb_eq : stackCombination st.2.1 st.1 = s'.reverse ++ z :: y :: x :: xs := by
    have hrev : st.2.1.reverse ++ pushed = (pushed.reverse ++ st.2.1).reverse := by simp
    rw [stackCombination_def, hinp, ← List.append_assoc, hrev, hst_comb]; simp [List.append_assoc]
  have hz_eq : z = Fin.last n := by
    have hperm := perm_stackCombination_drop σ (l := τ.toWord) (k := i) (by simp; omega)
    dsimp only at hperm; rw [← toWord_scMap, hπ] at hperm
    have hz_mem : z ∈ (targetPerm123 n).toWord.drop i :=
      hperm.mem_iff.mp (hcomb_eq ▸ List.mem_append_right _ List.mem_cons_self)
    rcases mem_drop_toWord_targetPerm123 hi_n hz_mem with hz_le | hz_last
    · exact absurd (lt_of_lt_of_le hxyz.2 (hy_eq ▸ hz_le)) (lt_irrefl y)
    · exact hz_last
  have hs'_nil : s' = [] := by
    obtain ⟨rest, hhead⟩ := head_stackCombination_stateAfterPops (σ := σ) (by decide) (Fin.last n)
      ((List.finRange n).map fun j : Fin n ↦ τ j.succ) (k := i) (by simp; omega)
    rw [← hw0] at hhead
    have hnd : (stackCombination st.2.1 st.1).Nodup :=
      (sublist_stackCombination_stateAfterPops σ i τ.toWord [] []).nodup
        (by simpa [stackCombination_def] using τ.nodup_toWord)
    rw [hcomb_eq, hz_eq] at hhead hnd
    cases hsr : s'.reverse with
    | nil => exact List.reverse_eq_nil_iff.mp hsr
    | cons a tl =>
      rw [hsr, List.cons_append] at hhead hnd
      have ha : a = Fin.last n := (List.cons.inj hhead).1; subst ha
      exact absurd (List.mem_append_right _ List.mem_cons_self) (List.nodup_cons.mp hnd).1
  rw [hy_eq, hz_eq, hs'_nil] at hst_comb hst1
  exact ⟨pushed, x, xs, hinp, hst_comb, by rw [stateAfterPops_add σ i 1, hst1]⟩

private lemma perm123_prefix_state_after_croPops {n : ℕ} {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm123 τ = targetPerm123 n) {k : ℕ} (hk1 : 1 ≤ k)
    (hk_cro : k ≤ croCount PatternPerm.perm123 τ) (hk_n : k < n) :
    let L := (List.finRange n).map (Fin.castSucc : Fin n → Fin (n + 1))
    let st := stateAfterPops PatternPerm.perm123 k τ.toWord [] []
    ∃ rem : List (Fin (n + 1)),
      τ.toWord = Fin.last n :: (L.reverse.take k ++ rem) ∧
        st.1 = rem ∧ st.2.1 = [Fin.last n] := by
  intro L
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have htake_step : ∀ (j : ℕ) (hj : j < n),
      L.reverse.take (j + 1) = L.reverse.take j ++ [⟨n - 1 - j, by omega⟩] := fun j hj ↦ by
    have hlt_len : j < L.reverse.length := by simp [L, hj]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt_len, Option.toList_some]
    congr 2; ext; simp [L]
  induction d with
  | zero =>
    obtain ⟨pushed, x, xs, hinp, hpush, hst1⟩ :=
      perm123_croPop_step_eq hπ (i := 0) (by omega) (by omega)
    simp only [stateAfterPops_zero, List.append_nil, Nat.sub_zero] at hinp hpush hst1
    have hp_eq : pushed = [Fin.last n, ⟨n - 1, by omega⟩] := by
      simpa using congrArg List.reverse hpush
    exact ⟨x :: xs, by rw [hinp, hp_eq, htake_step 0 (by omega)]; rfl, by rw [hst1], by rw [hst1]⟩
  | succ d ih =>
    obtain ⟨rem_prev, hword_prev, hinp_prev, hst_prev⟩ :=
      ih (Nat.le_add_left 1 d) (by omega) (by omega) htake_step
    obtain ⟨pushed, x, xs, hinp_step, hpush_step, hst_next⟩ :=
      perm123_croPop_step_eq hπ (i := d + 1) (by omega) (by omega)
    rw [hinp_prev] at hinp_step; rw [hst_prev] at hpush_step
    have hp_eq : pushed = [⟨n - 1 - (d + 1), by omega⟩] := by
      simpa using congrArg List.reverse
        (List.append_cancel_right hpush_step : pushed.reverse = [⟨n - 1 - (d + 1), by omega⟩])
    refine ⟨x :: xs, ?_, by rw [hst_next], by rw [hst_next]⟩
    rw [hword_prev, hinp_step, hp_eq, htake_step (d + 1) (by omega)]; simp [List.append_assoc]

/-- Every preimage $\tau$ of `targetPerm123 n` (`1 ≤ n`) under $\mathrm{SC}_{123}$ is uniquely
determined by `croCount PatternPerm.perm123 τ` as `preimage123 n ⟨croCount ..., _⟩`
(`proofs.tex:80-91`). -/
theorem eq_preimage123_croCount {n : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm123 τ = targetPerm123 n) :
    τ = preimage123 n ⟨croCount PatternPerm.perm123 τ,
      Nat.lt_of_le_of_lt (croCount_le_pred (by decide) hn τ) (by omega)⟩ := by
  set σ := PatternPerm.perm123
  set m := croCount σ τ
  have hm_def : croCount PatternPerm.perm123 τ = m := rfl
  have hm_lt : m < n := Nat.lt_of_le_of_lt (croCount_le_pred (σ := σ) (by decide) hn τ) (by omega)
  cases hm_eq : m with
  | zero =>
    have hrev_τ : permRev τ = targetPerm123 n := (scMap_of_croCount_eq_zero σ hm_eq).symm.trans hπ
    have hrev_p : permRev (preimage123 n ⟨0, hn⟩) = targetPerm123 n :=
      (scMap_of_croCount_eq_zero σ (croCount_preimage123 n ⟨0, hn⟩)).symm.trans
        (scMap_preimage123 n ⟨0, hn⟩)
    have hτ_eq : τ = preimage123 n ⟨0, hn⟩ := by
      rw [← permRev_permRev τ, hrev_τ, ← hrev_p, permRev_permRev]
    refine hτ_eq.trans ?_; congr 1; ext; exact (hm_def.trans hm_eq).symm
  | succ d =>
    obtain ⟨rem, hword, hinp, hstack⟩ := perm123_prefix_state_after_croPops hπ (k := d + 1)
      (Nat.le_add_left 1 d) (by omega) (by omega)
    have hlem2 := congrArg List.reverse (lemma2_drop_croCount σ τ)
    simp only [← hm_eq] at hword hinp hstack
    rw [hπ, List.reverse_reverse, reverse_drop_toWord_targetPerm123 (Nat.le_of_lt hm_lt),
      stackCombination_def, hstack, hinp] at hlem2
    have hrem : rem = ((List.finRange n).map Fin.castSucc).take (n - m) := by
      simpa using hlem2.symm
    exact Equiv.Perm.toWord_injective (by rw [hword, hrem, toWord_preimage123])

/-- Existence and uniqueness of the `CRO` index `m : Fin n` characterizing any preimage $\tau$ of
`targetPerm123 n` under $\mathrm{SC}_{123}$ (`proofs.tex:81, 89-91`). -/
theorem eq_preimage123_of_scMap_eq {n : ℕ} (hn : 1 ≤ n) {τ : Equiv.Perm (Fin (n + 1))}
    (hπ : scMap PatternPerm.perm123 τ = targetPerm123 n) :
    ∃! m : Fin n, τ = preimage123 n m :=
  ⟨⟨croCount PatternPerm.perm123 τ,
      Nat.lt_of_le_of_lt (croCount_le_pred (by decide) hn τ) (by omega)⟩,
    eq_preimage123_croCount hn hπ,
    fun _ hm ↦ preimage123_injective n (hm.symm.trans (eq_preimage123_croCount hn hπ))⟩

/-- Exact preimage set $\mathrm{SC}_{123}^{-1}(\pi)$ of `targetPerm123 n` (`proofs.tex:92-99`). -/
theorem filter_scMap_eq_targetPerm123 {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin (n + 1)) ↦
      scMap PatternPerm.perm123 τ = targetPerm123 n) = Finset.univ.image (preimage123 n) := by
  ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun hπ ↦ ⟨_, (eq_preimage123_croCount hn hπ).symm⟩,
    fun ⟨m, hm⟩ ↦ hm ▸ scMap_preimage123 n m⟩

/-! ### 5. Main theorems for $\sigma = 123$ and $\sigma = 321$ -/

/-- **Theorem 3.7** (`proofs.tex:73-77`): for every `n ≥ 1`, the fertility of
$\pi = n(n-1)\cdots 21(n+1) \in S_{n+1}$ (`targetPerm123 n`) under $\mathrm{SC}_{123}$ is `n`. -/
theorem theorem3_fertility_perm123 {n : ℕ} (hn : 1 ≤ n) :
    fertility PatternPerm.perm123 (targetPerm123 n) = n := by
  rw [fertility_eq_card_filter, filter_scMap_eq_targetPerm123 hn,
    Finset.card_image_of_injective _ (preimage123_injective n), Finset.card_univ, Fintype.card_fin]

/-- **Complement Corollary to Theorem 3.7** (`proofs.tex:10, 72`): for every `n ≥ 1`, the fertility
of $\mathrm{comp}(\pi) = 234\cdots n(n+1)1 \in S_{n+1}$ (`targetPerm321 n`) under
$\mathrm{SC}_{321}$ is `n`. -/
theorem fertility_targetPerm321 {n : ℕ} (hn : 1 ≤ n) :
    fertility PatternPerm.perm321 (targetPerm321 n) = n := by
  rw [targetPerm321_def, ← PatternPerm.complement_perm123]
  exact cor1_fertility_permComp (theorem3_fertility_perm123 hn)

/-- Every positive integer `f ≥ 1` is a fertility number for $\mathrm{SC}_{123}$
(`proofs.tex:8, 72`, `introduction.tex:13-15`). -/
theorem isFertilityNumber_perm123 {f : ℕ} (hf : 1 ≤ f) :
    IsFertilityNumber PatternPerm.perm123 f :=
  (isFertilityNumber_iff _ _).mpr ⟨f + 1, Nat.succ_pos f, targetPerm123 f,
    theorem3_fertility_perm123 hf⟩

/-- Every positive integer `f ≥ 1` is a fertility number for $\mathrm{SC}_{321}$
(`proofs.tex:10, 72`, `introduction.tex:13-15`). -/
theorem isFertilityNumber_perm321 {f : ℕ} (hf : 1 ≤ f) :
    IsFertilityNumber PatternPerm.perm321 f :=
  PatternPerm.complement_perm123 ▸ isFertilityNumber_complement (isFertilityNumber_perm123 hf)

end Papers.arxiv_2408_05378
