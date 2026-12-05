module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Miklós Bóna and Boris Pittel,
"Counting pairs of cycles whose product is a permutation with restricted cycle lengths",
arXiv:2407.10024 (v1), https://arxiv.org/abs/2407.10024. Original paper copyright (c) 2024
Miklós Bóna, Boris Pittel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2407_10024/README.md.
-/

public import Papers.arxiv_2407_10024.BlockTranspositionSorting

import PaperLib.Combinatorics.PlanePermutation.Basic

/-!
# Christie's Block-Interchange Distance Theorem and Separation from Block Transpositions

This module formalizes Section 4 of Miklós Bóna and Boris Pittel, *Counting pairs of cycles whose
product is a permutation with restricted cycle lengths* (`arXiv:2407.10024v1`):

1. **Lower bound on block-interchange sorting distance**: each block interchange changes
   $\nu(C(u))$ by at most $2$, yielding $N + 1 \le \nu(C(u)) + 2 \, \mathrm{bid}(u)$.
2. **Christie's greedy cycle-splitting step and exact formula**: every non-identity permutation
   $u \in \mathfrak{S}_N$ admits a block interchange increasing $\nu(C(u))$ by $2$, proving
   $\mathrm{bid}(u) = (N + 1 - \nu(C(u))) / 2$.
3. **Strict separation from block transposition distance**: whenever $C(u)$ contains at least one
   even-length cycle, $\mathrm{bid}(u) < \mathrm{btd}(u)$.
4. **Concrete $\mathfrak{S}_3$ benchmark**: explicit verification on `Fin.revPerm`.

## Main declarations

* `Papers.arxiv_2407_10024.add_two_mul_bid_ge_succ`: subtraction-free lower bound
  $N + 1 \le \nu(C(u)) + 2 \, \mathrm{bid}(u)$.
* `Papers.arxiv_2407_10024.exists_isBlockInterchange_totalCycleCount_add_two`: Christie's greedy
  cycle-splitting step increasing $\nu(C(u))$ by $2$.
* `Papers.arxiv_2407_10024.two_mul_bid_add_totalCycleCount_eq`,
  `Papers.arxiv_2407_10024.bid_eq_sub_totalCycleCount_div_two`,
  `Papers.arxiv_2407_10024.bid_eq_half_sub_totalCycleCount`: Christie's block-interchange sorting
  theorem $\mathrm{bid}(u) = (N + 1 - \nu(C(u))) / 2$.
* `Papers.arxiv_2407_10024.bid_lt_btd_of_exists_even_cycle`,
  `Papers.arxiv_2407_10024.bid_ne_btd_of_exists_even_cycle`: strict separation
  $\mathrm{bid}(u) < \mathrm{btd}(u)$ when $C(u)$ has an even cycle.
* `Papers.arxiv_2407_10024.revPerm_three_sorting_benchmarks`: $\mathfrak{S}_3$ benchmark on
  `Fin.revPerm`.

## Source correspondence

* `main.tex` (Section 4):
  - Christie's block-interchange theorem:
    `Papers.arxiv_2407_10024.bid_eq_half_sub_totalCycleCount`.
  - Strict separation when $C(u)$ has an even cycle:
    `Papers.arxiv_2407_10024.bid_lt_btd_of_exists_even_cycle`,
    `Papers.arxiv_2407_10024.bid_ne_btd_of_exists_even_cycle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10024

/-! ### 1. Christie's block-interchange theorem and separation from block transpositions -/

private def rotIdx (N t : ℕ) : ℕ := if t < N then t + 1 else 0

private lemma finRotate_succ_val {N : ℕ} (x : Fin (N + 1)) :
    (finRotate (N + 1) x).val = rotIdx N x.val := by
  rw [coe_finRotate]; dsimp only [rotIdx]
  by_cases hx : x = Fin.last N
  · subst hx; simp
  · simp [hx, Fin.val_lt_last hx]

private lemma totalCycleCount_mul_swap_le {M : ℕ} (σ : Equiv.Perm (Fin M)) (a b : Fin M) :
    totalCycleCount (σ * Equiv.swap a b) ≤ totalCycleCount σ + 1 := by
  have h := (σ * Equiv.swap a b).orbitCount_le_orbitCount_mul_swap_add_one a b
  rwa [mul_assoc, Equiv.swap_mul_self, mul_one, ← totalCycleCount_eq_orbitCount,
    ← totalCycleCount_eq_orbitCount] at h

private lemma totalCycleCount_christieMap_mul_prod_le {N : ℕ} (u : Equiv.Perm (Fin N))
    {L : List (Equiv.Perm (Fin N))} (hL : ∀ τ ∈ L, IsBlockInterchange τ) :
    totalCycleCount (christieMap (u * L.prod)) ≤
      totalCycleCount (christieMap u) + 2 * L.length := by
  induction L generalizing u with
  | nil => simp
  | cons τ L ih =>
    rw [List.prod_cons, ← mul_assoc, List.length_cons]
    obtain ⟨i₁, j₁, i₂, j₂, h, hτ_eq⟩ := isBlockInterchange_iff.mp (hL τ (by simp))
    have hstep : totalCycleCount (christieMap (u * τ)) ≤ totalCycleCount (christieMap u) + 2 := by
      rw [hτ_eq, christieMap_mul_blockInterchangePerm h]
      have h₁ := totalCycleCount_mul_swap_le (christieMap u)
        (liftPermSucc u (finRotate (N + 1) ⟨j₁, by omega⟩))
        (liftPermSucc u (finRotate (N + 1) ⟨j₂, by omega⟩))
      have h₂ := totalCycleCount_mul_swap_le
        (christieMap u * Equiv.swap (liftPermSucc u (finRotate (N + 1) ⟨j₁, by omega⟩))
          (liftPermSucc u (finRotate (N + 1) ⟨j₂, by omega⟩)))
        (liftPermSucc u (finRotate (N + 1) ⟨i₁, by omega⟩))
        (liftPermSucc u (finRotate (N + 1) ⟨i₂, by omega⟩))
      omega
    have hih := ih (u * τ) (fun σ hσ ↦ hL σ (List.mem_cons_of_mem _ hσ))
    omega

/-- Subtraction-free lower bound on block interchange distance:
$N + 1 \le \nu(C(u)) + 2 \, \mathrm{bid}(u)$ for every $u \in \mathfrak{S}_N$. -/
theorem add_two_mul_bid_ge_succ {N : ℕ} (u : Equiv.Perm (Fin N)) :
    N + 1 ≤ totalCycleCount (christieMap u) + 2 * bid u := by
  rw [bid_def]
  obtain ⟨L, hlen, hL, h1⟩ := exists_list_bidDist u 1
  have hle := totalCycleCount_christieMap_mul_prod_le u hL
  rwa [← h1, christieMap_one, totalCycleCount_one, hlen] at hle

private def framedVal {N : ℕ} (u : Equiv.Perm (Fin N)) (c : ℕ) : ℕ :=
  if h0 : c = 0 then 0
  else if hc : c ≤ N then (u ⟨c - 1, by omega⟩).val + 1
  else N + 1

private lemma liftPermSucc_val_eq_framedVal {N : ℕ} (u : Equiv.Perm (Fin N)) (t : Fin (N + 1)) :
    (liftPermSucc u t).val = framedVal u t.val := by
  refine Fin.cases (by simp [framedVal]) (fun m ↦ ?_) t
  have hm : m.val + 1 ≤ N := m.isLt; simp [framedVal, hm]

private lemma liftPermSucc_finRotate_val {N : ℕ} (u : Equiv.Perm (Fin N)) (t : Fin (N + 1)) :
    (liftPermSucc u (finRotate (N + 1) t)).val =
      if t.val < N then framedVal u (t.val + 1) else 0 := by
  by_cases ht : t.val < N
  · have hrot : finRotate (N + 1) t = ⟨t.val + 1, by omega⟩ := by
      ext; rw [finRotate_succ_val]; dsimp only [rotIdx]; rw [ite_eq_left ht]
    rw [hrot, liftPermSucc_val_eq_framedVal, ite_eq_left ht]
  · have hrot : finRotate (N + 1) t = 0 := by
      ext; rw [finRotate_succ_val]; dsimp only [rotIdx]; rw [ite_eq_right ht, Fin.val_zero]
    rw [hrot, liftPermSucc_zero, Fin.val_zero, ite_eq_right ht]

/-- **Christie's greedy cycle-splitting step**: every non-identity permutation
$u \in \mathfrak{S}_N$ admits a block interchange $\tau$ increasing $\nu(C(u))$ by $2$. -/
theorem exists_isBlockInterchange_totalCycleCount_add_two {N : ℕ} {u : Equiv.Perm (Fin N)}
    (hu : u ≠ 1) :
    ∃ τ : Equiv.Perm (Fin N), IsBlockInterchange τ ∧
      totalCycleCount (christieMap (u * τ)) = totalCycleCount (christieMap u) + 2 := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < N, (u ⟨m, hm⟩).val ≠ m := by
    by_contra! hall; exact hu (by ext ⟨m, hm⟩; exact hall m hm)
  let i₁ := Nat.find hex
  obtain ⟨hi₁_lt, hi₁_ne⟩ := Nat.find_spec hex
  have hi₁_fix : ∀ m < i₁, ∀ hm : m < N, (u ⟨m, hm⟩).val = m := fun m hm_lt hmN ↦ by
    by_contra hne; exact Nat.find_min hex hm_lt ⟨hmN, hne⟩
  have hframed_fix : ∀ c ≤ i₁, framedVal u c = c := fun c hc ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [framedVal]
    · rw [framedVal, dite_eq_right hc0, dite_eq_left (by omega : c ≤ N),
        hi₁_fix (c - 1) (by omega) (by omega)]; omega
  let idx_i₂ : Fin N := u.symm ⟨i₁, hi₁_lt⟩
  let i₂ : ℕ := idx_i₂.val
  have hi₂_lt : i₂ < N := idx_i₂.isLt
  have hui₂ : (u ⟨i₂, hi₂_lt⟩).val = i₁ := by change (u (u.symm ⟨i₁, hi₁_lt⟩)).val = i₁; simp
  have hi₁_lt_i₂ : i₁ < i₂ := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · exact hi₁_ne (by simpa [heq] using hui₂)
    · have := hi₁_fix i₂ hlt hi₂_lt; omega
  have hframed_i₂ : framedVal u (i₂ + 1) = i₁ + 1 := by
    simp [framedVal, show i₂ + 1 ≤ N by omega, hui₂]
  let I : Finset ℕ := Finset.Icc (i₁ + 1) i₂
  obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ :=
    Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (by omega) : I.Nonempty) (framedVal u)
  have hj₁_bounds : i₁ + 1 ≤ j₁ ∧ j₁ ≤ i₂ := Finset.mem_Icc.mp hj₁_mem
  have hj₁_max : ∀ c ∈ I, framedVal u c ≤ framedVal u j₁ := fun c hc ↦
    hj₁_eq ▸ Finset.le_sup' (framedVal u) hc
  have hj₁_sub_lt : j₁ - 1 < N := by omega
  set y : ℕ := framedVal u j₁
  have hy_def : y = (u ⟨j₁ - 1, hj₁_sub_lt⟩).val + 1 := by
    dsimp only [y]; rw [framedVal, dite_eq_right (by omega), dite_eq_left (by omega)]
  have hy_le_N : y ≤ N := by have := (u ⟨j₁ - 1, hj₁_sub_lt⟩).isLt; omega
  have hy_gt : i₁ + 1 < y := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with hy_eq | hy_lt
    · have hu_eq : u ⟨j₁ - 1, hj₁_sub_lt⟩ = u ⟨i₂, hi₂_lt⟩ := Fin.ext (by omega)
      have hj_eq : j₁ - 1 = i₂ := Fin.ext_iff.mp (u.injective hu_eq); omega
    · have hy_sub_lt : y - 1 < N := by omega
      have hfix : (u ⟨y - 1, hy_sub_lt⟩).val = y - 1 := hi₁_fix (y - 1) (by omega) hy_sub_lt
      have hu_eq : u ⟨j₁ - 1, hj₁_sub_lt⟩ = u ⟨y - 1, hy_sub_lt⟩ := Fin.ext (by omega)
      have hj_eq : j₁ - 1 = y - 1 := Fin.ext_iff.mp (u.injective hu_eq); omega
  have hj₂_ex : ∃ j₂ : ℕ, ∃ hj₂ : j₂ ≤ N, i₂ < j₂ ∧
      liftPermSucc u (finRotate (N + 1) ⟨j₂, by omega⟩) =
        finRotate (N + 1) (liftPermSucc u ⟨j₁, by omega⟩) := by
    by_cases hyN : y < N
    · let m₁ := (u.symm ⟨y, hyN⟩).val
      have hm₁_lt : m₁ < N := (u.symm ⟨y, hyN⟩).isLt
      have hum₁ : (u ⟨m₁, hm₁_lt⟩).val = y := by change (u (u.symm ⟨y, hyN⟩)).val = y; simp
      have hfr_m₁ : framedVal u (m₁ + 1) = y + 1 := by
        simp [framedVal, show m₁ + 1 ≤ N by omega, hum₁]
      have hi₂_lt_m₁ : i₂ < m₁ := by
        by_contra hle
        have hnot_le_i₁ : ¬ m₁ + 1 ≤ i₁ := fun hc ↦ by have := hframed_fix (m₁ + 1) hc; omega
        have hnot_eq_i₂ : m₁ ≠ i₂ := fun hc ↦ by rw [hc, hframed_i₂] at hfr_m₁; omega
        have := hj₁_max (m₁ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
      refine ⟨m₁, Nat.le_of_lt hm₁_lt, hi₂_lt_m₁, Fin.ext ?_⟩
      rw [liftPermSucc_finRotate_val, Fin.val_mk, ite_eq_left hm₁_lt, hfr_m₁, finRotate_succ_val,
        liftPermSucc_val_eq_framedVal, Fin.val_mk, show framedVal u j₁ = y from rfl]
      dsimp only [rotIdx]; rw [ite_eq_left hyN]
    · have hy_eq_N : y = N := by omega
      refine ⟨N, le_rfl, hi₂_lt, Fin.ext ?_⟩
      rw [liftPermSucc_finRotate_val, Fin.val_mk, ite_eq_right (Nat.lt_irrefl N),
        finRotate_succ_val, liftPermSucc_val_eq_framedVal, Fin.val_mk,
        show framedVal u j₁ = y from rfl, hy_eq_N]
      dsimp only [rotIdx]; rw [ite_eq_right (Nat.lt_irrefl N)]
  obtain ⟨j₂, hj₂_le_N, hi₂_lt_j₂, hf_t₄⟩ := hj₂_ex
  have hbounds : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N :=
    ⟨by omega, hj₁_bounds.2, hi₂_lt_j₂, hj₂_le_N⟩
  refine ⟨blockInterchangePerm N i₁ j₁ i₂ j₂ hbounds,
    isBlockInterchange_iff.mpr ⟨i₁, j₁, i₂, j₂, hbounds, rfl⟩, ?_⟩
  let f : Fin (N + 1) → Fin (N + 1) := fun t ↦ liftPermSucc u (finRotate (N + 1) t)
  have hf_inj : Function.Injective f :=
    (liftPermSucc u).injective.comp (finRotate (N + 1)).injective
  let t₁ : Fin (N + 1) := ⟨i₁, by omega⟩
  let t₂ : Fin (N + 1) := ⟨j₁, by omega⟩
  let t₃ : Fin (N + 1) := ⟨i₂, by omega⟩
  let t₄ : Fin (N + 1) := ⟨j₂, by omega⟩
  have hπ_t₂ : christieMap u (f t₂) = f t₄ :=
    (christieMap_apply_liftPermSucc_finRotate u t₂).trans hf_t₄.symm
  have hπ_t₁ : christieMap u (f t₁) = f t₃ := by
    rw [christieMap_apply_liftPermSucc_finRotate]; ext
    rw [finRotate_succ_val, liftPermSucc_val_eq_framedVal, Fin.val_mk, hframed_fix i₁ le_rfl,
      liftPermSucc_finRotate_val, Fin.val_mk, ite_eq_left hi₂_lt, hframed_i₂]
    dsimp only [rotIdx]; rw [ite_eq_left hi₁_lt]
  have hne_24 : f t₂ ≠ f t₄ := hf_inj.ne fun hc ↦ by
    have hv := Fin.ext_iff.mp hc; dsimp only [t₂, t₄] at hv; omega
  have hne_13 : f t₁ ≠ f t₃ := hf_inj.ne fun hc ↦ by
    have hv := Fin.ext_iff.mp hc; dsimp only [t₁, t₃] at hv; omega
  have hne_12 : f t₁ ≠ f t₂ := hf_inj.ne fun hc ↦ by
    have hv := Fin.ext_iff.mp hc; dsimp only [t₁, t₂] at hv; omega
  have hne_14 : f t₁ ≠ f t₄ := hf_inj.ne fun hc ↦ by
    have hv := Fin.ext_iff.mp hc; dsimp only [t₁, t₄] at hv; omega
  set π := christieMap u
  set π₁ := π * Equiv.swap (f t₂) (f t₄)
  have horb₁ : TauCeti.orbitCount π₁ = TauCeti.orbitCount π + 1 :=
    TauCeti.orbitCount_mul_swap_of_sameCycle hne_24 ⟨1, by simpa using hπ_t₂⟩
  have hπ₁_t₁ : π₁ (f t₁) = f t₃ := by
    simp only [π₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_12 hne_14, hπ_t₁]
  have horb₂ : TauCeti.orbitCount (π₁ * Equiv.swap (f t₁) (f t₃)) = TauCeti.orbitCount π₁ + 1 :=
    TauCeti.orbitCount_mul_swap_of_sameCycle hne_13 ⟨1, by simpa using hπ₁_t₁⟩
  rw [totalCycleCount_eq_orbitCount, totalCycleCount_eq_orbitCount,
    christieMap_mul_blockInterchangePerm hbounds u]
  exact horb₂.trans (congrArg (· + 1) horb₁)

private lemma two_mul_bid_add_totalCycleCount_le {N : ℕ} (u : Equiv.Perm (Fin N)) :
    2 * bid u + totalCycleCount (christieMap u) ≤ N + 1 := by
  suffices ∀ d : ℕ, ∀ v : Equiv.Perm (Fin N),
      N + 1 - totalCycleCount (christieMap v) = d →
      2 * bid v + totalCycleCount (christieMap v) ≤ N + 1 from
    this (N + 1 - totalCycleCount (christieMap u)) u rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hd
    by_cases hv : v = 1
    · subst hv; simp
    · obtain ⟨τ, hτ, hcount⟩ := exists_isBlockInterchange_totalCycleCount_add_two hv
      have hle_N1 := totalCycleCount_le (christieMap (v * τ))
      have hd_lt : N + 1 - totalCycleCount (christieMap (v * τ)) < d := by omega
      have hih := ih _ hd_lt (v * τ) rfl
      have hbid_step : bid v ≤ bid (v * τ) + 1 := by
        rw [bid_def, bid_def]
        obtain ⟨L, hlen, hL, h1⟩ := exists_list_bidDist (v * τ) 1
        have hL' : ∀ σ ∈ τ :: L, IsBlockInterchange σ := fun σ hσ ↦
          (List.mem_cons.mp hσ).elim (fun h ↦ h ▸ hτ) (hL σ)
        have hv1 : (1 : Equiv.Perm (Fin N)) = v * (τ :: L).prod := by
          rw [List.prod_cons, ← mul_assoc, ← h1]
        exact (bidDist_le_of_list hL' hv1).trans_eq (by rw [List.length_cons, hlen])
      omega

/-- Exact integer form of **Christie's block-interchange sorting formula**:
$2 \, \mathrm{bid}(u) + \nu(C(u)) = N + 1$ for every $u \in \mathfrak{S}_N$. -/
theorem two_mul_bid_add_totalCycleCount_eq {N : ℕ} (u : Equiv.Perm (Fin N)) :
    2 * bid u + totalCycleCount (christieMap u) = N + 1 :=
  le_antisymm (two_mul_bid_add_totalCycleCount_le u) (by have := add_two_mul_bid_ge_succ u; omega)

/-- Natural-number form of Christie's block-interchange sorting formula:
$\mathrm{bid}(u) = (N + 1 - \nu(C(u))) / 2$. -/
theorem bid_eq_sub_totalCycleCount_div_two {N : ℕ} (u : Equiv.Perm (Fin N)) :
    bid u = (N + 1 - totalCycleCount (christieMap u)) / 2 := by
  have := two_mul_bid_add_totalCycleCount_eq u; omega

/-- **Christie's block-interchange theorem**: for every permutation $u \in \mathfrak{S}_N$,
$\mathrm{bid}(u) = (N + 1 - \nu(C(u))) / 2$. -/
theorem bid_eq_half_sub_totalCycleCount {N : ℕ} (u : Equiv.Perm (Fin N)) :
    (bid u : ℚ) = ((N : ℚ) + 1 - (totalCycleCount (christieMap u) : ℚ)) / 2 := by
  have h : ((2 * bid u + totalCycleCount (christieMap u) : ℕ) : ℚ) = ((N + 1 : ℕ) : ℚ) := by
    exact_mod_cast two_mul_bid_add_totalCycleCount_eq u
  push_cast at h; linarith

/-- If $C(u)$ has at least one even-length cycle, then $\mathrm{bid}(u) < \mathrm{btd}(u)$. -/
theorem bid_lt_btd_of_exists_even_cycle {N : ℕ} {u : Equiv.Perm (Fin N)}
    (h : ∃ r ∈ (christieMap u).partition.parts, Even r) : bid u < btd u := by
  obtain ⟨r, hr_mem, hr_even⟩ := h
  have hcard := congrArg Multiset.card (Multiset.filter_add_not Odd (christieMap u).partition.parts)
  rw [Multiset.card_add] at hcard
  have hpos : 1 ≤ ((christieMap u).partition.parts.filter (fun x ↦ ¬ Odd x)).card :=
    Multiset.card_pos_iff_exists_mem.mpr
      ⟨r, Multiset.mem_filter.mpr ⟨hr_mem, Nat.not_odd_iff_even.mpr hr_even⟩⟩
  have hlt_cyc : oddCycleCount (christieMap u) + 1 ≤ totalCycleCount (christieMap u) := by
    rw [oddCycleCount_def, totalCycleCount_def, ← hcard]; omega
  have hbid := two_mul_bid_add_totalCycleCount_eq u
  have hbtd := add_two_mul_btd_ge_succ u
  omega

/-- If $C(u)$ has at least one even-length cycle, then $\mathrm{bid}(u) \neq \mathrm{btd}(u)$. -/
theorem bid_ne_btd_of_exists_even_cycle {N : ℕ} {u : Equiv.Perm (Fin N)}
    (h : ∃ r ∈ (christieMap u).partition.parts, Even r) : bid u ≠ btd u :=
  (bid_lt_btd_of_exists_even_cycle h).ne

/-! ### 2. Concrete $\mathfrak{S}_3$ benchmark on the decreasing permutation `Fin.revPerm` -/

private lemma christieMap_revPerm_three_eq :
    christieMap (Fin.revPerm : Equiv.Perm (Fin 3)) =
      Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 := by
  have hl₀ : liftPermSucc (Fin.revPerm : Equiv.Perm (Fin 3)) 0 = 0 := liftPermSucc_zero _
  have hl₁ : liftPermSucc (Fin.revPerm : Equiv.Perm (Fin 3)) 1 = 3 :=
    (liftPermSucc_succ _ 0).trans (by decide)
  have hl₂ : liftPermSucc (Fin.revPerm : Equiv.Perm (Fin 3)) 2 = 2 :=
    (liftPermSucc_succ _ 1).trans (by decide)
  have hl₃ : liftPermSucc (Fin.revPerm : Equiv.Perm (Fin 3)) 3 = 1 :=
    (liftPermSucc_succ _ 2).trans (by decide)
  have hli₀ : (liftPermSucc (Fin.revPerm : Equiv.Perm (Fin 3))).symm 0 = 0 := by
    rw [Equiv.symm_apply_eq]; exact hl₀.symm
  have hli₁ : (liftPermSucc (Fin.revPerm : Equiv.Perm (Fin 3))).symm 1 = 3 := by
    rw [Equiv.symm_apply_eq]; exact hl₃.symm
  have hli₂ : (liftPermSucc (Fin.revPerm : Equiv.Perm (Fin 3))).symm 2 = 2 := by
    rw [Equiv.symm_apply_eq]; exact hl₂.symm
  have hli₃ : (liftPermSucc (Fin.revPerm : Equiv.Perm (Fin 3))).symm 3 = 1 := by
    rw [Equiv.symm_apply_eq]; exact hl₁.symm
  have hr₀ : finRotate 4 0 = 1 := Fin.ext (by rw [finRotate_succ_val]; rfl)
  have hr₁ : finRotate 4 1 = 2 := Fin.ext (by rw [finRotate_succ_val]; rfl)
  have hr₂ : finRotate 4 2 = 3 := Fin.ext (by rw [finRotate_succ_val]; rfl)
  have hr₃ : finRotate 4 3 = 0 := Fin.ext (by rw [finRotate_succ_val]; rfl)
  have hri₀ : (finRotate 4).symm 0 = 3 := by rw [finRotate_symm_apply]; rfl
  have hri₁ : (finRotate 4).symm 1 = 0 := by rw [finRotate_symm_apply]; rfl
  have hri₂ : (finRotate 4).symm 2 = 1 := by rw [finRotate_symm_apply]; rfl
  have hri₃ : (finRotate 4).symm 3 = 2 := by rw [finRotate_symm_apply]; rfl
  ext x
  rw [christieMap_eq_commutator]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  fin_cases x <;> dsimp <;>
    simp only [hli₀, hli₁, hli₂, hli₃, hl₀, hl₁, hl₂, hl₃,
      hri₀, hri₁, hri₂, hri₃, hr₀, hr₁, hr₂, hr₃] <;>
    decide

private lemma parts_partition_christieMap_revPerm_three :
    (christieMap (Fin.revPerm : Equiv.Perm (Fin 3))).partition.parts = {2, 2} := by
  have hct : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).cycleType = {2, 2} :=
    Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  have hsupp : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).support.card = 4 := by
    rw [← Equiv.Perm.sum_cycleType, hct]; rfl
  rw [christieMap_revPerm_three_eq, Equiv.Perm.parts_partition, hct, hsupp, Fintype.card_fin]
  rfl

/-- On $\mathfrak{S}_3$, the decreasing permutation `Fin.revPerm` ($3\, 2\, 1$) satisfies:
`IsAPerm evenPos (christieMap Fin.revPerm)`, `totalCycleCount (christieMap Fin.revPerm) = 2`,
`oddCycleCount (christieMap Fin.revPerm) = 0`, `bid Fin.revPerm = 1`, and `btd Fin.revPerm = 2`. -/
theorem revPerm_three_sorting_benchmarks :
    IsAPerm evenPos (christieMap (Fin.revPerm : Equiv.Perm (Fin 3))) ∧
    totalCycleCount (christieMap (Fin.revPerm : Equiv.Perm (Fin 3))) = 2 ∧
    oddCycleCount (christieMap (Fin.revPerm : Equiv.Perm (Fin 3))) = 0 ∧
    bid (Fin.revPerm : Equiv.Perm (Fin 3)) = 1 ∧
    btd (Fin.revPerm : Equiv.Perm (Fin 3)) = 2 := by
  have hparts := parts_partition_christieMap_revPerm_three
  have heven : IsAPerm evenPos (christieMap (Fin.revPerm : Equiv.Perm (Fin 3))) := by
    rw [isAPerm_iff, hparts]; intro r hr
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact mem_evenPos_iff.mpr ⟨by decide, even_two⟩
  have htot : totalCycleCount (christieMap (Fin.revPerm : Equiv.Perm (Fin 3))) = 2 := by
    rw [totalCycleCount_def, hparts]; rfl
  have hodd : oddCycleCount (christieMap (Fin.revPerm : Equiv.Perm (Fin 3))) = 0 :=
    oddCycleCount_eq_zero_iff_isAPerm_evenPos.mpr heven
  have hbid : bid (Fin.revPerm : Equiv.Perm (Fin 3)) = 1 := by
    rw [bid_eq_sub_totalCycleCount_div_two, htot]
  have hbtd_ge : 2 ≤ btd (Fin.revPerm : Equiv.Perm (Fin 3)) :=
    half_add_two_le_btd_of_isAPerm_evenPos heven
  have hbtd_le : btd (Fin.revPerm : Equiv.Perm (Fin 3)) ≤ 2 := by
    have h₁ : 0 < 1 ∧ 1 < 2 ∧ 2 ≤ 3 := by decide
    have h₂ : 0 < 2 ∧ 2 < 3 ∧ 3 ≤ 3 := by decide
    let τ₁ := blockTranspositionPerm 3 0 1 2 h₁
    let τ₂ := blockTranspositionPerm 3 0 2 3 h₂
    have hL : ∀ τ ∈ ([τ₁, τ₂] : List (Equiv.Perm (Fin 3))), IsBlockTransposition τ := fun τ hτ ↦ by
      rcases List.mem_cons.mp hτ with rfl | hτ'
      · exact isBlockTransposition_iff.mpr ⟨0, 1, 2, h₁, rfl⟩
      · obtain rfl := List.mem_singleton.mp hτ'
        exact isBlockTransposition_iff.mpr ⟨0, 2, 3, h₂, rfl⟩
    have hprod : (1 : Equiv.Perm (Fin 3)) = Fin.revPerm * [τ₁, τ₂].prod := by
      have ht₁ : ∀ y : Fin 3, (τ₁ y).val =
          if y.val < 0 then y.val else if y.val < 1 then 1 + y.val
          else if y.val < 2 then y.val - 1 else y.val := fun y ↦ by
        rw [blockTranspositionPerm_val h₁ y]; split_ifs <;> omega
      have ht₂ : ∀ y : Fin 3, (τ₂ y).val =
          if y.val < 0 then y.val else if y.val < 1 then 2 + y.val
          else if y.val < 3 then y.val - 1 else y.val := fun y ↦ by
        rw [blockTranspositionPerm_val h₂ y]; split_ifs <;> omega
      ext i
      rw [Equiv.Perm.one_apply, Equiv.Perm.mul_apply, List.prod_cons, List.prod_singleton,
        Equiv.Perm.mul_apply]
      fin_cases i <;> dsimp <;> simp [ht₁, ht₂]
    rw [btd_def]
    exact btdDist_le_of_list hL hprod
  exact ⟨heven, htot, hodd, hbid, le_antisymm hbtd_le hbtd_ge⟩

end Papers.arxiv_2407_10024

end
