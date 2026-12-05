module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Mathias
   Schacht, "Ramsey-type problems for generalised Sidon sets", arXiv:2409.04809,
   https://arxiv.org/abs/2409.04809, DOI: https://doi.org/10.1090/proc/17675. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon

/-!
# Additive Representation Functions, Generalized Sidon Sets, and Section 3 Lemmas

Foundational additive definitions and standalone arithmetic/combinatorial lemmas for the
formalization of Reiher–Rödl–Schacht on Ramsey-type and Alon–Erdős properties of
generalized Sidon ($B_{k,\ell}$) sets:

1. **Ordered $k$-term additive representations and $B_{k,\ell}$-sets**:
   ordered representation sets `orderedAddRepSet`, counts `orderedAddRepCount`,
   suprema `orderedAddRepSup`, $B_{k,\ell}$-sets `IsBklSet`, $B_k$-sets `IsBkSet`,
   the additive Ramsey arrow `HasAddRepRamsey`, and bridges to `Set.IsAddSidonOfOrder`.
2. **Base-$m$ unique representation and power-difference lemmas**:
   `int_eq_zero_of_sum_mul_pow_eq_zero`, `int_eq_zero_of_sum_finset_mul_pow_eq_zero`,
   `nat_pow_sub_pow_inj`, and `nat_pow_sub_pow_lt_pow_sub_pow`.
3. **Ascending-path-free edge-subset lemma**:
   `finset_exists_subset_no_ascending_path`, extracting a subset of size at least
   $\frac{k-1}{2k}|E'|$ containing no ascending path of length $k$.

## Main declarations

* `orderedAddRepSet`, `finite_orderedAddRepSet`, `orderedAddRepCount`,
  `orderedAddRepCount_mono`, `orderedAddRepCount_eq_zero_iff`,
  `orderedAddRepCount_le_iff_isAddSidonOfOrder`, `orderedAddRepSup`,
  `orderedAddRepSup_le_natCast_iff`, `orderedAddRepSup_eq_natCast_iff`,
  `orderedAddRepSup_mono`, `IsBklSet`, `IsBkSet`,
  `isBkSet_iff_isAddSidonOfOrder`, `isBklSet_one_iff_isBkSet_of_nonempty`,
  `HasAddRepRamsey`, `hasAddRepRamsey_iff_nat`.
* `int_eq_zero_of_sum_mul_pow_eq_zero`, `int_eq_zero_of_sum_finset_mul_pow_eq_zero`,
  `nat_pow_sub_pow_inj`, `nat_pow_sub_pow_lt_pow_sub_pow`.
* `finset_exists_subset_no_ascending_path`.

## Source correspondence

Source preprint: `arXiv:2409.04809` (`main.tex`).
* Sections `\label{sec:introduction}` and `\label{sec:EN}`:
  `orderedAddRepSet`, `orderedAddRepCount`, `orderedAddRepSup`,
  `IsBklSet`, `IsBkSet`, `HasAddRepRamsey`.
* Section `\label{sec:proof}`, `\label{f:trivial}`:
  `int_eq_zero_of_sum_mul_pow_eq_zero`, `int_eq_zero_of_sum_finset_mul_pow_eq_zero`,
  `nat_pow_sub_pow_inj`, `nat_pow_sub_pow_lt_pow_sub_pow`.
* Section `\label{sec:proof}`, ascending-path-free edge-deletion lemma:
  `finset_exists_subset_no_ascending_path`.
-/

public section

namespace Papers.arxiv_2409_04809

open Finset

/-! ### Part 1: Ordered $k$-term additive representations, $B_{k,\ell}$-sets, and Ramsey arrow -/

/-- The set of monotone $k$-tuples of elements of `X` summing to `n`. -/
@[expose] def orderedAddRepSet (X : Set ℕ) (k n : ℕ) : Set (Fin k → ℕ) :=
  { x | (∀ i, x i ∈ X) ∧ Monotone x ∧ ∑ i, x i = n }

/-- Definitional expansion of `orderedAddRepSet`. -/
theorem orderedAddRepSet_def (X : Set ℕ) (k n : ℕ) :
    orderedAddRepSet X k n = { x | (∀ i, x i ∈ X) ∧ Monotone x ∧ ∑ i, x i = n } := rfl

@[simp]
theorem mem_orderedAddRepSet {X : Set ℕ} {k n : ℕ} {x : Fin k → ℕ} :
    x ∈ orderedAddRepSet X k n ↔ (∀ i, x i ∈ X) ∧ Monotone x ∧ ∑ i, x i = n := Iff.rfl

/-- `orderedAddRepSet` is monotone with respect to subset inclusion in `X`. -/
theorem orderedAddRepSet_mono {X Y : Set ℕ} (hXY : X ⊆ Y) (k n : ℕ) :
    orderedAddRepSet X k n ⊆ orderedAddRepSet Y k n :=
  fun _ hx ↦ ⟨fun i ↦ hXY (hx.1 i), hx.2.1, hx.2.2⟩

/-- For every `X : Set ℕ` and `k, n : ℕ`, `orderedAddRepSet X k n` is finite. -/
theorem finite_orderedAddRepSet (X : Set ℕ) (k n : ℕ) : (orderedAddRepSet X k n).Finite := by
  refine ((Fintype.piFinset fun _ : Fin k ↦ Finset.Iic n : Finset (Fin k → ℕ)).finite_toSet).subset
    fun x hx ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i; rw [Finset.mem_Iic, ← hx.2.2]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The ordered $k$-term additive representation count $\rho_{X,k}(n)$. -/
@[expose] noncomputable def orderedAddRepCount (X : Set ℕ) (k n : ℕ) : ℕ :=
  (orderedAddRepSet X k n).ncard

/-- Definitional expansion of `orderedAddRepCount`. -/
theorem orderedAddRepCount_def (X : Set ℕ) (k n : ℕ) :
    orderedAddRepCount X k n = (orderedAddRepSet X k n).ncard := rfl

/-- `orderedAddRepCount` is monotone with respect to subset inclusion in `X`. -/
theorem orderedAddRepCount_mono {X Y : Set ℕ} (hXY : X ⊆ Y) (k n : ℕ) :
    orderedAddRepCount X k n ≤ orderedAddRepCount Y k n :=
  Set.ncard_le_ncard (orderedAddRepSet_mono hXY k n) (finite_orderedAddRepSet Y k n)

/-- `orderedAddRepCount X k n = 0` iff `orderedAddRepSet X k n` is empty. -/
theorem orderedAddRepCount_eq_zero_iff (X : Set ℕ) (k n : ℕ) :
    orderedAddRepCount X k n = 0 ↔ orderedAddRepSet X k n = ∅ :=
  Set.ncard_eq_zero (finite_orderedAddRepSet X k n)

/-- `0 < orderedAddRepCount X k n` iff `orderedAddRepSet X k n` is nonempty. -/
theorem orderedAddRepCount_pos_iff (X : Set ℕ) (k n : ℕ) :
    0 < orderedAddRepCount X k n ↔ (orderedAddRepSet X k n).Nonempty :=
  Set.ncard_pos (finite_orderedAddRepSet X k n)

private def monotoneToSym {k : ℕ} (x : Fin k → ℕ) : Sym ℕ k := ⟨↑(List.ofFn x), by simp⟩

private lemma monotoneToSym_injOn {k : ℕ} {x y : Fin k → ℕ} (hx : Monotone x) (hy : Monotone y)
    (hxy : monotoneToSym x = monotoneToSym y) : x = y := by
  have hperm : (List.ofFn x).Perm (List.ofFn y) :=
    Multiset.coe_eq_coe.mp (congrArg Sym.toMultiset hxy)
  have hpw : ∀ {z : Fin k → ℕ}, Monotone z → (List.ofFn z).Pairwise (· ≤ ·) := fun hz ↦
    List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
      simp only [List.getElem_ofFn]; exact hz (Fin.mk_le_mk.mpr (le_of_lt hij))
  exact List.ofFn_injective (hperm.eq_of_pairwise' (hpw hx) (hpw hy))

private def symToMonotone {k : ℕ} (m : Sym ℕ k) : Fin k → ℕ :=
  fun i ↦ ((m : Multiset ℕ).sort (· ≤ ·))[i.val]'(by simp)

private lemma symToMonotone_mono {k : ℕ} (m : Sym ℕ k) : Monotone (symToMonotone m) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort (m : Multiset ℕ) (· ≤ ·))
      i.val j.val (by simp) (by simp) hlt

private lemma monotoneToSym_symToMonotone {k : ℕ} (m : Sym ℕ k) :
    monotoneToSym (symToMonotone m) = m := by
  apply Sym.ext
  change (List.ofFn (symToMonotone m) : Multiset ℕ) = (m : Multiset ℕ)
  have hlist : List.ofFn (symToMonotone m) = (m : Multiset ℕ).sort (· ≤ ·) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp [symToMonotone]
  rw [hlist, Multiset.sort_eq]

/-- Uniform upper bounds on `orderedAddRepCount X k n` coincide with
`Set.IsAddSidonOfOrder X k l`. -/
theorem orderedAddRepCount_le_iff_isAddSidonOfOrder (X : Set ℕ) (k l : ℕ) :
    (∀ n, orderedAddRepCount X k n ≤ l) ↔ Set.IsAddSidonOfOrder X k l := by
  classical
  have hsum_eq : ∀ x : Fin k → ℕ, ((monotoneToSym x : Sym ℕ k) : Multiset ℕ).sum = ∑ i, x i :=
    fun x ↦ by change (List.ofFn x : Multiset ℕ).sum = _; rw [Multiset.sum_coe, List.sum_ofFn]
  constructor
  · intro h n F hF
    have hsub : (F : Set (Sym ℕ k)) ⊆ monotoneToSym '' orderedAddRepSet X k n := by
      intro m hm
      have hm' := hF m (Finset.mem_coe.mp hm)
      refine ⟨symToMonotone m, ⟨?_, symToMonotone_mono m, ?_⟩, monotoneToSym_symToMonotone m⟩
      · intro i; exact hm'.1 _ ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
      · rw [← hsum_eq, monotoneToSym_symToMonotone, hm'.2]
    calc F.card = (F : Set (Sym ℕ k)).ncard := (Set.ncard_coe_finset F).symm
      _ ≤ (monotoneToSym '' orderedAddRepSet X k n).ncard :=
          Set.ncard_le_ncard hsub ((finite_orderedAddRepSet X k n).image _)
      _ ≤ (orderedAddRepSet X k n).ncard := Set.ncard_image_le (finite_orderedAddRepSet X k n)
      _ ≤ l := h n
  · intro hS n
    let T := (finite_orderedAddRepSet X k n).toFinset
    have hcard : orderedAddRepCount X k n = T.card := by
      rw [orderedAddRepCount_def, ← Set.ncard_coe_finset T]; simp [T]
    have hinj : Set.InjOn monotoneToSym (T : Set (Fin k → ℕ)) := fun x hx y hy hxy ↦ by
      rw [Set.Finite.coe_toFinset] at hx hy; exact monotoneToSym_injOn hx.2.1 hy.2.1 hxy
    rw [hcard, ← Finset.card_image_of_injOn hinj]
    refine hS n (T.image monotoneToSym) fun m hm ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    rw [Set.Finite.mem_toFinset] at hx
    refine ⟨fun a ha ↦ ?_, by rw [hsum_eq, hx.2.2]⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
    exact hx.1 i

/-- The supremum $\rho_k(X) = \sup_{n \in \mathbb{N}} \rho_{X,k}(n)$ in $\mathbb{N}_\infty$. -/
@[expose] noncomputable def orderedAddRepSup (X : Set ℕ) (k : ℕ) : ℕ∞ :=
  ⨆ n : ℕ, (orderedAddRepCount X k n : ℕ∞)

/-- Definitional expansion of `orderedAddRepSup`. -/
theorem orderedAddRepSup_def (X : Set ℕ) (k : ℕ) :
    orderedAddRepSup X k = ⨆ n : ℕ, (orderedAddRepCount X k n : ℕ∞) := rfl

/-- `orderedAddRepSup X k ≤ l` iff every `n` has at most `l` monotone $k$-term
representations in `X`. -/
theorem orderedAddRepSup_le_natCast_iff {X : Set ℕ} {k l : ℕ} :
    orderedAddRepSup X k ≤ (l : ℕ∞) ↔ ∀ n, orderedAddRepCount X k n ≤ l := by
  simp [orderedAddRepSup_def]

/-- `orderedAddRepSup X k = l` iff every `n` has at most `l` representations and some `n`
has exactly `l` representations. -/
theorem orderedAddRepSup_eq_natCast_iff {X : Set ℕ} {k l : ℕ} :
    orderedAddRepSup X k = (l : ℕ∞) ↔
      (∀ n, orderedAddRepCount X k n ≤ l) ∧ ∃ n, orderedAddRepCount X k n = l := by
  constructor
  · intro h
    have hle : ∀ n, orderedAddRepCount X k n ≤ l := orderedAddRepSup_le_natCast_iff.mp h.le
    refine ⟨hle, ?_⟩
    cases l with
    | zero => exact ⟨0, Nat.le_zero.mp (hle 0)⟩
    | succ l' =>
      by_contra hne; push Not at hne
      have hle' : orderedAddRepSup X k ≤ (l' : ℕ∞) := orderedAddRepSup_le_natCast_iff.mpr fun n ↦
        Nat.le_of_lt_succ (lt_of_le_of_ne (hle n) (hne n))
      rw [h] at hle'
      exact Nat.not_succ_le_self l' (Nat.cast_le.mp hle')
  · rintro ⟨hle, n, hn⟩
    refine le_antisymm (orderedAddRepSup_le_natCast_iff.mpr hle) ?_
    calc (l : ℕ∞) = (orderedAddRepCount X k n : ℕ∞) := by rw [hn]
      _ ≤ orderedAddRepSup X k := le_iSup (fun m ↦ (orderedAddRepCount X k m : ℕ∞)) n

/-- `orderedAddRepSup` is monotone with respect to subset inclusion in `X`. -/
theorem orderedAddRepSup_mono {X Y : Set ℕ} (hXY : X ⊆ Y) (k : ℕ) :
    orderedAddRepSup X k ≤ orderedAddRepSup Y k :=
  iSup_mono fun n ↦ Nat.cast_le.mpr (orderedAddRepCount_mono hXY k n)

/-- A subset `X ⊆ ℕ` is a $B_{k,\ell}$-set if $\rho_k(X) = \ell$. -/
@[expose] def IsBklSet (X : Set ℕ) (k l : ℕ) : Prop := orderedAddRepSup X k = (l : ℕ∞)

/-- Definitional expansion of `IsBklSet`. -/
theorem isBklSet_def (X : Set ℕ) (k l : ℕ) :
    IsBklSet X k l = (orderedAddRepSup X k = (l : ℕ∞)) := rfl

/-- Representation-count characterization of `IsBklSet`. -/
theorem isBklSet_iff {X : Set ℕ} {k l : ℕ} :
    IsBklSet X k l ↔
      (∀ n, orderedAddRepCount X k n ≤ l) ∧ ∃ n, orderedAddRepCount X k n = l :=
  orderedAddRepSup_eq_natCast_iff

/-- Every `n` has at most `l` monotone $k$-term representations in a $B_{k,\ell}$-set. -/
theorem IsBklSet.le_count {X : Set ℕ} {k l : ℕ} (h : IsBklSet X k l) (n : ℕ) :
    orderedAddRepCount X k n ≤ l := (isBklSet_iff.mp h).1 n

/-- Some `n` has exactly `l` monotone $k$-term representations in a $B_{k,\ell}$-set. -/
theorem IsBklSet.exists_count_eq {X : Set ℕ} {k l : ℕ} (h : IsBklSet X k l) :
    ∃ n, orderedAddRepCount X k n = l := (isBklSet_iff.mp h).2

/-- Every $B_{k,\ell}$-set is an additive $B_k[\ell]$-set (`Set.IsAddSidonOfOrder X k l`). -/
theorem IsBklSet.isAddSidonOfOrder {X : Set ℕ} {k l : ℕ} (h : IsBklSet X k l) :
    Set.IsAddSidonOfOrder X k l :=
  (orderedAddRepCount_le_iff_isAddSidonOfOrder X k l).mp h.le_count

/-- A subset `X ⊆ ℕ` is a $B_k$-set if $\rho_k(X) \le 1$. -/
@[expose] def IsBkSet (X : Set ℕ) (k : ℕ) : Prop := orderedAddRepSup X k ≤ 1

/-- Definitional expansion of `IsBkSet`. -/
theorem isBkSet_def (X : Set ℕ) (k : ℕ) : IsBkSet X k = (orderedAddRepSup X k ≤ 1) := rfl

/-- Representation-count characterization of `IsBkSet`. -/
theorem isBkSet_iff {X : Set ℕ} {k : ℕ} :
    IsBkSet X k ↔ ∀ n, orderedAddRepCount X k n ≤ 1 := by
  rw [isBkSet_def]; simpa using (orderedAddRepSup_le_natCast_iff (X := X) (k := k) (l := 1))

/-- `IsBkSet X k` coincides with `Set.IsAddSidonOfOrder X k 1`. -/
theorem isBkSet_iff_isAddSidonOfOrder {X : Set ℕ} {k : ℕ} :
    IsBkSet X k ↔ Set.IsAddSidonOfOrder X k 1 :=
  isBkSet_iff.trans (orderedAddRepCount_le_iff_isAddSidonOfOrder X k 1)

/-- Subsets of $B_k$-sets are $B_k$-sets. -/
theorem IsBkSet.mono {X Y : Set ℕ} {k : ℕ} (hXY : X ⊆ Y) (hY : IsBkSet Y k) : IsBkSet X k :=
  (orderedAddRepSup_mono hXY k).trans hY

/-- For nonempty `X`, being a $B_{k,1}$-set is equivalent to being a $B_k$-set. -/
theorem isBklSet_one_iff_isBkSet_of_nonempty {X : Set ℕ} {k : ℕ} (hX : X.Nonempty) :
    IsBklSet X k 1 ↔ IsBkSet X k := by
  rw [isBklSet_iff, isBkSet_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨a, ha⟩ := hX
  refine ⟨k * a, le_antisymm (h (k * a)) ?_⟩
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, orderedAddRepCount_pos_iff]
  exact ⟨fun _ ↦ a, fun _ ↦ ha, monotone_const, by simp⟩

/-- The additive representation Ramsey arrow $X \to [k, \ell]_r$: every $r$-colouring of `X`
has a colour class that is a $B_{k,\ell}$-set. -/
@[expose] def HasAddRepRamsey (X : Set ℕ) (k l r : ℕ) : Prop :=
  ∀ c : X → Fin r, ∃ q : Fin r, IsBklSet { x : ℕ | ∃ hx : x ∈ X, c ⟨x, hx⟩ = q } k l

/-- Definitional expansion of `HasAddRepRamsey`. -/
theorem hasAddRepRamsey_def (X : Set ℕ) (k l r : ℕ) :
    HasAddRepRamsey X k l r =
      ∀ c : X → Fin r, ∃ q : Fin r, IsBklSet { x : ℕ | ∃ hx : x ∈ X, c ⟨x, hx⟩ = q } k l := rfl

/-- For `1 ≤ r`, `HasAddRepRamsey X k l r` is equivalent to quantifying over total
colourings `c : ℕ → Fin r`. -/
theorem hasAddRepRamsey_iff_nat {X : Set ℕ} {k l r : ℕ} (hr : 1 ≤ r) :
    HasAddRepRamsey X k l r ↔
      ∀ c : ℕ → Fin r, ∃ q : Fin r, IsBklSet { x ∈ X | c x = q } k l := by
  classical
  constructor
  · intro h c; obtain ⟨q, hq⟩ := h fun x ↦ c x.1
    exact ⟨q, by convert hq using 1; ext x; simp⟩
  · intro h c
    let c' : ℕ → Fin r := fun x ↦ if hx : x ∈ X then c ⟨x, hx⟩ else ⟨0, hr⟩
    obtain ⟨q, hq⟩ := h c'
    refine ⟨q, ?_⟩; convert hq using 1; ext x; simp only [Set.mem_ofPred_eq, c']
    exact ⟨fun ⟨hx, hcx⟩ ↦ ⟨hx, by simp [hx, hcx]⟩,
      fun ⟨hx, hcx⟩ ↦ ⟨hx, by simpa [hx] using hcx⟩⟩

/-! ### Part 2: Base-$m$ unique representation (Fact 3.1) and power-difference lemmas -/

/-- Base-$m$ unique representation for balanced digits: if `2 ≤ m` and `|a i| < m` for all
`i : Fin (q + 1)` with `∑ i, a i * m ^ i = 0`, then `a i = 0` for all `i`. -/
theorem int_eq_zero_of_sum_mul_pow_eq_zero {m q : ℕ} (hm : 2 ≤ m) (a : Fin (q + 1) → ℤ)
    (ha : ∀ i, |a i| < (m : ℤ))
    (hsum : ∑ i : Fin (q + 1), a i * (m : ℤ) ^ (i : ℕ) = 0) :
    ∀ i, a i = 0 := by
  induction q with
  | zero => intro i; fin_cases i; simpa using hsum
  | succ q ih =>
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hfactor : ∑ i : Fin (q + 1), a i.succ * ((m : ℤ) * (m : ℤ) ^ (i : ℕ)) =
        (m : ℤ) * ∑ i : Fin (q + 1), a i.succ * (m : ℤ) ^ (i : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor] at hsum
    have ha0 : a 0 = 0 := by
      have hdvd : (m : ℤ) ∣ a 0 :=
        ⟨-(∑ i : Fin (q + 1), a i.succ * (m : ℤ) ^ (i : ℕ)), by linarith⟩
      obtain ⟨t, ht⟩ := hdvd
      have habs : |a 0| < (m : ℤ) := ha 0
      rw [ht, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at habs
      have ht0 : |t| = 0 := by nlinarith [abs_nonneg t]
      rw [abs_eq_zero.mp ht0, mul_zero] at ht; exact ht
    rw [ha0, zero_add] at hsum
    have hrest : ∑ i : Fin (q + 1), a i.succ * (m : ℤ) ^ (i : ℕ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (by positivity)
    exact Fin.cases ha0 (ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ) hrest)

/-- Finset version of `int_eq_zero_of_sum_mul_pow_eq_zero`: if `2 ≤ m` and `|a n| < m` for all
`n ∈ s` with `∑ n ∈ s, a n * m ^ n = 0`, then `a n = 0` for all `n ∈ s`. -/
theorem int_eq_zero_of_sum_finset_mul_pow_eq_zero {m : ℕ} (hm : 2 ≤ m) {s : Finset ℕ} {a : ℕ → ℤ}
    (ha : ∀ n ∈ s, |a n| < (m : ℤ))
    (hsum : ∑ n ∈ s, a n * (m : ℤ) ^ n = 0) :
    ∀ n ∈ s, a n = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · intro n hn; exact (Finset.notMem_empty n hn).elim
  · let q := s.max' hs
    let b : Fin (q + 1) → ℤ := fun i ↦ if (i : ℕ) ∈ s then a i else 0
    have hb : ∀ i, |b i| < (m : ℤ) := fun i ↦ by
      dsimp only [b]
      split_ifs with hi
      · exact ha i hi
      · simp only [abs_zero]; omega
    have hbsum : ∑ i : Fin (q + 1), b i * (m : ℤ) ^ (i : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ (if n ∈ s then a n else 0) * (m : ℤ) ^ n)]
      have hsub : s ⊆ Finset.range (q + 1) := fun n hn ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s n hn))
      rw [← Finset.sum_subset hsub]
      · simpa [Finset.sum_ite_mem] using hsum
      · intro n _ hns; simp [hns]
    have hzero := int_eq_zero_of_sum_mul_pow_eq_zero hm b hb hbsum
    intro n hn
    simpa [b, hn] using hzero ⟨n, Nat.lt_succ_of_le (Finset.le_max' s n hn)⟩

/-- For `2 ≤ m`, differences `m ^ b - m ^ a` with `a < b` uniquely determine the pair `(a, b)`. -/
theorem nat_pow_sub_pow_inj {m a b c d : ℕ} (hm : 2 ≤ m) (hab : a < b) (hcd : c < d)
    (heq : m ^ b - m ^ a = m ^ d - m ^ c) : a = c ∧ b = d := by
  have hfac : ∀ x y, x < y → m ^ y - m ^ x = m ^ x * (m ^ (y - x) - 1) := fun x y hxy ↦ by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hxy)]
  have hnot_lt : ∀ x y u v, x < y → u < v → m ^ y - m ^ x = m ^ v - m ^ u → ¬ x < u := by
    intro x y u v hxy huv h hxu
    rw [hfac x y hxy, hfac u v huv] at h
    have hpow : m ^ u = m ^ x * m ^ (u - x) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hxu)]
    rw [hpow, Nat.mul_assoc] at h
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) h
    have hdvd1 : m ∣ m ^ (y - x) - 1 := by
      rw [hcancel]; exact dvd_mul_of_dvd_left (dvd_pow_self m (by omega)) _
    have hdvd2 : m ∣ m ^ (y - x) := dvd_pow_self m (by omega)
    have hdvd_one : m ∣ 1 := (Nat.dvd_add_right hdvd1).mp
      (by rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))])
    have := Nat.le_of_dvd (by omega) hdvd_one; omega
  have hac : a = c := le_antisymm
    (le_of_not_gt fun hca ↦ hnot_lt c d a b hcd hab heq.symm hca)
    (le_of_not_gt fun hac' ↦ hnot_lt a b c d hab hcd heq hac')
  subst hac
  have hle1 : m ^ a ≤ m ^ b := Nat.pow_le_pow_right (by omega) (le_of_lt hab)
  have hle2 : m ^ a ≤ m ^ d := Nat.pow_le_pow_right (by omega) (le_of_lt hcd)
  have hpow_eq : m ^ b = m ^ d := by omega
  exact ⟨rfl, Nat.pow_right_injective hm hpow_eq⟩

/-- For `2 ≤ m` and `a < b < c`, consecutive power differences strictly increase:
`m ^ b - m ^ a < m ^ c - m ^ b`. -/
theorem nat_pow_sub_pow_lt_pow_sub_pow {m a b c : ℕ} (hm : 2 ≤ m) (hab : a < b) (hbc : b < c) :
    m ^ b - m ^ a < m ^ c - m ^ b := by
  have h1 : 0 < m ^ a := Nat.pow_pos (by omega)
  have h2 : m ^ a ≤ m ^ b := Nat.pow_le_pow_right (by omega) (le_of_lt hab)
  have h3 : 2 * m ^ b ≤ m ^ c := calc
    2 * m ^ b ≤ m * m ^ b := Nat.mul_le_mul_right _ hm
    _ = m ^ (b + 1) := by rw [pow_succ']
    _ ≤ m ^ c := Nat.pow_le_pow_right (by omega) hbc
  omega

/-! ### Part 3: Ascending-path-free edge-subset lemma -/

private lemma card_filter_eq_mul_eq_card {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) {x y : V} (hxy : x ≠ y) :
    #{f : V → Fin k | f x = f y} * k = Fintype.card (V → Fin k) := by
  have : NeZero k := ⟨by omega⟩
  let e : {f : V → Fin k // f x = f y} × Fin k ≃ (V → Fin k) :=
    { toFun := fun p ↦ Function.update p.1.1 x (p.1.1 x + p.2)
      invFun := fun g ↦ (⟨Function.update g x (g y), by simp [Function.update, hxy.symm]⟩,
        g x - g y)
      left_inv := by
        rintro ⟨⟨f, hf⟩, d⟩
        apply Prod.ext
        · apply Subtype.ext; funext v
          by_cases hv : v = x
          · subst hv; simp [Function.update, hxy.symm, hf]
          · simp [Function.update, hv]
        · simp [Function.update, hxy.symm, hf]
      right_inv := fun g ↦ funext fun v ↦ by
        by_cases hv : v = x
        · subst hv; simp [Function.update]
        · simp [Function.update, hv] }
  have hcard := Fintype.card_congr e
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] at hcard

/-- Ascending-path-free edge deletion: for `1 ≤ k` and any finite set `E'` of non-diagonal
edges on `ℕ`, there is a subset `E'' ⊆ E'` with `((k - 1 : ℝ) / (2 * k)) * E'.card ≤ E''.card`
containing no ascending path of length `k`. -/
theorem finset_exists_subset_no_ascending_path {k : ℕ} (hk : 1 ≤ k) (E' : Finset (Sym2 ℕ))
    (hdiag : ∀ e ∈ E', ¬ e.IsDiag) :
    ∃ E'' ⊆ E',
      ((k - 1 : ℝ) / (2 * k)) * E'.card ≤ E''.card ∧
        ¬ ∃ p : Fin (k + 1) → ℕ, StrictMono p ∧ ∀ i : Fin k, s(p i.castSucc, p i.succ) ∈ E'' := by
  classical
  let V : Finset ℕ := E'.biUnion Sym2.toFinset
  let crosses : (V → Fin k) → Sym2 ℕ → Prop := fun f e ↦
    e.lift ⟨fun x y ↦ if hx : x ∈ V then if hy : y ∈ V then f ⟨x, hx⟩ ≠ f ⟨y, hy⟩ else False
      else False, fun x y ↦ by
        by_cases hx : x ∈ V <;> by_cases hy : y ∈ V <;> simp [hx, hy, ne_comm]⟩
  have hsum : k * ∑ f : V → Fin k, #{e ∈ E' | crosses f e} =
      Fintype.card (V → Fin k) * ((k - 1) * E'.card) := by
    have hswap : ∑ f : V → Fin k, #{e ∈ E' | crosses f e} =
        ∑ e ∈ E', #{f : V → Fin k | crosses f e} := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ e ∈ E', k * #{f : V → Fin k | crosses f e} =
        Fintype.card (V → Fin k) * (k - 1) := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hdiag s(x, y) he
        have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨s(x, y), he, by simp⟩
        have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨s(x, y), he, by simp⟩
        have hne : (⟨x, hxV⟩ : V) ≠ ⟨y, hyV⟩ := fun h ↦ hxy (congrArg Subtype.val h)
        have hfilt : #{f : V → Fin k | crosses f s(x, y)} =
            #{f : V → Fin k | f ⟨x, hxV⟩ ≠ f ⟨y, hyV⟩} := by
          congr 1; ext f; simp [crosses, hxV, hyV]
        rw [hfilt]
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (V → Fin k)))
          (p := fun f : V → Fin k ↦ f ⟨x, hxV⟩ = f ⟨y, hyV⟩)
        rw [Finset.card_univ] at hpart
        have heq : k * #{f : V → Fin k | f ⟨x, hxV⟩ = f ⟨y, hyV⟩} = Fintype.card (V → Fin k) := by
          rw [Nat.mul_comm]; exact card_filter_eq_mul_eq_card hk hne
        have hmul : k * #{f : V → Fin k | f ⟨x, hxV⟩ ≠ f ⟨y, hyV⟩} +
            Fintype.card (V → Fin k) = k * Fintype.card (V → Fin k) := by
          calc k * #{f : V → Fin k | f ⟨x, hxV⟩ ≠ f ⟨y, hyV⟩} + Fintype.card (V → Fin k)
              = k * #{f : V → Fin k | f ⟨x, hxV⟩ ≠ f ⟨y, hyV⟩} +
                  k * #{f : V → Fin k | f ⟨x, hxV⟩ = f ⟨y, hyV⟩} := by rw [heq]
            _ = k * (#{f : V → Fin k | f ⟨x, hxV⟩ ≠ f ⟨y, hyV⟩} +
                  #{f : V → Fin k | f ⟨x, hxV⟩ = f ⟨y, hyV⟩}) := (Nat.mul_add _ _ _).symm
            _ = k * Fintype.card (V → Fin k) := by rw [add_comm, hpart]
        have hsub : Fintype.card (V → Fin k) * (k - 1) + Fintype.card (V → Fin k) =
            k * Fintype.card (V → Fin k) := by
          calc _ = Fintype.card (V → Fin k) * (k - 1 + 1) := by ring
            _ = k * Fintype.card (V → Fin k) := by rw [Nat.sub_add_cancel hk, Nat.mul_comm]
        omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    ring
  have hex_f : ∃ f : V → Fin k, (k - 1) * E'.card ≤ k * #{e ∈ E' | crosses f e} := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty
      (⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (V → Fin k)).Nonempty)
      fun f _ ↦ hall f
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨f, hf⟩ := hex_f
  let c : ℕ → Fin k := fun n ↦ if hn : n ∈ V then f ⟨n, hn⟩ else ⟨0, hk⟩
  let P : Finset (Sym2 ℕ) :=
    E'.filter fun e ↦ e.lift ⟨fun x y ↦ c x ≠ c y, fun _ _ ↦ propext ne_comm⟩
  have hP_card : (k - 1) * E'.card ≤ k * P.card := by
    have hPeq : P = E'.filter (crosses f) := by
      ext e; simp only [P, Finset.mem_filter]; refine and_congr_right fun he ↦ ?_
      induction e using Sym2.ind with
      | _ x y =>
        have hxV : x ∈ V := Finset.mem_biUnion.mpr ⟨s(x, y), he, by simp⟩
        have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨s(x, y), he, by simp⟩
        simp [crosses, c, hxV, hyV]
    rw [hPeq]; exact hf
  let P₁ : Finset (Sym2 ℕ) := P.filter fun e ↦
    e.lift ⟨fun x y ↦ (x < y ∧ c x < c y) ∨ (y < x ∧ c y < c x), fun _ _ ↦ propext or_comm⟩
  let P₂ : Finset (Sym2 ℕ) := P.filter fun e ↦
    e.lift ⟨fun x y ↦ (x < y ∧ c y < c x) ∨ (y < x ∧ c x < c y), fun _ _ ↦ propext or_comm⟩
  have hP_le : P.card ≤ P₁.card + P₂.card := by
    calc P.card ≤ (P₁ ∪ P₂).card := Finset.card_le_card fun e he ↦ ?_
      _ ≤ P₁.card + P₂.card := Finset.card_union_le _ _
    induction e using Sym2.ind with
    | _ x y =>
      have he' := (Finset.mem_filter.mp he).1
      have hcx : c x ≠ c y := (Finset.mem_filter.mp he).2
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hdiag s(x, y) he'
      rw [Finset.mem_union]
      rcases lt_or_gt_of_ne hxy with hlt | hgt <;> rcases lt_or_gt_of_ne hcx with hcl | hcg
      · exact Or.inl (Finset.mem_filter.mpr ⟨he, Or.inl ⟨hlt, hcl⟩⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he, Or.inl ⟨hlt, hcg⟩⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨he, Or.inr ⟨hgt, hcl⟩⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨he, Or.inr ⟨hgt, hcg⟩⟩)
  have hno₁ : ¬ ∃ p : Fin (k + 1) → ℕ, StrictMono p ∧
      ∀ i : Fin k, s(p i.castSucc, p i.succ) ∈ P₁ := by
    rintro ⟨p, hp, hmem⟩
    have hmono : StrictMono (c ∘ p) := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      have hlt := hp (Fin.castSucc_lt_succ (i := i))
      have hcond := (Finset.mem_filter.mp (hmem i)).2
      simp only [Sym2.lift_mk] at hcond
      rcases hcond with ⟨_, hcl⟩ | ⟨hgt, _⟩
      · exact hcl
      · exact (lt_asymm hlt hgt).elim
    have hcard := Fintype.card_le_of_injective _ hmono.injective
    simp only [Fintype.card_fin] at hcard; omega
  have hno₂ : ¬ ∃ p : Fin (k + 1) → ℕ, StrictMono p ∧
      ∀ i : Fin k, s(p i.castSucc, p i.succ) ∈ P₂ := by
    rintro ⟨p, hp, hmem⟩
    have hanti : StrictAnti (c ∘ p) := Fin.strictAnti_iff_succ_lt.mpr fun i ↦ by
      have hlt := hp (Fin.castSucc_lt_succ (i := i))
      have hcond := (Finset.mem_filter.mp (hmem i)).2
      simp only [Sym2.lift_mk] at hcond
      rcases hcond with ⟨_, hcg⟩ | ⟨hgt, _⟩
      · exact hcg
      · exact (lt_asymm hlt hgt).elim
    have hcard := Fintype.card_le_of_injective _ hanti.injective
    simp only [Fintype.card_fin] at hcard; omega
  have hreal : ∀ (E'' : Finset (Sym2 ℕ)), (k - 1) * E'.card ≤ 2 * k * E''.card →
      ((k - 1 : ℝ) / (2 * k)) * E'.card ≤ E''.card := fun E'' hnat ↦ by
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    have hcast : (((k - 1) * E'.card : ℕ) : ℝ) ≤ ((2 * k * E''.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub hk] at hcast
    linarith
  by_cases hle : P₂.card ≤ P₁.card
  · refine ⟨P₁, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hreal P₁ ?_, hno₁⟩
    calc (k - 1) * E'.card ≤ k * P.card := hP_card
      _ ≤ k * (2 * P₁.card) := Nat.mul_le_mul_left k (by omega)
      _ = 2 * k * P₁.card := by ring
  · refine ⟨P₂, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hreal P₂ ?_, hno₂⟩
    calc (k - 1) * E'.card ≤ k * P.card := hP_card
      _ ≤ k * (2 * P₂.card) := Nat.mul_le_mul_left k (by omega)
      _ = 2 * k * P₂.card := by ring

end Papers.arxiv_2409_04809
