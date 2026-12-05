module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eion Mulrenin, Cosmin Pohoata, Dmitrii
   Zakharov, "Color avoidance for monotone paths", arXiv:2411.19823,
   https://arxiv.org/abs/2411.19823. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19823.Defs
public import Papers.arxiv_2411_19823.Characterization
public import Papers.arxiv_2411_19823.MoshkovitzShapira
public import PaperLib.Analysis.SpecialFunctions.BinaryTower
public import PaperLib.Combinatorics.Digraph.MajorityTournament.Basic

import PaperLib.Combinatorics.Digraph.MajorityTournament.TwoMajority
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.PiLex

/-!
# Quantitative Upper Bounds for Color-Avoiding Monotone Paths

This module formalizes the trivial bounds of Sections 1.1–1.2, the majority-tournament domination
theorem of Section 2.2, and the main polynomial and reduced-tower upper bounds of Sections 3 and 4
of arXiv:2411.19823 (*Color Avoidance for Monotone Paths*, Eion Mulrenin, Cosmin Pohoata, and
Dmitrii Zakharov):

1. **Section 1.1–1.2 color-grouping bounds**:
   - `colorAvoidingRamsey_two_three_two_le_MS`, `colorAvoidingRamsey_two_three_two_le`:
     $A_2(n; 3, 2) \le MS_2(n; 2) = n^2 + 1$.
   - `colorAvoidingRamsey_three_three_two_le_MS`, `colorAvoidingRamsey_three_three_two_le`:
     $A_3(n; 3, 2) \le MS_3(n; 2) = \binom{2n}{n} + 1$.
   - `colorAvoidingRamsey_le_MS_ceil_le_tower`:
     $A_k(n; r, s) \le MS_k(n; \lceil r/s \rceil) \le T_{k-2}(2 n^{\lceil r/s \rceil})$.
2. **Section 2.2 majority-tournament domination theorem (`\ref{kmaj}`)**:
   - `kmaj_two`: $f(T) \le 3$ for every finite $2$-majority tournament $T$.
   - `kmaj_general`: $f(T) \le C K \log K$ for every finite $K$-majority tournament $T$ ($K \ge 2$).
3. **Section 3.1 ($r = 3, s = 2$, $k = 3$)**:
   - `colorAvoidingRamsey_three_three_two_le_pow_nine`: $A_3(n; 3, 2) \le n^9$ for $2 \le n$,
     via cyclic lexicographic orders and ABKKW's $2$-majority domination bound $f(T) \le 3$.
4. **Theorem `\ref{main3}` and Theorem `\ref{maink}`**:
   - `main3`: $A_3(n; r, s) \le n^{C \binom{r}{s}^2 \log \binom{r}{s}}$ for $n \ge 3$ and
     $r > s > r / 2$.
   - `maink`: $A_k(n; r, s) \le T_{k-3}\bigl(n^{C \binom{r}{s}^2 \log \binom{r}{s}}\bigr)$ for
     $n \ge k \ge 3$ and $r > s > r / 2$, via ABKKW's general $K$-majority domination bound and
     the `(k - 2)`-uniform `2`-edge monotone-path reduction to Theorem `\ref{MS}`.

## Main declarations

- `Papers.arxiv_2411_19823.colorAvoidingRamsey_two_three_two_le_MS`
- `Papers.arxiv_2411_19823.colorAvoidingRamsey_two_three_two_le`
- `Papers.arxiv_2411_19823.colorAvoidingRamsey_three_three_two_le_MS`
- `Papers.arxiv_2411_19823.colorAvoidingRamsey_three_three_two_le`
- `Papers.arxiv_2411_19823.colorAvoidingRamsey_le_MS_ceil_le_tower`
- `Papers.arxiv_2411_19823.kmaj_two`, `Papers.arxiv_2411_19823.kmaj_general`
- `Papers.arxiv_2411_19823.colorAvoidingRamsey_three_three_two_le_pow_nine`
- `Papers.arxiv_2411_19823.main3`
- `Papers.arxiv_2411_19823.maink`

## Source correspondence

- `pohoata_2025.tex`:
  - Line 179: `colorAvoidingRamsey_two_three_two_le_MS`, `colorAvoidingRamsey_two_three_two_le`.
  - Lines 186–188: `colorAvoidingRamsey_three_three_two_le_MS`,
    `colorAvoidingRamsey_three_three_two_le`, `colorAvoidingRamsey_le_MS_ceil_le_tower`.
  - Theorem `\label{kmaj}` (lines 257–263): `kmaj_two`, `kmaj_general`.
  - Section 3.1 (lines 271–325): `colorAvoidingRamsey_three_three_two_le_pow_nine`.
  - Theorem `\label{main3}` (lines 192–197, Section 3.2 lines 332–397): `main3`.
  - Theorem `\label{maink}` (lines 201–206, Section 4 lines 405–452): `maink`.

## Formalization Notes

None.
-/

public section

namespace Digraph

abbrev IsKMajorityTournament {V : Type*} (D : _root_.Digraph V) (k : ℕ) : Prop :=
  PaperLib.Digraph.IsKMajorityTournament D k

noncomputable abbrev dominationNumber {V : Type*} [Fintype V] (D : _root_.Digraph V) : ℕ :=
  PaperLib.Digraph.dominationNumber D

end Digraph

namespace Papers.arxiv_2411_19823

open Finset

/-! ### 1. Color-Grouping Trivial Bounds (Sections 1.1 and 1.2) -/

section ColorGroupingBounds

/-- Color-grouping bound `A_2(n; 3, 2) ≤ MS_2(n; 2)`. -/
theorem colorAvoidingRamsey_two_three_two_le_MS (n : ℕ) :
    colorAvoidingRamsey 2 n 3 2 ≤ MS 2 n 2 := by
  simpa using colorAvoidingRamsey_le_MS_ceil (k := 2) (n := n) (r := 3) (s := 2) (by decide)

/-- Trivial Erdős–Szekeres upper bound `A_2(n; 3, 2) ≤ n ^ 2 + 1` for `3 ≤ n`. -/
theorem colorAvoidingRamsey_two_three_two_le {n : ℕ} (hn : 3 ≤ n) :
    colorAvoidingRamsey 2 n 3 2 ≤ n ^ 2 + 1 :=
  (colorAvoidingRamsey_two_three_two_le_MS n).trans_eq (erdos_szekeres_two hn)

/-- Color-grouping bound `A_3(n; 3, 2) ≤ MS_3(n; 2)`. -/
theorem colorAvoidingRamsey_three_three_two_le_MS (n : ℕ) :
    colorAvoidingRamsey 3 n 3 2 ≤ MS 3 n 2 := by
  simpa using colorAvoidingRamsey_le_MS_ceil (k := 3) (n := n) (r := 3) (s := 2) (by decide)

/-- Trivial Erdős–Szekeres upper bound `A_3(n; 3, 2) ≤ (2 * n).choose n + 1` for `4 ≤ n`. -/
theorem colorAvoidingRamsey_three_three_two_le {n : ℕ} (hn : 4 ≤ n) :
    colorAvoidingRamsey 3 n 3 2 ≤ (2 * n).choose n + 1 :=
  (colorAvoidingRamsey_three_three_two_le_MS n).trans_eq (erdos_szekeres_three hn)

/-- General color-grouping bound and Moshkovitz–Shapira tower upper bound:
`A_k(n; r, s) ≤ MS_k(n; ⌈r / s⌉) ≤ T_{k - 2}(2 * n ^ ⌈r / s⌉)` for `3 ≤ k ≤ n` and `1 ≤ s < r`.
-/
theorem colorAvoidingRamsey_le_MS_ceil_le_tower {k n r s : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hs : 1 ≤ s) (hsr : s < r) :
    colorAvoidingRamsey k n r s ≤ MS k n ((r + s - 1) / s) ∧
      MS k n ((r + s - 1) / s) ≤ Nat.iterExpTwo (k - 2) (2 * n ^ ((r + s - 1) / s)) := by
  refine ⟨colorAvoidingRamsey_le_MS_ceil hs, ?_⟩
  let q : ℕ := (r + s - 1) / s
  have hq : 2 ≤ q := by
    rw [Nat.le_div_iff_mul_le hs]
    omega
  have hn2 : 2 ≤ n := by omega
  have hms := moshkovitz_shapira_upper hk hq hn2
  have hpow : 2 * n ^ (q - 1) ≤ 2 * n ^ q :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : q - 1 ≤ q))
  exact hms.trans (Nat.monotone_iterExpTwo (k - 2) hpow)

end ColorGroupingBounds

/-! ### 2. Cyclic Lexicographic Orders and `K`-Majority Tournament Core -/

section MajorityTournamentCore

private def rotFun (M n : ℕ) (hM : 0 < M) (j : Fin M) (x : Fin M → Fin n) :
    Lex (Fin M → Fin n) :=
  toLex fun t : Fin M ↦ x ⟨(j.1 + t.1) % M, Nat.mod_lt _ hM⟩

private theorem rotFun_injective (M n : ℕ) (hM : 0 < M) (j : Fin M) :
    Function.Injective (rotFun M n hM j) := by
  intro x y hxy
  ext u
  let t : Fin M := ⟨(M - j.1 + u.1) % M, Nat.mod_lt _ hM⟩
  have hmod : (j.1 + t.1) % M = u.1 := by
    dsimp only [t]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hadd : j.1 + (M - j.1 + u.1) = M + u.1 := by omega
    rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt u.2]
  have hval := congrFun (congrArg ofLex hxy) t
  dsimp only [rotFun, ofLex_toLex] at hval
  have hidx : (⟨(j.1 + t.1) % M, Nat.mod_lt _ hM⟩ : Fin M) = u := Fin.ext hmod
  rw [hidx] at hval
  exact congrArg Fin.val hval

@[instance_reducible]
private noncomputable def cyclicOrder (M n : ℕ) (hM : 0 < M) (j : Fin M) :
    LinearOrder (Fin M → Fin n) :=
  LinearOrder.lift' (rotFun M n hM j) (rotFun_injective M n hM j)

private theorem cyclicOrder_lt_of_coord_lt {M n : ℕ} (hM : 0 < M) (j : Fin M)
    {x y : Fin M → Fin n} (hxy : x j < y j) :
    @LT.lt (Fin M → Fin n) (cyclicOrder M n hM j).toLT x y := by
  change rotFun M n hM j x < rotFun M n hM j y
  refine ⟨⟨0, hM⟩, fun t ht ↦ ?_, ?_⟩
  · exfalso
    have ht' : t.1 < 0 := ht
    omega
  · change x ⟨(j.1 + 0) % M, Nat.mod_lt _ hM⟩ < y ⟨(j.1 + 0) % M, Nat.mod_lt _ hM⟩
    have hidx : (⟨(j.1 + 0) % M, Nat.mod_lt _ hM⟩ : Fin M) = j :=
      Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
    rwa [hidx]

private def consEmb {m N : ℕ} (u : Fin N) (v : Fin m ↪o Fin N)
    (hu : ∀ j : Fin m, u < v j) : Fin (m + 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (Fin.cons u v) fun a b hab ↦ by
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ j => exact hu j
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ j =>
        simpa [Fin.cons_succ] using v.strictMono (Fin.succ_lt_succ_iff.mp hab)

private theorem consEmb_zero {m N : ℕ} (u : Fin N) (v : Fin m ↪o Fin N)
    (hu : ∀ j : Fin m, u < v j) : consEmb u v hu 0 = u :=
  rfl

private theorem consEmb_succ {m N : ℕ} (u : Fin N) (v : Fin m ↪o Fin N)
    (hu : ∀ j : Fin m, u < v j) (j : Fin m) : consEmb u v hu j.succ = v j :=
  rfl

private def castOrderEmb {a b N : ℕ} (v : Fin a ↪o Fin N) (h : a = b) : Fin b ↪o Fin N :=
  (Fin.castOrderIso h).symm.toOrderEmbedding.trans v

private theorem castOrderEmb_apply {a b N : ℕ} (v : Fin a ↪o Fin N) (h : a = b) (i : Fin b) :
    castOrderEmb v h i = v ⟨i.1, h ▸ i.2⟩ :=
  rfl

private theorem r_le_choose_of_lt {r s : ℕ} (hs : 1 ≤ s) (hsr : s < r) : r ≤ r.choose s := by
  induction r generalizing s with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le (by omega : s ≤ r) with rfl | hlt
    · simp [Nat.choose_succ_self_right]
    · rcases eq_or_lt_of_le hs with rfl | hs2
      · simp
      · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
        have ih1 := ih (s := s') (by omega) (by omega)
        have ih2 := ih (s := s' + 1) hs hlt
        omega

private theorem majority_params {r s : ℕ} (hsr : s < r) (hrs : r < 2 * s) :
    1 ≤ s ∧ 3 ≤ r ∧ 3 ≤ r.choose s ∧ 2 ≤ r.choose s / 2 + 1 ∧
      r.choose s ≤ 2 * (r.choose s / 2 + 1) - 1 ∧
      r.choose s / 2 + 1 ≤ (r - 1).choose (s - 1) := by
  have hs1 : 1 ≤ s := by omega
  have hr3 : 3 ≤ r := by omega
  have hM3 : 3 ≤ r.choose s := hr3.trans (r_le_choose_of_lt hs1 hsr)
  have hK2 : 2 ≤ r.choose s / 2 + 1 := by omega
  have hM_le : r.choose s ≤ 2 * (r.choose s / 2 + 1) - 1 := by omega
  have hmul : s * r.choose s = r * (r - 1).choose (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have h := (Nat.add_one_mul_choose_eq r' s').symm
    simpa [mul_comm] using h
  have hpos : 0 < (r - 1).choose (s - 1) := Nat.choose_pos (by omega : s - 1 ≤ r - 1)
  have hlt_mul : s * r.choose s < s * (2 * (r - 1).choose (s - 1)) := by
    calc s * r.choose s = r * (r - 1).choose (s - 1) := hmul
      _ < (2 * s) * (r - 1).choose (s - 1) := Nat.mul_lt_mul_of_pos_right hrs hpos
      _ = s * (2 * (r - 1).choose (s - 1)) := by ring
  have hM_lt : r.choose s < 2 * (r - 1).choose (s - 1) := Nat.lt_of_mul_lt_mul_left hlt_mul
  have hK_le : r.choose s / 2 + 1 ≤ (r - 1).choose (s - 1) := by omega
  exact ⟨hs1, hr3, hM3, hK2, hM_le, hK_le⟩

private theorem card_containing_color {r s : ℕ} (hs : 1 ≤ s) (c : Fin r) :
    (Finset.univ.filter fun i : Fin (r.choose s) ↦
      c ∈ ((sSubsetEquivFin r s).symm i).1).card = (r - 1).choose (s - 1) := by
  classical
  let e := sSubsetEquivFin r s
  let T : Finset (Fin (r.choose s)) := Finset.univ.filter fun i ↦ c ∈ (e.symm i).1
  let P : Finset (Finset (Fin r)) := (Finset.univ.erase c).powersetCard (s - 1)
  have hbij : P.card = T.card := by
    refine Finset.card_bij
      (fun A hA ↦ e ⟨insert c A, by
        rw [Finset.mem_powersetCard] at hA
        have hcA : c ∉ A := fun hc ↦ (Finset.mem_erase.mp (hA.1 hc)).1 rfl
        rw [Finset.card_insert_of_notMem hcA, hA.2]
        omega⟩)
      (fun A hA ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
        exact Finset.mem_insert_self c A)
      (fun A₁ h1 A₂ h2 heq ↦ by
        have hsub := congrArg Subtype.val (e.injective heq)
        dsimp only at hsub
        rw [Finset.mem_powersetCard] at h1 h2
        have hc1 : c ∉ A₁ := fun hc ↦ (Finset.mem_erase.mp (h1.1 hc)).1 rfl
        have hc2 : c ∉ A₂ := fun hc ↦ (Finset.mem_erase.mp (h2.1 hc)).1 rfl
        have herase := congrArg (fun S ↦ S.erase c) hsub
        simpa [Finset.erase_insert hc1, Finset.erase_insert hc2] using herase)
      (fun i hi ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(e.symm i).1.erase c, ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
          · rw [Finset.card_erase_of_mem hi, (e.symm i).2]
        · apply e.symm.injective
          apply Subtype.ext
          rw [e.symm_apply_apply]
          exact Finset.insert_erase hi)
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, Fintype.card_fin]

private noncomputable def longestVec {k n r s N : ℕ} (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r)
    (t : Fin (k - 1) ↪o Fin N) : Fin (r.choose s) → Fin n :=
  fun i ↦ ⟨longestPathEnd k n N Δ ((sSubsetEquivFin r s).symm i).1 t,
    longestPathEnd_lt hn Δ _ t⟩

private noncomputable def endPredSet {k n r s N : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r)
    (u : Fin (k - 2) ↪o Fin N) : Finset (Fin (r.choose s) → Fin n) :=
  let hpos : 0 < k - 2 := by omega
  Finset.univ.image fun a : {a : Fin N // a < u ⟨0, hpos⟩} ↦
    longestVec hn Δ (castOrderEmb (consEmb a.1 u fun j ↦
      lt_of_lt_of_le a.2 (u.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))) (by omega))

@[instance_reducible]
private noncomputable def majorityOrders {k n r s N : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hM : 0 < r.choose s) (K : ℕ)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r)
    (u : Fin (k - 2) ↪o Fin N) :
    Fin (2 * K - 1) → LinearOrder ↥(endPredSet (s := s) hk hn Δ u) :=
  fun a ↦
    @Subtype.instLinearOrder _ (cyclicOrder (r.choose s) n hM
      ⟨if a.1 < r.choose s then a.1 else 0, by split_ifs <;> omega⟩)
      (· ∈ endPredSet (s := s) hk hn Δ u)

private theorem exists_majority_domSet_ne {k n r s N : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hsr : s < r) (hrs : r < 2 * s)
    (Δ : {e : Finset (Fin N) // e.card = k} → Fin r)
    (havoid : ¬ HasColorAvoidingTightPath k n s N Δ) (d : ℕ)
    (hdom : ∀ u : Fin (k - 2) ↪o Fin N,
      let M := r.choose s
      let K := M / 2 + 1
      let P := majorityOrders hk hn (by have := majority_params hsr hrs; omega) K Δ u
      let T : Digraph ↥(endPredSet (s := s) hk hn Δ u) := PaperLib.Digraph.majorityAdj P K
      ∃ D : Finset ↥(endPredSet (s := s) hk hn Δ u),
        PaperLib.Digraph.IsDominatingSet T (D : Set _) ∧ D.card ≤ d) :
    ∃ D : (Fin (k - 2) ↪o Fin N) → Finset (Fin (r.choose s) → Fin n),
      (∀ u, (D u).card ≤ d) ∧
      ∀ w : Fin (k - 1) ↪o Fin N,
        D (castOrderEmb (orderEmbInit w) (by omega)) ≠
          D (castOrderEmb (orderEmbTail w) (by omega)) := by
  classical
  obtain ⟨hs1, -, hM3, hK2, hM_le, hK_le⟩ := majority_params hsr hrs
  set M := r.choose s
  set K := M / 2 + 1
  have hMpos : 0 < M := by omega
  let Dsub : ∀ u : Fin (k - 2) ↪o Fin N, Finset ↥(endPredSet (s := s) hk hn Δ u) :=
    fun u ↦ (hdom u).choose
  let D : (Fin (k - 2) ↪o Fin N) → Finset (Fin M → Fin n) :=
    fun u ↦ (Dsub u).image Subtype.val
  refine ⟨D, fun u ↦ (Finset.card_image_le).trans (hdom u).choose_spec.2, fun w hEq ↦ ?_⟩
  let u₁ : Fin (k - 2) ↪o Fin N := castOrderEmb (orderEmbInit w) (by omega)
  let u₂ : Fin (k - 2) ↪o Fin N := castOrderEmb (orderEmbTail w) (by omega)
  have hpos_k2 : 0 < k - 2 := by omega
  have hpos_k1 : 0 < k - 1 := by omega
  have hw0_lt : w ⟨0, hpos_k1⟩ < u₂ ⟨0, hpos_k2⟩ := by
    dsimp only [u₂]
    rw [castOrderEmb_apply, orderEmbTail_apply]
    exact w.strictMono (Fin.mk_lt_mk.mpr (by dsimp; omega))
  have hw_eq_cons : castOrderEmb (consEmb (w ⟨0, hpos_k1⟩) u₂ fun j ↦
      lt_of_lt_of_le hw0_lt (u₂.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))))
      (by omega : (k - 2) + 1 = k - 1) = w := by
    apply RelEmbedding.ext
    intro j
    rw [castOrderEmb_apply]
    by_cases hj : j.1 = 0
    · have h0 : (⟨j.1, by omega⟩ : Fin ((k - 2) + 1)) = 0 := Fin.ext hj
      rw [h0, consEmb_zero]
      exact congrArg w (Fin.ext hj.symm)
    · have hs1' : (⟨j.1, by omega⟩ : Fin ((k - 2) + 1)) =
          (⟨j.1 - 1, by omega⟩ : Fin (k - 2)).succ := Fin.ext (by
        change j.1 = (j.1 - 1) + 1
        omega)
      rw [hs1', consEmb_succ]
      dsimp only [u₂]
      rw [castOrderEmb_apply, orderEmbTail_apply]
      exact congrArg w (Fin.ext (by
        change j.1 - 1 + 1 = j.1
        omega))
  have hz_mem : longestVec (s := s) hn Δ w ∈ endPredSet (s := s) hk hn Δ u₂ := by
    simp only [endPredSet, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨w ⟨0, hpos_k1⟩, hw0_lt⟩, congrArg (longestVec hn Δ) hw_eq_cons⟩
  let zvec := longestVec (s := s) hn Δ w
  let zsub : ↥(endPredSet (s := s) hk hn Δ u₂) := ⟨zvec, hz_mem⟩
  let P₂ := majorityOrders hk hn hMpos K Δ u₂
  let T₂ : Digraph ↥(endPredSet (s := s) hk hn Δ u₂) := PaperLib.Digraph.majorityAdj P₂ K
  have hbeat : ∀ x ∈ endPredSet (s := s) hk hn Δ u₁,
      ∀ hx₂ : x ∈ endPredSet (s := s) hk hn Δ u₂,
      T₂.Adj zsub ⟨x, hx₂⟩ := fun x hx₁ hx₂ ↦ by
    simp only [endPredSet, Finset.mem_image, Finset.mem_univ, true_and] at hx₁
    obtain ⟨⟨a, ha⟩, rfl⟩ := hx₁
    let w' : Fin (k - 1) ↪o Fin N := castOrderEmb (consEmb a u₁ fun j ↦
      lt_of_lt_of_le ha (u₁.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))) (by omega)
    have ha_lt_w : ∀ j : Fin (k - 1), a < w j := fun j ↦ by
      have ha_lt0 : a < u₁ ⟨0, hpos_k2⟩ := ha
      have hu10 : u₁ ⟨0, hpos_k2⟩ = w ⟨0, hpos_k1⟩ := by
        dsimp only [u₁]
        rw [castOrderEmb_apply, orderEmbInit_apply]
      exact lt_of_lt_of_le (hu10 ▸ ha_lt0) (w.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
    let σ : Fin k ↪o Fin N := castOrderEmb (consEmb a w ha_lt_w) (by omega)
    have hσ_init : orderEmbInit σ = w' := by
      apply RelEmbedding.ext
      intro j
      rw [orderEmbInit_apply]
      dsimp only [σ, w']
      rw [castOrderEmb_apply, castOrderEmb_apply]
      by_cases hj : j.1 = 0
      · have h0a : (⟨j.1, by omega⟩ : Fin ((k - 1) + 1)) = 0 := Fin.ext hj
        have h0b : (⟨j.1, by omega⟩ : Fin ((k - 2) + 1)) = 0 := Fin.ext hj
        rw [h0a, h0b, consEmb_zero, consEmb_zero]
      · have hsa : (⟨j.1, by omega⟩ : Fin ((k - 1) + 1)) =
            (⟨j.1 - 1, by omega⟩ : Fin (k - 1)).succ := Fin.ext (by
          change j.1 = (j.1 - 1) + 1
          omega)
        have hsb : (⟨j.1, by omega⟩ : Fin ((k - 2) + 1)) =
            (⟨j.1 - 1, by omega⟩ : Fin (k - 2)).succ := Fin.ext (by
          change j.1 = (j.1 - 1) + 1
          omega)
        rw [hsa, hsb, consEmb_succ, consEmb_succ]
        dsimp only [u₁]
        rw [castOrderEmb_apply, orderEmbInit_apply]
    have hσ_tail : orderEmbTail σ = w := by
      apply RelEmbedding.ext
      intro j
      rw [orderEmbTail_apply]
      dsimp only [σ]
      rw [castOrderEmb_apply]
      have hs' : (⟨j.1 + 1, by omega⟩ : Fin ((k - 1) + 1)) = j.succ := Fin.ext rfl
      rw [hs', consEmb_succ]
    let c : Fin r := Δ ⟨Finset.univ.image σ, by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]⟩
    let goodIdx : Finset (Fin M) :=
      Finset.univ.filter fun i : Fin M ↦ c ∈ ((sSubsetEquivFin r s).symm i).1
    have hgood_card : goodIdx.card = (r - 1).choose (s - 1) := card_containing_color hs1 c
    let F_orders : Finset (Fin (2 * K - 1)) :=
      goodIdx.image fun i : Fin M ↦ ⟨i.1, lt_of_lt_of_le i.2 hM_le⟩
    have hF_card : F_orders.card = (r - 1).choose (s - 1) := by
      dsimp only [F_orders]
      rw [Finset.card_image_of_injective goodIdx
        (f := fun i : Fin M ↦ (⟨i.1, lt_of_lt_of_le i.2 hM_le⟩ : Fin (2 * K - 1)))
        (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)), hgood_card]
    rw [PaperLib.Digraph.majorityAdj_adj_iff_card_filter]
    refine (hK_le.trans_eq hF_card.symm).trans (Finset.card_le_card fun idx hidx ↦ ?_)
    rw [Finset.mem_image] at hidx
    obtain ⟨i, hi_mem, rfl⟩ := hidx
    rw [Finset.mem_filter] at hi_mem ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlt_coord : longestVec (s := s) hn Δ w' i < zvec i := by
      dsimp only [longestVec, zvec]
      rw [Fin.lt_def, ← hσ_init, ← hσ_tail]
      exact longestPathEnd_lt_of_extend (by omega) hn
        (le_of_eq ((sSubsetEquivFin r s).symm i).2) havoid σ hi_mem.2
    change @LT.lt ↥(endPredSet (s := s) hk hn Δ u₂) (P₂ ⟨i.1, lt_of_lt_of_le i.2 hM_le⟩).toLT
      ⟨longestVec hn Δ w', hx₂⟩ zsub
    change @LT.lt (Fin M → Fin n) (cyclicOrder M n hMpos
      ⟨if i.1 < M then i.1 else 0, by split_ifs <;> omega⟩).toLT (longestVec hn Δ w') zvec
    have hidx_eq : (⟨if i.1 < M then i.1 else 0, by split_ifs <;> omega⟩ : Fin M) = i :=
      Fin.ext (by simp [i.2])
    rw [hidx_eq]
    exact cyclicOrder_lt_of_coord_lt hMpos i hlt_coord
  have hz_not_D : zsub ∉ Dsub u₂ := by
    intro hzD
    have hz_in_D : zvec ∈ D u₁ := hEq ▸ Finset.mem_image_of_mem Subtype.val hzD
    have hz_in_S1 : zvec ∈ endPredSet (s := s) hk hn Δ u₁ := by
      rw [Finset.mem_image] at hz_in_D
      obtain ⟨y, _, hy⟩ := hz_in_D
      exact hy ▸ y.2
    exact PaperLib.Digraph.majorityAdj_irrefl P₂ (by omega : 1 ≤ K) zsub
      (hbeat zvec hz_in_S1 hz_mem)
  obtain ⟨xsub, hxD, hx_adj⟩ :=
    (PaperLib.Digraph.isDominatingSet_iff.mp (hdom u₂).choose_spec.1) zsub hz_not_D
  have hx_in_D : xsub.1 ∈ D u₁ := hEq ▸ Finset.mem_image_of_mem Subtype.val hxD
  have hx_in_S1 : xsub.1 ∈ endPredSet (s := s) hk hn Δ u₁ := by
    rw [Finset.mem_image] at hx_in_D
    obtain ⟨y, _, hy⟩ := hx_in_D
    exact hy ▸ y.2
  have hzx_adj : T₂.Adj zsub xsub := hbeat xsub.1 hx_in_S1 xsub.2
  rw [PaperLib.Digraph.majorityAdj_adj_iff_card_filter] at hx_adj hzx_adj
  let S₁ := Finset.univ.filter fun j : Fin (2 * K - 1) ↦ @LT.lt _ (P₂ j).toLT zsub xsub
  let S₂ := Finset.univ.filter fun j : Fin (2 * K - 1) ↦ @LT.lt _ (P₂ j).toLT xsub zsub
  have hK_S1 : K ≤ S₁.card := hx_adj
  have hK_S2 : K ≤ S₂.card := hzx_adj
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
    @lt_asymm _ (P₂ j).toPreorder _ _ h1 h2
  have hunion := Finset.card_union_of_disjoint hdisj
  have hle_univ : (S₁ ∪ S₂).card ≤ 2 * K - 1 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

end MajorityTournamentCore

/-! ### 3. Majority-Tournament Theorem `\ref{kmaj}` (Section 2.2) -/

section MajorityTheorem

/-- First part of Theorem `\ref{kmaj}` (Alon–Brightwell–Kierstead–Kostochka–Winkler 2006):
every finite `2`-majority tournament `T` has domination number `f(T) ≤ 3`. -/
theorem kmaj_two {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsKMajorityTournament 2) :
    T.dominationNumber ≤ 3 :=
  PaperLib.Digraph.IsKMajorityTournament.dominationNumber_le_three hT

/-- Second part of Theorem `\ref{kmaj}` (Alon–Brightwell–Kierstead–Kostochka–Winkler 2006):
there is an absolute constant `C > 0` such that every finite `K`-majority tournament `T`
(`K ≥ 2`) satisfies `f(T) ≤ C * K * log K`. -/
theorem kmaj_general :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] {T : Digraph V} {K : ℕ},
      2 ≤ K → T.IsKMajorityTournament K →
        (T.dominationNumber : ℝ) ≤ C * (K : ℝ) * Real.log (K : ℝ) :=
  PaperLib.Digraph.exists_abkkw_const_dominationNumber_le

end MajorityTheorem

/-! ### 4. Subset-Size Counting, Section 3.1, and Theorems `\ref{main3}` & `\ref{maink}` -/

section BoundsMain

private theorem card_smallSubset_eq_sum_choose {α : Type*} [Fintype α] (d : ℕ) :
    Fintype.card {F : Finset α // F.card ≤ d} =
      ∑ i ∈ Finset.range (d + 1), (Fintype.card α).choose i := by
  classical
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun F : Finset α ↦ F.card ≤ d) =
      (Finset.range (d + 1)).biUnion fun i ↦ (Finset.univ : Finset α).powersetCard i := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨F.card, h, rfl⟩, fun ⟨_, hi, hF⟩ ↦ hF ▸ hi⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    change Disjoint ((Finset.univ : Finset α).powersetCard i)
      ((Finset.univ : Finset α).powersetCard j)
    rw [Finset.disjoint_left]
    intro F hFi hFj
    rw [Finset.mem_powersetCard] at hFi hFj
    exact hij (hFi.2.symm.trans hFj.2)

private noncomputable def smallSubsetToVec {M n d : ℕ} (L₀ : LinearOrder (Fin M → Fin n))
    (F : {F : Finset (Fin M → Fin n) // F.card ≤ d}) : Fin d → Option (Fin M → Fin n) :=
  fun i ↦ if hi : i.1 < F.1.card then
    some ((@Finset.orderEmbOfFin _ L₀ F.1 F.1.card rfl) ⟨i.1, hi⟩)
  else none

private theorem smallSubsetToVec_injective {M n d : ℕ} (L₀ : LinearOrder (Fin M → Fin n)) :
    Function.Injective (smallSubsetToVec (M := M) (n := n) (d := d) L₀) := by
  intro F₁ F₂ hEq
  have hcard : F₁.1.card = F₂.1.card := by
    rcases lt_trichotomy F₁.1.card F₂.1.card with hlt | h | hgt
    · have hval := congrFun hEq ⟨F₁.1.card, lt_of_lt_of_le hlt F₂.2⟩
      simp only [smallSubsetToVec, dite_eq_right (Nat.lt_irrefl _), dite_eq_left hlt] at hval
      exact absurd hval (by simp)
    · exact h
    · have hval := congrFun hEq ⟨F₂.1.card, lt_of_lt_of_le hgt F₁.2⟩
      simp only [smallSubsetToVec, dite_eq_right (Nat.lt_irrefl _), dite_eq_left hgt] at hval
      exact absurd hval (by simp)
  apply Subtype.ext
  ext x
  have himg : ∀ (F : Finset (Fin M → Fin n)) (x : Fin M → Fin n),
      x ∈ F ↔ ∃ i : Fin F.card, (@Finset.orderEmbOfFin _ L₀ F F.card rfl) i = x := by
    intro F x
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ @Finset.orderEmbOfFin_mem _ L₀ F F.card rfl i⟩
    have hmem : x ∈ (Finset.univ.image (@Finset.orderEmbOfFin _ L₀ F F.card rfl)) := by
      have hcard_img : (Finset.univ.image (@Finset.orderEmbOfFin _ L₀ F F.card rfl)).card =
          F.card := by
        rw [Finset.card_image_of_injective _ (@Finset.orderEmbOfFin _ L₀ F F.card rfl).injective,
          Finset.card_univ, Fintype.card_fin]
      have hsub : Finset.univ.image (@Finset.orderEmbOfFin _ L₀ F F.card rfl) ⊆ F := by
        intro y hy
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        exact @Finset.orderEmbOfFin_mem _ L₀ F F.card rfl j
      rwa [Finset.eq_of_subset_of_card_le hsub hcard_img.ge]
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hmem
  rw [himg F₁.1 x, himg F₂.1 x]
  constructor
  · rintro ⟨i, rfl⟩
    have hval := congrFun hEq ⟨i.1, lt_of_lt_of_le i.2 F₁.2⟩
    dsimp only [smallSubsetToVec] at hval
    rw [dite_eq_left i.2, dite_eq_left (hcard ▸ i.2)] at hval
    exact ⟨⟨i.1, hcard ▸ i.2⟩, (Option.some.inj hval).symm⟩
  · rintro ⟨i, rfl⟩
    have hval := congrFun hEq ⟨i.1, lt_of_lt_of_le i.2 F₂.2⟩
    dsimp only [smallSubsetToVec] at hval
    rw [dite_eq_left (hcard.symm ▸ i.2), dite_eq_left i.2] at hval
    exact ⟨⟨i.1, hcard.symm ▸ i.2⟩, Option.some.inj hval⟩

private theorem card_smallSubset_le {M n d : ℕ} (hM : 0 < M) :
    Fintype.card {F : Finset (Fin M → Fin n) // F.card ≤ d} ≤ (n ^ M + 1) ^ d := by
  let L₀ := cyclicOrder M n hM ⟨0, hM⟩
  have hle := Fintype.card_le_of_injective _ (smallSubsetToVec_injective (d := d) L₀)
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using hle

private theorem two_le_card_smallSubset {M n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    2 ≤ Fintype.card {F : Finset (Fin M → Fin n) // F.card ≤ d} := by
  let x₀ : Fin M → Fin n := fun _ ↦ ⟨0, hn⟩
  let a : {F : Finset (Fin M → Fin n) // F.card ≤ d} := ⟨∅, Nat.zero_le d⟩
  let b : {F : Finset (Fin M → Fin n) // F.card ≤ d} := ⟨{x₀}, by simpa using hd⟩
  have hne : a ≠ b := fun h ↦ by
    have hsub := congrArg Subtype.val h
    exact Finset.empty_ne_singleton x₀ hsub
  have hpair : ({a, b} : Finset {F : Finset (Fin M → Fin n) // F.card ≤ d}).card = 2 :=
    Finset.card_pair hne
  exact hpair ▸ Finset.card_le_univ {a, b}

private theorem sum_choose_three_lt_cube {X : ℕ} (hX : 2 ≤ X) :
    ∑ i ∈ Finset.range 4, X.choose i < X ^ 3 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right]
  have h2 : 2 * X.choose 2 = X * (X - 1) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose X 2).symm
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.factorial_two,
      Nat.sub_zero] at h
    exact h.trans (mul_comm (X - 1) X)
  have h3 : 6 * X.choose 3 = X * (X - 1) * (X - 2) := by
    have h := (Nat.descFactorial_eq_factorial_mul_choose X 3).symm
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      show Nat.factorial 3 = 6 by decide, Nat.sub_zero] at h
    exact h.trans (by ring)
  have hmul : 6 * (1 + X + X.choose 2 + X.choose 3) < 6 * X ^ 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hX
    have h2' : 2 * (2 + m).choose 2 = (2 + m) * (1 + m) := by
      simpa [show 2 + m - 1 = 1 + m by omega] using h2
    have h3' : 6 * (2 + m).choose 3 = (2 + m) * (1 + m) * m := by
      simpa [show 2 + m - 1 = 1 + m by omega, show 2 + m - 2 = m by omega] using h3
    nlinarith
  omega

private theorem colorAvoidingRamsey_three_le_card_smallSubset_succ {n r s d : ℕ}
    (hn : 1 ≤ n) (hsr : s < r) (hrs : r < 2 * s)
    (hdom : ∀ {V : Type} [Fintype V] {T : Digraph V},
      PaperLib.Digraph.IsKMajorityTournament T (r.choose s / 2 + 1) →
        ∃ D : Finset V, PaperLib.Digraph.IsDominatingSet T (D : Set V) ∧ D.card ≤ d) :
    colorAvoidingRamsey 3 n r s ≤
      Fintype.card {F : Finset (Fin (r.choose s) → Fin n) // F.card ≤ d} + 1 := by
  obtain ⟨hs1, -, hM3, hK2, -, -⟩ := majority_params hsr hrs
  set N := Fintype.card {F : Finset (Fin (r.choose s) → Fin n) // F.card ≤ d} + 1
  rw [colorAvoidingRamsey_le_iff hs1, isColorAvoidingRamsey_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨Δ, havoid⟩ := hnot
  obtain ⟨D, hD_card, hD_ne⟩ := exists_majority_domSet_ne (k := 3) (n := n) (r := r) (s := s)
    (N := N) (by decide) hn hsr hrs Δ havoid d fun u ↦ by
      let M := r.choose s
      let K := M / 2 + 1
      let P := majorityOrders (by decide) hn (by omega : 0 < r.choose s) K Δ u
      let T : Digraph ↥(endPredSet (s := s) (by decide) hn Δ u) :=
        PaperLib.Digraph.majorityAdj P K
      have hT : PaperLib.Digraph.IsKMajorityTournament T K := ⟨by omega, P, rfl⟩
      exact hdom hT
  let singletonEmb : Fin N → (Fin (3 - 2) ↪o Fin N) := fun v ↦
    castOrderEmb (OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ v) fun x y hxy ↦
      absurd (Subsingleton.elim x y ▸ hxy) (lt_irrefl _)) (by decide : 1 = 3 - 2)
  let Φ : Fin N → {F : Finset (Fin (r.choose s) → Fin n) // F.card ≤ d} :=
    fun v ↦ ⟨D (singletonEmb v), hD_card _⟩
  have hΦ_inj : Function.Injective Φ := by
    intro a b hEq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · let w : Fin (3 - 1) ↪o Fin N :=
        OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i.1 = 0 then a else b) fun x y hxy ↦ by
          fin_cases x <;> fin_cases y <;> simp_all
      have hw_init : castOrderEmb (orderEmbInit w) (by decide : 3 - 1 - 1 = 3 - 2) =
          singletonEmb a := by
        apply RelEmbedding.ext; intro j
        rw [castOrderEmb_apply, orderEmbInit_apply]
        simp [w, singletonEmb, castOrderEmb_apply]; rfl
      have hw_tail : castOrderEmb (orderEmbTail w) (by decide : 3 - 1 - 1 = 3 - 2) =
          singletonEmb b := by
        apply RelEmbedding.ext; intro j
        rw [castOrderEmb_apply, orderEmbTail_apply]
        simp [w, singletonEmb, castOrderEmb_apply]; rfl
      have hneq := hD_ne w
      rw [hw_init, hw_tail] at hneq
      exact absurd (congrArg Subtype.val hEq) hneq
    · rfl
    · let w : Fin (3 - 1) ↪o Fin N :=
        OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i.1 = 0 then b else a) fun x y hxy ↦ by
          fin_cases x <;> fin_cases y <;> simp_all
      have hw_init : castOrderEmb (orderEmbInit w) (by decide : 3 - 1 - 1 = 3 - 2) =
          singletonEmb b := by
        apply RelEmbedding.ext; intro j
        rw [castOrderEmb_apply, orderEmbInit_apply]
        simp [w, singletonEmb, castOrderEmb_apply]; rfl
      have hw_tail : castOrderEmb (orderEmbTail w) (by decide : 3 - 1 - 1 = 3 - 2) =
          singletonEmb a := by
        apply RelEmbedding.ext; intro j
        rw [castOrderEmb_apply, orderEmbTail_apply]
        simp [w, singletonEmb, castOrderEmb_apply]; rfl
      have hneq := hD_ne w
      rw [hw_init, hw_tail] at hneq
      exact absurd (congrArg Subtype.val hEq.symm) hneq
  have hle_card := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_fin] at hle_card
  omega

/-- Section 3.1 explicit polynomial bound `A_3(n; 3, 2) ≤ n ^ 9` for all `2 ≤ n`. -/
theorem colorAvoidingRamsey_three_three_two_le_pow_nine {n : ℕ} (hn : 2 ≤ n) :
    colorAvoidingRamsey 3 n 3 2 ≤ n ^ 9 := by
  have hle := colorAvoidingRamsey_three_le_card_smallSubset_succ (n := n) (r := 3) (s := 2) (d := 3)
    (by omega) (by decide) (by decide) fun hT ↦
      PaperLib.Digraph.IsKMajorityTournament.exists_isDominatingSet_card_le_three hT
  have hcard : Fintype.card {F : Finset (Fin (Nat.choose 3 2) → Fin n) // F.card ≤ 3} =
      ∑ i ∈ Finset.range 4, (n ^ 3).choose i := by
    rw [card_smallSubset_eq_sum_choose, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show Nat.choose 3 2 = 3 by decide]
  have hX : 2 ≤ n ^ 3 := by
    have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  have hlt : ∑ i ∈ Finset.range 4, (n ^ 3).choose i < (n ^ 3) ^ 3 :=
    sum_choose_three_lt_cube hX
  have hpow9 : (n ^ 3) ^ 3 = n ^ 9 := by ring
  omega

private theorem colorAvoidingRamsey_le_MS_card_smallSubset {k n r s d : ℕ}
    (hk : 4 ≤ k) (hn : 1 ≤ n) (hsr : s < r) (hrs : r < 2 * s)
    (hdom : ∀ {V : Type} [Fintype V] {T : Digraph V},
      PaperLib.Digraph.IsKMajorityTournament T (r.choose s / 2 + 1) →
        ∃ D : Finset V, PaperLib.Digraph.IsDominatingSet T (D : Set V) ∧ D.card ≤ d) :
    colorAvoidingRamsey k n r s ≤
      MS (k - 2) 2 (Fintype.card {F : Finset (Fin (r.choose s) → Fin n) // F.card ≤ d}) := by
  obtain ⟨hs1, -, hM3, hK2, -, -⟩ := majority_params hsr hrs
  set R_col := Fintype.card {F : Finset (Fin (r.choose s) → Fin n) // F.card ≤ d}
  set N := MS (k - 2) 2 R_col
  rw [colorAvoidingRamsey_le_iff hs1, isColorAvoidingRamsey_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨Δ, havoid⟩ := hnot
  obtain ⟨D, hD_card, hD_ne⟩ := exists_majority_domSet_ne (k := k) (n := n) (r := r) (s := s)
    (N := N) (by omega) hn hsr hrs Δ havoid d fun u ↦ by
      let M := r.choose s
      let K := M / 2 + 1
      let P := majorityOrders (by omega) hn (by omega : 0 < r.choose s) K Δ u
      let T : Digraph ↥(endPredSet (s := s) (by omega) hn Δ u) :=
        PaperLib.Digraph.majorityAdj P K
      have hT : PaperLib.Digraph.IsKMajorityTournament T K := ⟨by omega, P, rfl⟩
      exact hdom hT
  let eFin : {F : Finset (Fin (r.choose s) → Fin n) // F.card ≤ d} ≃ Fin R_col :=
    Fintype.equivFin _
  let Δ' : {e : Finset (Fin N) // e.card = k - 2} → Fin R_col :=
    fun e ↦ eFin ⟨D (e.1.orderEmbOfFin e.2), hD_card _⟩
  have hmono : HasMonoTightPath (k - 2) 2 N Δ' :=
    isMonotonePathRamsey_iff.mp (isMonotonePathRamsey_MS (k := k - 2) (n := 2) (r := R_col)) Δ'
  rw [hasMonoTightPath_iff] at hmono
  obtain ⟨v, c, hv⟩ := hmono
  let w : Fin (k - 1) ↪o Fin N := castOrderEmb v (by omega : 2 + (k - 2) - 1 = k - 1)
  have hedge0 : (monotoneTightPathEdge (k - 2) 2 v ⟨0, by decide⟩).1.orderEmbOfFin
      (monotoneTightPathEdge (k - 2) 2 v ⟨0, by decide⟩).2 =
      castOrderEmb (orderEmbInit w) (by omega : k - 1 - 1 = k - 2) := by
    have himg : (monotoneTightPathEdge (k - 2) 2 v ⟨0, by decide⟩).1 =
        Finset.univ.image (castOrderEmb (orderEmbInit w) (by omega : k - 1 - 1 = k - 2)) := by
      ext x
      simp only [mem_monotoneTightPathEdge_iff, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
      · rw [castOrderEmb_apply, orderEmbInit_apply, castOrderEmb_apply]
        exact (congrArg v (Fin.ext (by dsimp; omega))).trans ht
      · rw [castOrderEmb_apply, orderEmbInit_apply, castOrderEmb_apply] at ht
        exact (congrArg v (Fin.ext (by dsimp; omega))).trans ht
    exact (Finset.orderEmbOfFin_unique' (monotoneTightPathEdge (k - 2) 2 v ⟨0, by decide⟩).2
      (f := castOrderEmb (orderEmbInit w) (by omega : k - 1 - 1 = k - 2)) fun x ↦ by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)).symm
  have hedge1 : (monotoneTightPathEdge (k - 2) 2 v ⟨1, by decide⟩).1.orderEmbOfFin
      (monotoneTightPathEdge (k - 2) 2 v ⟨1, by decide⟩).2 =
      castOrderEmb (orderEmbTail w) (by omega : k - 1 - 1 = k - 2) := by
    have himg : (monotoneTightPathEdge (k - 2) 2 v ⟨1, by decide⟩).1 =
        Finset.univ.image (castOrderEmb (orderEmbTail w) (by omega : k - 1 - 1 = k - 2)) := by
      ext x
      simp only [mem_monotoneTightPathEdge_iff, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
      · rw [castOrderEmb_apply, orderEmbTail_apply, castOrderEmb_apply]
        exact (congrArg v (Fin.ext (by dsimp; omega))).trans ht
      · rw [castOrderEmb_apply, orderEmbTail_apply, castOrderEmb_apply] at ht
        exact (congrArg v (Fin.ext (by dsimp; omega))).trans ht
    exact (Finset.orderEmbOfFin_unique' (monotoneTightPathEdge (k - 2) 2 v ⟨1, by decide⟩).2
      (f := castOrderEmb (orderEmbTail w) (by omega : k - 1 - 1 = k - 2)) fun x ↦ by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)).symm
  have heq01 : Δ' (monotoneTightPathEdge (k - 2) 2 v ⟨0, by decide⟩) =
      Δ' (monotoneTightPathEdge (k - 2) 2 v ⟨1, by decide⟩) :=
    (hv ⟨0, by decide⟩).trans (hv ⟨1, by decide⟩).symm
  have hsubEq := congrArg Subtype.val (eFin.injective heq01)
  dsimp only [Δ'] at hsubEq
  rw [hedge0, hedge1] at hsubEq
  exact hD_ne w hsubEq

private theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp

private theorem card_smallSubset_add_one_le_rpow {n r s : ℕ} {C₀ : ℝ}
    (hC₀ : 0 < C₀) (hn : 3 ≤ n) (hsr : s < r) (hrs : r < 2 * s) :
    let M := r.choose s
    let K := M / 2 + 1
    let d := max 1 ⌊C₀ * (K : ℝ) * Real.log (K : ℝ)⌋₊
    ((Fintype.card {F : Finset (Fin M → Fin n) // F.card ≤ d} + 1 : ℕ) : ℝ) ≤
      (n : ℝ) ^ ((2 * C₀ + 3) * ((M : ℝ) ^ 2) * Real.log (M : ℝ)) := by
  obtain ⟨-, -, hM3, hK2, -, -⟩ := majority_params hsr hrs
  set M := r.choose s
  set K := M / 2 + 1
  set d := max 1 ⌊C₀ * (K : ℝ) * Real.log (K : ℝ)⌋₊
  have hMpos : 0 < M := by omega
  have hKM : K ≤ M := by omega
  have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hKM_real : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM
  have hlogM_gt : (1 : ℝ) < Real.log (M : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by positivity) hM_real)
  have hlogK_le : Real.log (K : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by positivity) hKM_real
  have hlogK_pos : 0 < Real.log (K : ℝ) :=
    Real.log_pos (by linarith)
  have hMlog : (1 : ℝ) ≤ (M : ℝ) * Real.log (M : ℝ) := by nlinarith
  have hd_le : (d : ℝ) ≤ (C₀ + 1) * (M : ℝ) * Real.log (M : ℝ) := by
    have hfloor : (⌊C₀ * (K : ℝ) * Real.log (K : ℝ)⌋₊ : ℝ) ≤ C₀ * (K : ℝ) * Real.log (K : ℝ) :=
      Nat.floor_le (by positivity)
    have hmax : (d : ℝ) ≤ max (1 : ℝ) (C₀ * (K : ℝ) * Real.log (K : ℝ)) := by
      dsimp only [d]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le_max_left 1 hfloor
    have h1 : (1 : ℝ) ≤ (C₀ + 1) * (M : ℝ) * Real.log (M : ℝ) := by nlinarith
    have h2 : C₀ * (K : ℝ) * Real.log (K : ℝ) ≤ (C₀ + 1) * (M : ℝ) * Real.log (M : ℝ) := by
      have hKMlog : (K : ℝ) * Real.log (K : ℝ) ≤ (M : ℝ) * Real.log (M : ℝ) := by nlinarith
      nlinarith
    exact hmax.trans (max_le h1 h2)
  have hcard_nat : Fintype.card {F : Finset (Fin M → Fin n) // F.card ≤ d} + 1 ≤
      n ^ (2 * M * d + 1) := by
    have hbase : n ^ M + 1 ≤ n ^ (2 * M) := by
      have h1 : 1 ≤ n ^ M := Nat.one_le_pow M n (by omega)
      have h2 : 2 * n ^ M ≤ n * n ^ M := Nat.mul_le_mul_right _ (by omega)
      have h3 : n * n ^ M = n ^ (M + 1) := by rw [pow_succ']
      have h4 : n ^ (M + 1) ≤ n ^ (2 * M) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : M + 1 ≤ 2 * M)
      omega
    have hstep1 : Fintype.card {F : Finset (Fin M → Fin n) // F.card ≤ d} ≤ n ^ (2 * M * d) :=
      (card_smallSubset_le hMpos).trans
        ((Nat.pow_le_pow_left hbase d).trans_eq (by rw [← pow_mul]))
    have h1 : 1 ≤ n ^ (2 * M * d) := Nat.one_le_pow _ n (by omega)
    have h2 : 2 * n ^ (2 * M * d) ≤ n * n ^ (2 * M * d) := Nat.mul_le_mul_right _ (by omega)
    have h3 : n * n ^ (2 * M * d) = n ^ (2 * M * d + 1) := by rw [pow_succ']
    omega
  have hexp_le : ((2 * M * d + 1 : ℕ) : ℝ) ≤ (2 * C₀ + 3) * ((M : ℝ) ^ 2) * Real.log (M : ℝ) := by
    push_cast
    nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  calc ((Fintype.card {F : Finset (Fin M → Fin n) // F.card ≤ d} + 1 : ℕ) : ℝ)
      ≤ ((n ^ (2 * M * d + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (n : ℝ) ^ ((2 * M * d + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ ((2 * C₀ + 3) * ((M : ℝ) ^ 2) * Real.log (M : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hexp_le

/-- Theorem `\ref{main3}`: there exists an absolute constant `C > 0` such that for all integers
`n ≥ 3` and `r > s > r / 2`,
$$A_3(n; r, s) \le n^{C \binom{r}{s}^2 \log \binom{r}{s}}.$$ -/
theorem main3 :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r s : ℕ}, 3 ≤ n → s < r → r < 2 * s →
      (colorAvoidingRamsey 3 n r s : ℝ) ≤
        (n : ℝ) ^ (C * ((r.choose s : ℝ) ^ 2) * Real.log (r.choose s : ℝ)) := by
  obtain ⟨C₀, hC₀, hABKKW⟩ := kmaj_general
  refine ⟨2 * C₀ + 3, by linarith, fun {n r s} hn hsr hrs ↦ ?_⟩
  obtain ⟨-, -, -, hK2, -, -⟩ := majority_params hsr hrs
  set M := r.choose s
  set K := M / 2 + 1
  set d := max 1 ⌊C₀ * (K : ℝ) * Real.log (K : ℝ)⌋₊
  have hdom : ∀ {V : Type} [Fintype V] {T : Digraph V},
      PaperLib.Digraph.IsKMajorityTournament T K →
      ∃ D : Finset V, PaperLib.Digraph.IsDominatingSet T (D : Set V) ∧ D.card ≤ d := by
    intro V _ T hT
    obtain ⟨D, hD_dom, hD_card⟩ :=
      PaperLib.Digraph.exists_isDominatingSet_card_eq_dominationNumber T
    refine ⟨D, hD_dom, ?_⟩
    rw [hD_card]
    exact le_trans (Nat.le_floor (hABKKW hK2 hT)) (le_max_right 1 _)
  have hA3 := colorAvoidingRamsey_three_le_card_smallSubset_succ (n := n) (r := r) (s := s) (d := d)
    (by omega) hsr hrs hdom
  exact (by exact_mod_cast hA3 : (colorAvoidingRamsey 3 n r s : ℝ) ≤ _).trans
    (card_smallSubset_add_one_le_rpow hC₀ hn hsr hrs)

/-- Theorem `\ref{maink}`: there exists an absolute constant `C > 0` such that for all integers
`n ≥ k ≥ 3` and `r > s > r / 2`,
$$A_k(n; r, s) \le T_{k - 3}\!\left(n^{C \binom{r}{s}^2 \log \binom{r}{s}}\right).$$ -/
theorem maink :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n r s : ℕ}, 3 ≤ k → k ≤ n → s < r → r < 2 * s →
      (colorAvoidingRamsey k n r s : ℝ) ≤
        Real.iterExpTwo (k - 3)
          ((n : ℝ) ^ (C * ((r.choose s : ℝ) ^ 2) * Real.log (r.choose s : ℝ))) := by
  obtain ⟨C₀, hC₀, hABKKW⟩ := kmaj_general
  refine ⟨2 * C₀ + 3, by linarith, fun {k n r s} hk hkn hsr hrs ↦ ?_⟩
  obtain ⟨-, -, -, hK2, -, -⟩ := majority_params hsr hrs
  set M := r.choose s
  set K := M / 2 + 1
  set d := max 1 ⌊C₀ * (K : ℝ) * Real.log (K : ℝ)⌋₊
  set R_col := Fintype.card {F : Finset (Fin M → Fin n) // F.card ≤ d}
  have hdom : ∀ {V : Type} [Fintype V] {T : Digraph V},
      PaperLib.Digraph.IsKMajorityTournament T K →
      ∃ D : Finset V, PaperLib.Digraph.IsDominatingSet T (D : Set V) ∧ D.card ≤ d := by
    intro V _ T hT
    obtain ⟨D, hD_dom, hD_card⟩ :=
      PaperLib.Digraph.exists_isDominatingSet_card_eq_dominationNumber T
    refine ⟨D, hD_dom, ?_⟩
    rw [hD_card]
    exact le_trans (Nat.le_floor (hABKKW hK2 hT)) (le_max_right 1 _)
  have hR_bound : ((R_col + 1 : ℕ) : ℝ) ≤
      (n : ℝ) ^ ((2 * C₀ + 3) * ((M : ℝ) ^ 2) * Real.log (M : ℝ)) :=
    card_smallSubset_add_one_le_rpow hC₀ (by omega) hsr hrs
  rcases eq_or_lt_of_le hk with rfl | hk4
  · rw [show (3 - 3 : ℕ) = 0 by decide, Real.iterExpTwo_zero]
    have hA3 := colorAvoidingRamsey_three_le_card_smallSubset_succ (n := n) (r := r) (s := s)
      (d := d) (by omega) hsr hrs hdom
    exact (by exact_mod_cast hA3 : (colorAvoidingRamsey 3 n r s : ℝ) ≤ _).trans hR_bound
  · have hA_le_MS : colorAvoidingRamsey k n r s ≤ MS (k - 2) 2 R_col :=
      colorAvoidingRamsey_le_MS_card_smallSubset (by omega) (by omega) hsr hrs hdom
    have hR2 : 2 ≤ R_col := two_le_card_smallSubset (by omega) (le_max_left 1 _)
    rcases eq_or_lt_of_le (show 4 ≤ k by omega) with rfl | hk5
    · have hMS2 : MS 2 2 R_col ≤ 2 ^ R_col + 1 := MS_two_two_le R_col
      have hpow_add : 2 ^ R_col + 1 ≤ 2 ^ (R_col + 1) := by
        have h1 : 1 ≤ 2 ^ R_col := Nat.one_le_pow _ 2 (by decide)
        rw [pow_succ']
        omega
      have hnat : colorAvoidingRamsey 4 n r s ≤ 2 ^ (R_col + 1) :=
        hA_le_MS.trans (hMS2.trans hpow_add)
      rw [show (4 - 3 : ℕ) = 1 by decide, Real.iterExpTwo_one]
      calc (colorAvoidingRamsey 4 n r s : ℝ)
          ≤ ((2 ^ (R_col + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = (2 : ℝ) ^ ((R_col + 1 : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]; norm_cast
        _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((2 * C₀ + 3) * ((M : ℝ) ^ 2) * Real.log (M : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hR_bound
    · have hMSk : MS (k - 2) 2 R_col ≤ Nat.iterExpTwo (k - 4) (2 * 2 ^ (R_col - 1)) := by
        simpa [show k - 2 - 2 = k - 4 by omega] using
          moshkovitz_shapira_upper (k := k - 2) (r := R_col) (n := 2) (by omega) hR2 (by decide)
      have h2pow : 2 * 2 ^ (R_col - 1) = 2 ^ R_col := by
        rw [← pow_succ', show R_col - 1 + 1 = R_col by omega]
      have hnat : colorAvoidingRamsey k n r s ≤ Nat.iterExpTwo (k - 4) (2 ^ R_col) :=
        hA_le_MS.trans (h2pow ▸ hMSk)
      have hR_le : (R_col : ℝ) ≤ (n : ℝ) ^ ((2 * C₀ + 3) * ((M : ℝ) ^ 2) * Real.log (M : ℝ)) :=
        le_trans (by exact_mod_cast Nat.le_succ R_col) hR_bound
      calc (colorAvoidingRamsey k n r s : ℝ)
          ≤ (Nat.iterExpTwo (k - 4) (2 ^ R_col) : ℝ) := by exact_mod_cast hnat
        _ = Real.iterExpTwo (k - 4) ((2 ^ R_col : ℕ) : ℝ) := Real.iterExpTwo_natCast _ _
        _ = Real.iterExpTwo (k - 4) ((2 : ℝ) ^ (R_col : ℝ)) := by
            rw [Nat.cast_pow, Real.rpow_natCast]; norm_cast
        _ = Real.iterExpTwo (k - 3) (R_col : ℝ) := by
            rw [show k - 3 = (k - 4) + 1 by omega, Real.iterExpTwo_succ_apply]
        _ ≤ Real.iterExpTwo (k - 3)
              ((n : ℝ) ^ ((2 * C₀ + 3) * ((M : ℝ) ^ 2) * Real.log (M : ℝ))) :=
            Real.monotone_iterExpTwo (k - 3) hR_le

end BoundsMain

end Papers.arxiv_2411_19823
