module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Coding.PrefixFree
public import Papers.arxiv_2408_11161.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Advice Complexity Lower Bound for 1-Competitive Online Matching on the Line

Formalization of the adversarial instance family `ℐ_n` and Theorem 4 (`main.tex:142-173`) from
Csaba and Nagy-György, *On the Advice Complexity of Online Matching on the Line*
(`arXiv:2408.11161`).

## Main definitions

- `Papers.arxiv_2408_11161.canonicalServers`: unit-spaced servers `s_i = i` for `i = 1, ..., n`
  (`main.tex:148`).
- `Papers.arxiv_2408_11161.rhoZeroList`: the base sequence `r_i = n - 2^{-i}` (`main.tex:150`).
- `Papers.arxiv_2408_11161.hardFamily`: the recursive instance family `ℐ_n` (`main.tex:148-164`).

## Main results

- `Papers.arxiv_2408_11161.card_hardFamily`: `|ℐ_n| = 2^{n-1}` for `n ≥ 1` (`main.tex:164`).
- `Papers.arxiv_2408_11161.hardFamily_advice_prefixFree`: any optimal online algorithm assigns
  pairwise prefix-incomparable advice words to distinct inputs in `ℐ_n` (`main.tex:166-173`).
- `Papers.arxiv_2408_11161.theorem_optimal_advice_lower_bound`: Theorem 4 (`main.tex:142-144`):
  no online matching algorithm on the line outputs an optimal matching while reading fewer than
  `n - 1` bits of advice.
-/

public section

namespace Papers.arxiv_2408_11161

/-! ### Adversarial servers and recursive request family `ℐ_n` (`main.tex:148-164`) -/

/-- Canonical servers `s_i = i` (1-indexed: `i.1 + 1` in 0-indexed `Fin n`; `main.tex:148`). -/
def canonicalServers (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (i.1 + 1 : ℝ)

/-- `canonicalServers n` is strictly increasing (hence monotone). -/
theorem canonicalServers_monotone (n : ℕ) : Monotone (canonicalServers n) := by
  intro i j hij
  unfold canonicalServers
  exact_mod_cast Nat.add_le_add_right hij 1

/-- Special request sequence `ρ_0 = [n - 2^{-1}, ..., n - 2^{-n}]` (`main.tex:150`). -/
noncomputable def rhoZeroList (n : ℕ) : List ℝ :=
  List.ofFn fun i : Fin n ↦ (n : ℝ) - (2 : ℝ)⁻¹ ^ (i.1 + 1)

/-- Length of `rhoZeroList n`. -/
@[simp]
theorem rhoZeroList_length (n : ℕ) : (rhoZeroList n).length = n := by
  simp [rhoZeroList]

/-- Element lookup in `rhoZeroList n`. -/
theorem rhoZeroList_getElem (n i : ℕ) (hi : i < (rhoZeroList n).length) :
    (rhoZeroList n)[i] = (n : ℝ) - (2 : ℝ)⁻¹ ^ (i + 1) := by
  simp [rhoZeroList]

/-- Every element of `rhoZeroList n` lies strictly in `(n - 1, n)`. -/
theorem rhoZeroList_bounds {n i : ℕ} (hi : i < (rhoZeroList n).length) :
    (n : ℝ) - 1 < (rhoZeroList n)[i] ∧ (rhoZeroList n)[i] < (n : ℝ) := by
  rw [rhoZeroList_getElem n i hi]
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (i + 1) := by positivity
  have hpow_le : (2 : ℝ)⁻¹ ^ (i + 1) ≤ (2 : ℝ)⁻¹ := by
    have : (2 : ℝ)⁻¹ ^ (i + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa using this
  constructor <;> linarith

/-- Elements of `rhoZeroList n` are strictly increasing. -/
theorem rhoZeroList_strictMono {n i j : ℕ} (hij : i < j) (hj : j < (rhoZeroList n).length) :
    (rhoZeroList n)[i]'(lt_trans hij hj) < (rhoZeroList n)[j] := by
  rw [rhoZeroList_getElem n i (lt_trans hij hj), rhoZeroList_getElem n j hj]
  have hpow : (2 : ℝ)⁻¹ ^ (j + 1) < (2 : ℝ)⁻¹ ^ (i + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- Recursive hard family `ℐ_n` of size-`n` request sequences (`main.tex:148-164`). -/
noncomputable def hardFamily : (n : ℕ) → Finset (List ℝ)
  | 0 => {[]}
  | 1 => {[1]}
  | n + 2 => by
    classical
    exact insert (rhoZeroList (n + 2))
      ((Finset.Icc 1 (n + 1)).attach.biUnion fun k ↦
        (hardFamily k.1).image fun ρ' ↦ (rhoZeroList (n + 2)).take (n + 2 - k.1) ++ ρ')
termination_by n => n
decreasing_by
  have hk := (Finset.mem_Icc.mp k.2).2
  omega

/-- Every sequence in `hardFamily n` has length `n`. -/
theorem hardFamily_length : ∀ {n : ℕ} {ρ : List ℝ}, ρ ∈ hardFamily n → ρ.length = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ρ hρ
    match n with
    | 0 =>
      simp only [hardFamily, Finset.mem_singleton] at hρ
      subst hρ; rfl
    | 1 =>
      simp only [hardFamily, Finset.mem_singleton] at hρ
      subst hρ; rfl
    | m + 2 =>
      classical
      unfold hardFamily at hρ
      rcases Finset.mem_insert.mp hρ with rfl | hmem
      · exact rhoZeroList_length (m + 2)
      · rcases Finset.mem_biUnion.mp hmem with ⟨⟨k, hk⟩, _, himg⟩
        rcases Finset.mem_image.mp himg with ⟨ρ', hρ', rfl⟩
        have hk_bounds := Finset.mem_Icc.mp hk
        have hlen' := ih k (by omega) hρ'
        simp only [List.length_append, List.length_take, rhoZeroList_length, hlen']
        omega

/-- Every request in every sequence of `hardFamily n` (`n ≥ 1`) lies in `(0, n]`. -/
theorem hardFamily_mem_bounds :
    ∀ {n : ℕ} (_hn : 1 ≤ n) {ρ : List ℝ}, ρ ∈ hardFamily n → ∀ x ∈ ρ, 0 < x ∧ x ≤ (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn ρ hρ x hx
    match n with
    | 0 => omega
    | 1 =>
      simp only [hardFamily, Finset.mem_singleton] at hρ
      subst hρ
      simp only [List.mem_singleton] at hx
      subst hx
      norm_num
    | m + 2 =>
      classical
      unfold hardFamily at hρ
      rcases Finset.mem_insert.mp hρ with rfl | hmem
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hb := rhoZeroList_bounds hi
        have hm : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - 1 := by
          have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by
            push_cast
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
          linarith
        exact ⟨by linarith, le_of_lt hb.2⟩
      · rcases Finset.mem_biUnion.mp hmem with ⟨⟨k, hk⟩, _, himg⟩
        rcases Finset.mem_image.mp himg with ⟨ρ', hρ', rfl⟩
        have hk_bounds := Finset.mem_Icc.mp hk
        rcases List.mem_append.mp hx with hx1 | hx2
        · have hx_rz : x ∈ rhoZeroList (m + 2) := List.mem_of_mem_take hx1
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_rz
          have hb := rhoZeroList_bounds hi
          have hm : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - 1 := by
            have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by
              push_cast
              have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              linarith
            linarith
          exact ⟨by linarith, le_of_lt hb.2⟩
        · have hb := ih k (by omega) hk_bounds.1 hρ' x hx2
          have hk_le : (k : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ m + 2)
          exact ⟨hb.1, le_trans hb.2 hk_le⟩

/-- Cardinality of the recursive hard family (`main.tex:164`): `|ℐ_n| = 2^{n-1}` for all `n ≥ 1`. -/
theorem card_hardFamily : ∀ {n : ℕ}, 1 ≤ n → (hardFamily n).card = 2 ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      simp [hardFamily]
    | m + 2 =>
      classical
      unfold hardFamily
      set S := (Finset.Icc 1 (m + 1)).attach.biUnion fun k ↦
        (hardFamily k.1).image fun ρ' ↦ (rhoZeroList (m + 2)).take (m + 2 - k.1) ++ ρ'
      -- Step 1: rhoZeroList (m + 2) ∉ S
      have hnot_mem : rhoZeroList (m + 2) ∉ S := by
        intro hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨⟨k, hk⟩, _, himg⟩
        rcases Finset.mem_image.mp himg with ⟨ρ', hρ', heq⟩
        have hk_bounds := Finset.mem_Icc.mp hk
        have hlen' : ρ'.length = k := hardFamily_length hρ'
        have hidx : m + 2 - k < (rhoZeroList (m + 2)).length := by
          rw [rhoZeroList_length]; omega
        have hget := congrArg (fun l : List ℝ ↦ l[m + 2 - k]?) heq
        dsimp only at hget
        have htake_len : ((rhoZeroList (m + 2)).take (m + 2 - k)).length = m + 2 - k := by
          simp [rhoZeroList_length]
        have hlen_app : ((rhoZeroList (m + 2)).take (m + 2 - k) ++ ρ').length = m + 2 := by
          simp [htake_len, hlen']; omega
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hidx,
          List.getElem_append_right (by omega)] at hget
        have h0_eq : m + 2 - k - ((rhoZeroList (m + 2)).take (m + 2 - k)).length = 0 := by omega
        simp only [h0_eq, Option.some.injEq] at hget
        have hρ0_le : ρ'[0]'(by omega) ≤ (k : ℝ) :=
          (hardFamily_mem_bounds hk_bounds.1 hρ' _ (List.getElem_mem (by omega))).2
        have hrz_gt : ((m + 2 : ℕ) : ℝ) - 1 < (rhoZeroList (m + 2))[m + 2 - k] :=
          (rhoZeroList_bounds hidx).1
        have hk_le : (k : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by
          have : k + 1 ≤ m + 2 := by omega
          have hcast : (k : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        linarith
      -- Step 2: Pairwise disjointness across distinct k ∈ Icc 1 (m + 1)
      have hdisj : Set.PairwiseDisjoint (↑((Finset.Icc 1 (m + 1)).attach) :
            Set {x // x ∈ Finset.Icc 1 (m + 1)})
          (fun k ↦ (hardFamily k.1).image fun ρ' ↦
            (rhoZeroList (m + 2)).take (m + 2 - k.1) ++ ρ') := by
        intro k1 _ k2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ρ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨ρ1, hρ1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨ρ2, hρ2, heq⟩
        have hk1 := Finset.mem_Icc.mp k1.2
        have hk2 := Finset.mem_Icc.mp k2.2
        have hne_val : k1.1 ≠ k2.1 := fun h ↦ hne (Subtype.ext h)
        -- Compare at index m + 2 - max k1.1 k2.1
        have hcmp : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ m + 1 →
            ∀ r1 r2 : List ℝ, r1 ∈ hardFamily a → r2 ∈ hardFamily b →
              (rhoZeroList (m + 2)).take (m + 2 - a) ++ r1 ≠
              (rhoZeroList (m + 2)).take (m + 2 - b) ++ r2 := by
          intro a b ha hab hb r1 r2 hr1 hr2 hEq
          have hlen1 := hardFamily_length hr1
          have hlen2 := hardFamily_length hr2
          have htake1 : ((rhoZeroList (m + 2)).take (m + 2 - a)).length = m + 2 - a := by
            simp [rhoZeroList_length]
          have htake2 : ((rhoZeroList (m + 2)).take (m + 2 - b)).length = m + 2 - b := by
            simp [rhoZeroList_length]
          have hget := congrArg (fun l : List ℝ ↦ l[m + 2 - b]?) hEq
          rw [List.getElem?_eq_getElem (by simp [htake1, hlen1]; omega),
            List.getElem?_eq_getElem (by simp [htake2, hlen2]; omega),
            List.getElem_append_left (by omega),
            List.getElem_append_right (by omega)] at hget
          have h0 : m + 2 - b - ((rhoZeroList (m + 2)).take (m + 2 - b)).length = 0 := by omega
          simp only [h0, List.getElem_take, Option.some.injEq] at hget
          have hr2_le : r2[0]'(by omega) ≤ (b : ℝ) :=
            (hardFamily_mem_bounds (by omega) hr2 _ (List.getElem_mem (by omega))).2
          have hrz_gt : ((m + 2 : ℕ) : ℝ) - 1 < (rhoZeroList (m + 2))[m + 2 - b]'(by
              rw [rhoZeroList_length]; omega) :=
            (rhoZeroList_bounds (by rw [rhoZeroList_length]; omega)).1
          have hb_le : (b : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by
            have : b + 1 ≤ m + 2 := by omega
            have hcast : (b : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          linarith
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact hcmp k1.1 k2.1 hk1.1 hlt hk2.2 ρ1 ρ2 hρ1 hρ2 heq.symm
        · exact hcmp k2.1 k1.1 hk2.1 hgt hk1.2 ρ2 ρ1 hρ2 hρ1 heq
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_biUnion hdisj]
      have hterm : ∀ k ∈ (Finset.Icc 1 (m + 1)).attach,
          ((hardFamily k.1).image fun ρ' ↦ (rhoZeroList (m + 2)).take (m + 2 - k.1) ++ ρ').card =
          2 ^ (k.1 - 1) := by
        intro k _
        have hk := Finset.mem_Icc.mp k.2
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_left h)]
        exact ih k.1 (by omega) hk.1
      rw [Finset.sum_congr rfl hterm]
      have hsum_eq :
          (∑ k ∈ (Finset.Icc 1 (m + 1)).attach, 2 ^ (k.1 - 1)) =
          ∑ k ∈ Finset.range (m + 1), 2 ^ k := by
        rw [Finset.sum_attach (Finset.Icc 1 (m + 1)) (fun k ↦ 2 ^ (k - 1))]
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          have := Finset.mem_Icc.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          have := Finset.mem_Icc.mp ha
          have := Finset.mem_Icc.mp hb
          omega
        · intro b hb
          have := Finset.mem_range.mp hb
          exact ⟨b + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro _ _
          rfl
      rw [hsum_eq]
      have hgeom : ∀ t : ℕ, (∑ k ∈ Finset.range t, 2 ^ k) + 1 = 2 ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ]
          have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
          omega
      have := hgeom (m + 1)
      change (∑ k ∈ Finset.range (m + 1), 2 ^ k) + 1 = 2 ^ (m + 2 - 1)
      simpa using this

/-! ### Optimal matching structure on `ℐ_n` (`main.tex:160-161, 172`) -/

/-- Convert a length-`n` list of request positions to `Fin n → ℝ`. -/
def listToReq {n : ℕ} (ρ : List ℝ) (h : ρ.length = n) : Fin n → ℝ :=
  fun i ↦ ρ[i.1]'(by omega)

/-- In every optimal matching of `rhoZeroList n` (`n ≥ 2`) on `canonicalServers n`, server `s_n`
is matched to the last request `r_n` (`main.tex:161`). -/
theorem rhoZero_optimal_last {n : ℕ} (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : IsOptimalMatching (canonicalServers n) (listToReq (rhoZeroList n) (rhoZeroList_length n))
      π) :
    π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  let s := canonicalServers n
  let r := listToReq (rhoZeroList n) (rhoZeroList_length n)
  let last : Fin n := ⟨n - 1, by omega⟩
  let m : Fin n := π⁻¹ last
  have hm_eq : π m = last := by simp [m]
  by_contra hne
  have hm_ne : m ≠ last := by
    intro h
    rw [h] at hm_eq
    exact hne hm_eq
  have hm_lt : m.1 < n - 1 := by
    have := m.2
    have hval : m.1 ≠ n - 1 := fun h ↦ hm_ne (Fin.ext h)
    omega
  have hrm_lt_rlast : r m < r last :=
    rhoZeroList_strictMono hm_lt (by rw [rhoZeroList_length]; omega)
  have hrm_b : (n : ℝ) - 1 < r m ∧ r m < (n : ℝ) :=
    rhoZeroList_bounds (by rw [rhoZeroList_length]; exact m.2)
  have hrlast_b : (n : ℝ) - 1 < r last ∧ r last < (n : ℝ) :=
    rhoZeroList_bounds (by rw [rhoZeroList_length]; omega)
  have hπlast_ne : π last ≠ last := hne
  have hs_πlast_le : s (π last) ≤ (n : ℝ) - 1 := by
    have hlt : (π last).1 < n - 1 := by
      have := (π last).2
      have hval : (π last).1 ≠ n - 1 := fun h ↦ hπlast_ne (Fin.ext h)
      omega
    have hle : (π last).1 + 1 ≤ n - 1 := by omega
    have hcast : ((π last).1 + 1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    simpa [s, canonicalServers, hn1] using hcast
  have hs_last : s (π m) = (n : ℝ) := by
    rw [hm_eq]
    have : last.1 + 1 = n := by dsimp [last]; omega
    simp only [s, canonicalServers]
    exact_mod_cast this
  have hle : 0 ≤ matchingCost s r (π * Equiv.swap m last) - matchingCost s r π :=
    sub_nonneg.mpr (hπ.le (π * Equiv.swap m last))
  rw [matchingCost_swap_sub s r π hm_ne] at hle
  have h1 : |r m - s (π last)| = r m - s (π last) := abs_of_pos (by linarith)
  have h2 : |r last - s (π m)| = (n : ℝ) - r last := by
    rw [hs_last, abs_of_neg (by linarith)]; ring
  have h3 : |r m - s (π m)| = (n : ℝ) - r m := by
    rw [hs_last, abs_of_neg (by linarith)]; ring
  have h4 : |r last - s (π last)| = r last - s (π last) := abs_of_pos (by linarith)
  linarith

/-- Structure of every optimal matching of an extended input `pref_{n-k}(ρ_0) ++ ρ'` (`1 ≤ k < n`,
`ρ' ∈ ℐ_k`) on `canonicalServers n` (`main.tex:160, 172`):
1. The first `n - k` requests match bijectively to servers `{s_{k+1}, ..., s_n}` and the last `k`
   requests match bijectively to `{s_1, ..., s_k}`.
2. Server `s_n` is matched to request `r_{n-k}` (0-indexed `n - k - 1`).
3. The restriction of `π` to the last `k` requests is an optimal matching of `ρ'` on
   `canonicalServers k`. -/
theorem hardFamily_ext_optimal_structure {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {ρ' : List ℝ} (hρ' : ρ' ∈ hardFamily k) {π : Equiv.Perm (Fin n)}
    (hlen : ((rhoZeroList n).take (n - k) ++ ρ').length = n)
    (hπ : IsOptimalMatching (canonicalServers n)
      (listToReq ((rhoZeroList n).take (n - k) ++ ρ') hlen) π) :
    (∀ a : Fin n, a.1 < n - k ↔ k ≤ (π a).1) ∧
    π ⟨n - k - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∧
    ∃ πSub : Equiv.Perm (Fin k),
      (∀ j : Fin k, (π ⟨n - k + j.1, by omega⟩).1 = (πSub j).1) ∧
      IsOptimalMatching (canonicalServers k) (listToReq ρ' (hardFamily_length hρ')) πSub := by
  classical
  let s := canonicalServers n
  let r := listToReq ((rhoZeroList n).take (n - k) ++ ρ') hlen
  have hlen' : ρ'.length = k := hardFamily_length hρ'
  have htake_len : ((rhoZeroList n).take (n - k)).length = n - k := by
    simp [rhoZeroList_length]
  have hr_pref : ∀ a : Fin n, (ha : a.1 < n - k) →
      r a = (rhoZeroList n)[a.1]'(by rw [rhoZeroList_length]; omega) := by
    intro a ha
    dsimp [r, listToReq]
    rw [List.getElem_append_left (by omega), List.getElem_take]
  have hr_suf : ∀ j : Fin k,
      r ⟨n - k + j.1, by omega⟩ = listToReq ρ' hlen' j := by
    intro j
    dsimp [r, listToReq]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  have hr_pref_gt : ∀ a : Fin n, a.1 < n - k → (k : ℝ) < r a := by
    intro a ha
    rw [hr_pref a ha]
    have hb := (rhoZeroList_bounds (n := n) (i := a.1) (by rw [rhoZeroList_length]; omega)).1
    have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : k + 1 ≤ n := by omega
      have hcast : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hr_suf_le : ∀ b : Fin n, n - k ≤ b.1 → r b ≤ (k : ℝ) := by
    intro b hb
    let j : Fin k := ⟨b.1 - (n - k), by omega⟩
    have hbeq : b = ⟨n - k + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hbeq, hr_suf j]
    exact (hardFamily_mem_bounds hk1 hρ' _ (List.getElem_mem (by omega))).2
  -- Step 1: No suffix request can be matched to a server with index ≥ k
  have hblock : ∀ a : Fin n, a.1 < n - k ↔ k ≤ (π a).1 := by
    have hno_cross : ∀ b : Fin n, n - k ≤ b.1 → (π b).1 < k := by
      intro b hb
      by_contra hge
      push Not at hge
      -- By pigeonhole, some a with a.1 < n - k has (π a).1 < k
      have hex_a : ∃ a : Fin n, a.1 < n - k ∧ (π a).1 < k := by
        by_contra hall
        push Not at hall
        let A : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.1 < n - k
        let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ j.1
        have hsub : (insert b A).image π ⊆ B := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · exact hge
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA
            exact hall x hxA
        have hb_not : b ∉ A := by simp [A]; omega
        have hcardA : A.card = n - k := by
          have : A = (Finset.range (n - k)).attach.image fun x ↦ ⟨x.1, by
              have := Finset.mem_range.mp x.2; omega⟩ := by
            ext x
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach]
            constructor
            · intro hx
              exact ⟨⟨x.1, Finset.mem_range.mpr hx⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩
              exact Finset.mem_range.mp hv
          rw [this, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        have hcardB : B.card = n - k := by
          have : B = (Finset.Ico k n).attach.image fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ := by
            ext x
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach]
            constructor
            · intro hx
              exact ⟨⟨x.1, Finset.mem_Ico.mpr ⟨hx, x.2⟩⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩
              exact (Finset.mem_Ico.mp hv).1
          rw [this, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Nat.card_Ico]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ π.injective, Finset.card_insert_of_notMem hb_not,
          hcardA, hcardB] at hle
        omega
      obtain ⟨a, ha, hπa_lt⟩ := hex_a
      have hab : a ≠ b := fun h ↦ by subst h; omega
      have hra : (k : ℝ) < r a := hr_pref_gt a ha
      have hrb : r b ≤ (k : ℝ) := hr_suf_le b hb
      have hsa : s (π a) ≤ (k : ℝ) := by
        dsimp [s, canonicalServers]
        have : (π a).1 + 1 ≤ k := by omega
        exact_mod_cast this
      have hsb : (k : ℝ) < s (π b) := by
        dsimp [s, canonicalServers]
        have : k < (π b).1 + 1 := by omega
        exact_mod_cast this
      have hle : 0 ≤ matchingCost s r (π * Equiv.swap a b) - matchingCost s r π :=
        sub_nonneg.mpr (hπ.le (π * Equiv.swap a b))
      rw [matchingCost_swap_sub s r π hab] at hle
      have h1 : |r a - s (π a)| = r a - s (π a) := abs_of_pos (by linarith)
      have h2 : |r b - s (π b)| = s (π b) - r b := by rw [abs_of_neg (by linarith)]; ring
      rcases abs_cases (r a - s (π b)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (r b - s (π a)) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      linarith
    intro a
    constructor
    · intro ha
      by_contra hlt
      push Not at hlt
      -- Pigeonhole in reverse: image of {b | n - k ≤ b.1} ∪ {a} sits inside {j | j.1 < k}
      let B : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦ n - k ≤ b.1
      let C : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
      have hsub : (insert a B).image π ⊆ C := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact hlt
        · exact hno_cross x (Finset.mem_filter.mp hxB).2
      have ha_not : a ∉ B := by simp [B]; omega
      have hcardB : B.card = k := by
        have : B = (Finset.Ico (n - k) n).attach.image
            fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · intro hx
            exact ⟨⟨x.1, Finset.mem_Ico.mpr ⟨hx, x.2⟩⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩
            exact (Finset.mem_Ico.mp hv).1
        rw [this, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Nat.card_Ico]
        omega
      have hcardC : C.card = k := by
        have : C = (Finset.range k).attach.image fun x ↦ ⟨x.1, by
            have := Finset.mem_range.mp x.2; omega⟩ := by
          ext x
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · intro hx
            exact ⟨⟨x.1, Finset.mem_range.mpr hx⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩
            exact Finset.mem_range.mp hv
        rw [this, Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ π.injective, Finset.card_insert_of_notMem ha_not,
        hcardB, hcardC] at hle
      omega
    · intro hge
      by_contra hnot
      have hlt := hno_cross a (by omega)
      omega
  -- Step 2: s_n is matched to r_{n - k} (0-indexed n - k - 1)
  have hsn : π ⟨n - k - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    let last : Fin n := ⟨n - 1, by omega⟩
    let idx : Fin n := ⟨n - k - 1, by omega⟩
    let m : Fin n := π⁻¹ last
    have hm_eq : π m = last := by simp [m]
    have hm_pref : m.1 < n - k := (hblock m).mpr (by rw [hm_eq]; dsimp [last]; omega)
    by_contra hne
    have hm_ne : m ≠ idx := fun h ↦ by rw [h] at hm_eq; exact hne hm_eq
    have hm_lt : m.1 < n - k - 1 := by
      have hval : m.1 ≠ n - k - 1 := fun h ↦ hm_ne (Fin.ext h)
      omega
    have hrm_lt_ridx : r m < r idx := by
      rw [hr_pref m hm_pref, hr_pref idx (by dsimp [idx]; omega)]
      exact rhoZeroList_strictMono hm_lt (by rw [rhoZeroList_length]; omega)
    have hrm_b : (n : ℝ) - 1 < r m ∧ r m < (n : ℝ) := by
      rw [hr_pref m hm_pref]
      exact rhoZeroList_bounds (by rw [rhoZeroList_length]; omega)
    have hridx_b : (n : ℝ) - 1 < r idx ∧ r idx < (n : ℝ) := by
      rw [hr_pref idx (by dsimp [idx]; omega)]
      exact rhoZeroList_bounds (by rw [rhoZeroList_length]; omega)
    have hs_πidx_le : s (π idx) ≤ (n : ℝ) - 1 := by
      have hlt : (π idx).1 < n - 1 := by
        have := (π idx).2
        have hval : (π idx).1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        omega
      have hle : (π idx).1 + 1 ≤ n - 1 := by omega
      have hcast : ((π idx).1 + 1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simpa [s, canonicalServers, hn1] using hcast
    have hs_last : s (π m) = (n : ℝ) := by
      rw [hm_eq]
      have : last.1 + 1 = n := by dsimp [last]; omega
      simp only [s, canonicalServers]
      exact_mod_cast this
    have hle : 0 ≤ matchingCost s r (π * Equiv.swap m idx) - matchingCost s r π :=
      sub_nonneg.mpr (hπ.le (π * Equiv.swap m idx))
    rw [matchingCost_swap_sub s r π hm_ne] at hle
    have h1 : |r m - s (π idx)| = r m - s (π idx) := abs_of_pos (by linarith)
    have h2 : |r idx - s (π m)| = (n : ℝ) - r idx := by
      rw [hs_last, abs_of_neg (by linarith)]; ring
    have h3 : |r m - s (π m)| = (n : ℝ) - r m := by
      rw [hs_last, abs_of_neg (by linarith)]; ring
    have h4 : |r idx - s (π idx)| = r idx - s (π idx) := abs_of_pos (by linarith)
    linarith
  -- Step 3: Restriction to the last k requests is an optimal matching of ρ' on canonicalServers k
  have hsuf_lt : ∀ j : Fin k, (π ⟨n - k + j.1, by omega⟩).1 < k := by
    intro j
    by_contra hge
    push Not at hge
    have hlt := (hblock ⟨n - k + j.1, by omega⟩).mpr hge
    dsimp only at hlt
    omega
  let fSub : Fin k → Fin k := fun j ↦ ⟨(π ⟨n - k + j.1, by omega⟩).1, hsuf_lt j⟩
  have hfSub_inj : Function.Injective fSub := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [fSub] at hval
    have h1 : π ⟨n - k + a.1, by omega⟩ = π ⟨n - k + b.1, by omega⟩ := Fin.ext hval
    have h2 := π.injective h1
    exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
  let πSub : Equiv.Perm (Fin k) :=
    Equiv.ofBijective fSub (Finite.injective_iff_bijective.mp hfSub_inj)
  refine ⟨hblock, hsn, πSub, fun j ↦ rfl, isOptimalMatching_iff.mpr fun σ ↦ ?_⟩
  -- Construct competing permutation πAlt on Fin n agreeing with π on < n - k and σ on ≥ n - k
  let fAlt : Fin n → Fin n := fun i ↦
    if hi : i.1 < n - k then π i else ⟨(σ ⟨i.1 - (n - k), by omega⟩).1, by omega⟩
  have hfAlt_inj : Function.Injective fAlt := by
    intro a b hab
    dsimp [fAlt] at hab
    by_cases ha : a.1 < n - k <;> by_cases hb : b.1 < n - k
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      exact π.injective hab
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      have hge := (hblock a).mp ha
      have hlt : (σ ⟨b.1 - (n - k), by omega⟩).1 < k := (σ _).2
      have hval := congrArg Fin.val hab
      dsimp only at hval
      omega
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      have hge := (hblock b).mp hb
      have hlt : (σ ⟨a.1 - (n - k), by omega⟩).1 < k := (σ _).2
      have hval := congrArg Fin.val hab
      dsimp only at hval
      omega
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have hval := congrArg Fin.val hab
      dsimp only at hval
      have hσ := σ.injective (Fin.ext hval)
      exact Fin.ext (by have := congrArg Fin.val hσ; dsimp only at this; omega)
  let πAlt : Equiv.Perm (Fin n) :=
    Equiv.ofBijective fAlt (Finite.injective_iff_bijective.mp hfAlt_inj)
  have hle := hπ.le πAlt
  rw [matchingCost_eq_sum, matchingCost_eq_sum] at hle
  -- Split ∑ i : Fin n into i.1 < n - k and n - k ≤ i.1
  let P : Fin n → Prop := fun i ↦ i.1 < n - k
  have hsplit : ∀ g : Fin n → ℝ,
      ∑ i : Fin n, g i =
        (∑ i ∈ Finset.univ.filter P, g i) +
        (∑ j : Fin k, g ⟨n - k + j.1, by omega⟩) := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P g]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1 - (n - k), by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt] at ha hb
      exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
    · intro j _
      refine ⟨⟨n - k + j.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt] at hi
      congr 1
      exact Fin.ext (by dsimp only; omega)
  rw [hsplit, hsplit] at hle
  have hpref_eq :
      (∑ i ∈ Finset.univ.filter P, |r i - s (π i)|) =
      (∑ i ∈ Finset.univ.filter P, |r i - s (πAlt i)|) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiP : i.1 < n - k := (Finset.mem_filter.mp hi).2
    have hπeq : πAlt i = π i := by simp [πAlt, fAlt, hiP]
    rw [hπeq]
  have hsuf1 :
      (∑ j : Fin k, |r ⟨n - k + j.1, by omega⟩ - s (π ⟨n - k + j.1, by omega⟩)|) =
      matchingCost (canonicalServers k) (listToReq ρ' hlen') πSub := by
    rw [matchingCost_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hr_suf j]
    rfl
  have hsuf2 :
      (∑ j : Fin k, |r ⟨n - k + j.1, by omega⟩ - s (πAlt ⟨n - k + j.1, by omega⟩)|) =
      matchingCost (canonicalServers k) (listToReq ρ' hlen') σ := by
    rw [matchingCost_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hr_suf j]
    have hnot : ¬ (n - k + j.1 < n - k) := by omega
    have hval : (πAlt ⟨n - k + j.1, by omega⟩).1 = (σ j).1 := by
      simp only [πAlt, Equiv.ofBijective_apply, fAlt, dite_eq_right hnot]
      have hj : (⟨n - k + j.1 - (n - k), by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
      rw [hj]
    simp [s, canonicalServers, hval]
  linarith

/-! ### Prefix-freeness of advice words and Theorem 4 (`main.tex:142-173`) -/

/-- Strong-induction engine proving pairwise prefix-incomparability of advice words on distinct
inputs in `hardFamily n` for any prefix-consistent causal execution pair (`main.tex:166-173`). -/
private theorem hardFamily_prefix_incomparable :
    ∀ {n : ℕ} (_hn : 1 ≤ n) {ρ ρ' : List ℝ}
      (hρ : ρ ∈ hardFamily n) (hρ' : ρ' ∈ hardFamily n) (_hne : ρ ≠ ρ')
      {φ φ' : ℕ → Bool} {pos pos' : Fin (n + 1) → ℕ}
      {π π' : Equiv.Perm (Fin n)}
      (_hpos0 : pos 0 = 0) (_hpos'0 : pos' 0 = 0)
      (_hmono : Monotone pos) (_hmono' : Monotone pos')
      (_hopt : IsOptimalMatching (canonicalServers n) (listToReq ρ (hardFamily_length hρ)) π)
      (_hopt' : IsOptimalMatching (canonicalServers n) (listToReq ρ' (hardFamily_length hρ')) π')
      (_hcausal : ∀ m ≤ n,
        (∀ i : Fin n, i.1 < m → listToReq ρ (hardFamily_length hρ) i =
          listToReq ρ' (hardFamily_length hρ') i) →
        (tapeSlice φ 0 (pos (Fin.last n)) <+: tapeSlice φ' 0 (pos' (Fin.last n)) ∨
          tapeSlice φ' 0 (pos' (Fin.last n)) <+: tapeSlice φ 0 (pos (Fin.last n))) →
        (∀ i : Fin (n + 1), i.1 ≤ m → pos i = pos' i) ∧
        (∀ i : Fin n, i.1 < m → π i = π' i)),
      ¬ (tapeSlice φ 0 (pos (Fin.last n)) <+: tapeSlice φ' 0 (pos' (Fin.last n))) ∧
      ¬ (tapeSlice φ' 0 (pos' (Fin.last n)) <+: tapeSlice φ 0 (pos (Fin.last n))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn ρ ρ' hρ hρ' hne φ φ' pos pos' π π' hpos0 hpos'0 hmono hmono' hopt hopt' hcausal
    have hnot_pre :
        ¬ (tapeSlice φ 0 (pos (Fin.last n)) <+: tapeSlice φ' 0 (pos' (Fin.last n)) ∨
           tapeSlice φ' 0 (pos' (Fin.last n)) <+: tapeSlice φ 0 (pos (Fin.last n))) := by
      intro hpre
      match n with
      | 0 => omega
      | 1 =>
        simp only [hardFamily, Finset.mem_singleton] at hρ hρ'
        exact hne (hρ.trans hρ'.symm)
      | m + 2 =>
        classical
        have hmem_decomp : ∀ τ ∈ hardFamily (m + 2),
            τ = rhoZeroList (m + 2) ∨
            ∃ k, 1 ≤ k ∧ k < m + 2 ∧ ∃ σ ∈ hardFamily k,
              τ = (rhoZeroList (m + 2)).take (m + 2 - k) ++ σ := by
          intro τ hτ
          unfold hardFamily at hτ
          rcases Finset.mem_insert.mp hτ with rfl | hmem
          · exact Or.inl rfl
          · rcases Finset.mem_biUnion.mp hmem with ⟨⟨k, hk⟩, _, himg⟩
            rcases Finset.mem_image.mp himg with ⟨σ, hσ, rfl⟩
            have hkb := Finset.mem_Icc.mp hk
            exact Or.inr ⟨k, hkb.1, by omega, σ, hσ, rfl⟩
        -- Helper for Case 1: one is rhoZeroList and the other is an extension for k
        have hcase1 : ∀ {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < m + 2)
            {σ : List ℝ} (hσ : σ ∈ hardFamily k)
            {rA rB : List ℝ} (hrA : rA = rhoZeroList (m + 2))
            (hrB : rB = (rhoZeroList (m + 2)).take (m + 2 - k) ++ σ)
            (hA_len : rA.length = m + 2) (hB_len : rB.length = m + 2)
            {πA πB : Equiv.Perm (Fin (m + 2))}
            (hoptA : IsOptimalMatching (canonicalServers (m + 2)) (listToReq rA hA_len) πA)
            (hoptB : IsOptimalMatching (canonicalServers (m + 2)) (listToReq rB hB_len) πB)
            (heq_step : πA ⟨m + 2 - k - 1, by omega⟩ = πB ⟨m + 2 - k - 1, by omega⟩),
            False := by
          intro k hk1 hkn σ hσ rA rB hrA hrB hA_len hB_len πA πB hoptA hoptB heq_step
          subst hrA hrB
          have hA_last : πA ⟨m + 1, by omega⟩ = ⟨m + 1, by omega⟩ :=
            rhoZero_optimal_last (by omega) hoptA
          have hB_idx : πB ⟨m + 2 - k - 1, by omega⟩ = ⟨m + 1, by omega⟩ :=
            (hardFamily_ext_optimal_structure hk1 hkn hσ hB_len hoptB).2.1
          have hinj := πA.injective (heq_step.trans (hB_idx.trans hA_last.symm))
          have hval := congrArg Fin.val hinj
          dsimp only at hval
          omega
        -- Helper for Case 2: extensions for k < l
        have hcase2 : ∀ {k l : ℕ} (hk1 : 1 ≤ k) (hkl : k < l) (hln : l < m + 2)
            {σ₁ σ₂ : List ℝ} (hσ₁ : σ₁ ∈ hardFamily k) (hσ₂ : σ₂ ∈ hardFamily l)
            {rA rB : List ℝ}
            (hrA : rA = (rhoZeroList (m + 2)).take (m + 2 - k) ++ σ₁)
            (hrB : rB = (rhoZeroList (m + 2)).take (m + 2 - l) ++ σ₂)
            (hA_len : rA.length = m + 2) (hB_len : rB.length = m + 2)
            {πA πB : Equiv.Perm (Fin (m + 2))}
            (hoptA : IsOptimalMatching (canonicalServers (m + 2)) (listToReq rA hA_len) πA)
            (hoptB : IsOptimalMatching (canonicalServers (m + 2)) (listToReq rB hB_len) πB)
            (heq_step : πA ⟨m + 2 - l - 1, by omega⟩ = πB ⟨m + 2 - l - 1, by omega⟩),
            False := by
          intro k l hk1 hkl hln σ₁ σ₂ hσ₁ hσ₂ rA rB hrA hrB hA_len hB_len πA πB hoptA hoptB
            heq_step
          subst hrA hrB
          have hA_idx : πA ⟨m + 2 - k - 1, by omega⟩ = ⟨m + 1, by omega⟩ :=
            (hardFamily_ext_optimal_structure hk1 (by omega) hσ₁ hA_len hoptA).2.1
          have hB_idx : πB ⟨m + 2 - l - 1, by omega⟩ = ⟨m + 1, by omega⟩ :=
            (hardFamily_ext_optimal_structure (by omega) hln hσ₂ hB_len hoptB).2.1
          have hinj := πA.injective (heq_step.trans (hB_idx.trans hA_idx.symm))
          have hval := congrArg Fin.val hinj
          dsimp only at hval
          omega
        rcases hmem_decomp ρ hρ with hρ0 | ⟨k, hk1, hkn, σ, hσ, hρ_eq⟩ <;>
        rcases hmem_decomp ρ' hρ' with hρ'0 | ⟨l, hl1, hln, σ', hσ', hρ'_eq⟩
        · exact hne (hρ0.trans hρ'0.symm)
        · have hagree : ∀ i : Fin (m + 2), i.1 < m + 2 - l →
              listToReq ρ (hardFamily_length hρ) i = listToReq ρ' (hardFamily_length hρ') i := by
            intro i hi
            simp only [listToReq, hρ0, hρ'_eq]
            rw [List.getElem_append_left (by simp [rhoZeroList_length]; omega), List.getElem_take]
          have hstep := (hcausal (m + 2 - l) (by omega) hagree hpre).2 ⟨m + 2 - l - 1, by omega⟩
            (by dsimp only; omega)
          exact hcase1 hl1 hln hσ' hρ0 hρ'_eq (hardFamily_length hρ) (hardFamily_length hρ')
            hopt hopt' hstep
        · have hagree : ∀ i : Fin (m + 2), i.1 < m + 2 - k →
              listToReq ρ (hardFamily_length hρ) i = listToReq ρ' (hardFamily_length hρ') i := by
            intro i hi
            simp only [listToReq, hρ_eq, hρ'0]
            rw [List.getElem_append_left (by simp [rhoZeroList_length]; omega), List.getElem_take]
          have hstep := (hcausal (m + 2 - k) (by omega) hagree hpre).2 ⟨m + 2 - k - 1, by omega⟩
            (by dsimp only; omega)
          exact hcase1 hk1 hkn hσ hρ'0 hρ_eq (hardFamily_length hρ') (hardFamily_length hρ)
            hopt' hopt hstep.symm
        · rcases lt_trichotomy k l with hkl | rfl | hlk
          · have hagree : ∀ i : Fin (m + 2), i.1 < m + 2 - l →
                listToReq ρ (hardFamily_length hρ) i =
                listToReq ρ' (hardFamily_length hρ') i := by
              intro i hi
              simp only [listToReq, hρ_eq, hρ'_eq]
              rw [List.getElem_append_left (by simp [rhoZeroList_length]; omega),
                List.getElem_append_left (by simp [rhoZeroList_length]; omega),
                List.getElem_take, List.getElem_take]
            have hstep := (hcausal (m + 2 - l) (by omega) hagree hpre).2
              ⟨m + 2 - l - 1, by omega⟩ (by dsimp only; omega)
            exact hcase2 hk1 hkl hln hσ hσ' hρ_eq hρ'_eq
              (hardFamily_length hρ) (hardFamily_length hρ') hopt hopt' hstep
          · -- Case 3: k = l, distinct σ, σ' ∈ hardFamily k
            have hσ_ne : σ ≠ σ' := fun h ↦ hne (by rw [hρ_eq, hρ'_eq, h])
            have hagree_pref : ∀ i : Fin (m + 2), i.1 < m + 2 - k →
                listToReq ρ (hardFamily_length hρ) i =
                listToReq ρ' (hardFamily_length hρ') i := by
              intro i hi
              simp only [listToReq, hρ_eq, hρ'_eq]
              rw [List.getElem_append_left (by simp [rhoZeroList_length]; omega),
                List.getElem_append_left (by simp [rhoZeroList_length]; omega),
                List.getElem_take]
            have hp_eq : pos ⟨m + 2 - k, by omega⟩ = pos' ⟨m + 2 - k, by omega⟩ :=
              (hcausal (m + 2 - k) (by omega) hagree_pref hpre).1 ⟨m + 2 - k, by omega⟩ le_rfl
            set p := pos ⟨m + 2 - k, by omega⟩
            have hp_le1 : p ≤ pos (Fin.last (m + 2)) := hmono (Fin.le_last _)
            have hp_le2 : p ≤ pos' (Fin.last (m + 2)) := by
              rw [hp_eq]
              exact hmono' (Fin.le_last _)
            -- Extract restricted optimal matchings on Fin k
            have hlen_ρ : ((rhoZeroList (m + 2)).take (m + 2 - k) ++ σ).length = m + 2 := by
              rw [← hρ_eq]; exact hardFamily_length hρ
            have hlen_ρ' : ((rhoZeroList (m + 2)).take (m + 2 - k) ++ σ').length = m + 2 := by
              rw [← hρ'_eq]; exact hardFamily_length hρ'
            have hopt_cast : IsOptimalMatching (canonicalServers (m + 2))
                (listToReq ((rhoZeroList (m + 2)).take (m + 2 - k) ++ σ) hlen_ρ) π := by
              have hreq_eq : listToReq ((rhoZeroList (m + 2)).take (m + 2 - k) ++ σ) hlen_ρ =
                  listToReq ρ (hardFamily_length hρ) := by
                ext i; simp only [listToReq, hρ_eq]
              rw [hreq_eq]; exact hopt
            have hopt'_cast : IsOptimalMatching (canonicalServers (m + 2))
                (listToReq ((rhoZeroList (m + 2)).take (m + 2 - k) ++ σ') hlen_ρ') π' := by
              have hreq_eq : listToReq ((rhoZeroList (m + 2)).take (m + 2 - k) ++ σ') hlen_ρ' =
                  listToReq ρ' (hardFamily_length hρ') := by
                ext i; simp only [listToReq, hρ'_eq]
              rw [hreq_eq]; exact hopt'
            obtain ⟨_, _, πSub, hπSub_eq, hπSub_opt⟩ :=
              hardFamily_ext_optimal_structure hk1 hkn hσ hlen_ρ hopt_cast
            obtain ⟨_, _, πSub', hπSub'_eq, hπSub'_opt⟩ :=
              hardFamily_ext_optimal_structure hk1 hkn hσ' hlen_ρ' hopt'_cast
            let φS : ℕ → Bool := fun t ↦ φ (p + t)
            let φS' : ℕ → Bool := fun t ↦ φ' (p + t)
            let posS : Fin (k + 1) → ℕ := fun j ↦ pos ⟨m + 2 - k + j.1, by omega⟩ - p
            let posS' : Fin (k + 1) → ℕ := fun j ↦ pos' ⟨m + 2 - k + j.1, by omega⟩ - p
            have hposS0 : posS 0 = 0 := by simp [posS, p]
            have hposS'0 : posS' 0 = 0 := by simp [posS', ← hp_eq]
            have hmonoS : Monotone posS := fun a b hab ↦ by
              dsimp [posS]
              exact Nat.sub_le_sub_right
                (hmono (Fin.mk_le_mk.mpr (Nat.add_le_add_left hab _))) p
            have hmonoS' : Monotone posS' := fun a b hab ↦ by
              dsimp [posS']
              exact Nat.sub_le_sub_right
                (hmono' (Fin.mk_le_mk.mpr (Nat.add_le_add_left hab _))) p
            have hlast1 : posS (Fin.last k) = pos (Fin.last (m + 2)) - p := by
              dsimp [posS]
              congr 2
              exact Fin.ext (by simp; omega)
            have hlast2 : posS' (Fin.last k) = pos' (Fin.last (m + 2)) - p := by
              dsimp [posS']
              congr 2
              exact Fin.ext (by simp; omega)
            have hslice1 : tapeSlice φ 0 (pos (Fin.last (m + 2))) =
                tapeSlice φ 0 p ++ tapeSlice φS 0 (posS (Fin.last k)) := by
              rw [hlast1]
              have h1 := tapeSlice_append φ 0 p (pos (Fin.last (m + 2)) - p)
              rw [zero_add, Nat.add_sub_cancel' hp_le1] at h1
              rw [← h1]
              congr 1
              exact tapeSlice_eq_of_shift fun j _ ↦ by simp [φS]
            have hslice2 : tapeSlice φ' 0 (pos' (Fin.last (m + 2))) =
                tapeSlice φ' 0 p ++ tapeSlice φS' 0 (posS' (Fin.last k)) := by
              rw [hlast2]
              have h1 := tapeSlice_append φ' 0 p (pos' (Fin.last (m + 2)) - p)
              rw [zero_add, Nat.add_sub_cancel' hp_le2] at h1
              rw [← h1]
              congr 1
              exact tapeSlice_eq_of_shift fun j _ ↦ by simp [φS']
            have hp_slice_eq : tapeSlice φ 0 p = tapeSlice φ' 0 p := by
              refine tapeSlice_congr fun j hj ↦ ?_
              rw [zero_add]
              rcases hpre with h1 | h2
              · exact eq_of_tapeSlice_isPrefix h1 (lt_of_lt_of_le hj hp_le1)
              · exact (eq_of_tapeSlice_isPrefix h2 (lt_of_lt_of_le hj hp_le2)).symm
            have hpreS :
                tapeSlice φS 0 (posS (Fin.last k)) <+: tapeSlice φS' 0 (posS' (Fin.last k)) ∨
                tapeSlice φS' 0 (posS' (Fin.last k)) <+: tapeSlice φS 0 (posS (Fin.last k)) := by
              rw [hslice1, hslice2, hp_slice_eq] at hpre
              rcases hpre with ⟨t, ht⟩ | ⟨t, ht⟩
              · rw [List.append_assoc] at ht
                exact Or.inl ⟨t, List.append_cancel_left ht⟩
              · rw [List.append_assoc] at ht
                exact Or.inr ⟨t, List.append_cancel_left ht⟩
            have hcausalS : ∀ m' ≤ k,
                (∀ i : Fin k, i.1 < m' → listToReq σ (hardFamily_length hσ) i =
                  listToReq σ' (hardFamily_length hσ') i) →
                (tapeSlice φS 0 (posS (Fin.last k)) <+: tapeSlice φS' 0 (posS' (Fin.last k)) ∨
                  tapeSlice φS' 0 (posS' (Fin.last k)) <+: tapeSlice φS 0 (posS (Fin.last k))) →
                (∀ i : Fin (k + 1), i.1 ≤ m' → posS i = posS' i) ∧
                (∀ i : Fin k, i.1 < m' → πSub i = πSub' i) := by
              intro m' hm' hreqS _
              have hreq_ext : ∀ i : Fin (m + 2), i.1 < m + 2 - k + m' →
                  listToReq ρ (hardFamily_length hρ) i =
                  listToReq ρ' (hardFamily_length hρ') i := by
                intro i hi
                by_cases hip : i.1 < m + 2 - k
                · exact hagree_pref i hip
                · simp only [listToReq, hρ_eq, hρ'_eq]
                  have htake : ((rhoZeroList (m + 2)).take (m + 2 - k)).length = m + 2 - k := by
                    simp [rhoZeroList_length]
                  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  have := hreqS ⟨i.1 - (m + 2 - k), by omega⟩ (by dsimp only; omega)
                  simpa only [listToReq, htake] using this
              have houter := hcausal (m + 2 - k + m') (by omega) hreq_ext hpre
              refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
              · dsimp [posS, posS']
                rw [houter.1 ⟨m + 2 - k + i.1, by omega⟩ (by dsimp only; omega)]
              · apply Fin.ext
                rw [← hπSub_eq i, ← hπSub'_eq i]
                exact congrArg Fin.val (houter.2 ⟨m + 2 - k + i.1, by omega⟩ (by dsimp only; omega))
            have hih := ih k hkn hk1 hσ hσ' hσ_ne hposS0 hposS'0 hmonoS hmonoS'
              hπSub_opt hπSub'_opt hcausalS
            rcases hpreS with h1 | h2
            · exact hih.1 h1
            · exact hih.2 h2
          · have hagree : ∀ i : Fin (m + 2), i.1 < m + 2 - k →
                listToReq ρ (hardFamily_length hρ) i =
                listToReq ρ' (hardFamily_length hρ') i := by
              intro i hi
              simp only [listToReq, hρ_eq, hρ'_eq]
              rw [List.getElem_append_left (by simp [rhoZeroList_length]; omega),
                List.getElem_append_left (by simp [rhoZeroList_length]; omega),
                List.getElem_take, List.getElem_take]
            have hstep := (hcausal (m + 2 - k) (by omega) hagree hpre).2
              ⟨m + 2 - k - 1, by omega⟩ (by dsimp only; omega)
            exact hcase2 hl1 hlk hkn hσ' hσ hρ'_eq hρ_eq
              (hardFamily_length hρ') (hardFamily_length hρ) hopt' hopt hstep.symm
    exact ⟨fun h ↦ hnot_pre (Or.inl h), fun h ↦ hnot_pre (Or.inr h)⟩

/-- Pairwise prefix-freeness of advice words read by any optimal online algorithm on `ℐ_n`
(`main.tex:166-173`). -/
theorem hardFamily_advice_prefixFree {n : ℕ} (hn : 1 ≤ n) (alg : OnlineAdviceAlg)
    (φ : {ρ : List ℝ // ρ ∈ hardFamily n} → ℕ → Bool)
    (pos : {ρ : List ℝ // ρ ∈ hardFamily n} → Fin (n + 1) → ℕ)
    (π : {ρ : List ℝ // ρ ∈ hardFamily n} → Equiv.Perm (Fin n))
    (hrun : ∀ ρ, alg.HasRun (canonicalServers n) (listToReq ρ.1 (hardFamily_length ρ.2))
      (φ ρ) (pos ρ) (π ρ))
    (hopt : ∀ ρ, IsOptimalMatching (canonicalServers n)
      (listToReq ρ.1 (hardFamily_length ρ.2)) (π ρ)) :
    let word : {ρ : List ℝ // ρ ∈ hardFamily n} → List Bool :=
      fun ρ ↦ tapeSlice (φ ρ) 0 (pos ρ (Fin.last n))
    Function.Injective word ∧
    InformationTheory.IsPrefixFree (Set.range word) := by
  intro word
  have hincomp : ∀ a b : {ρ : List ℝ // ρ ∈ hardFamily n}, a ≠ b →
      ¬ (word a <+: word b) ∧ ¬ (word b <+: word a) := by
    intro a b hab
    exact hardFamily_prefix_incomparable hn a.2 b.2 (fun h ↦ hab (Subtype.ext h))
      (hrun a).pos_zero (hrun b).pos_zero (hrun a).pos_mono (hrun b).pos_mono
      (hopt a) (hopt b) (fun m _ hr hpre ↦
        OnlineAdviceAlg.hasRun_agree_on_prefix (hrun a) (hrun b) hr hpre)
  constructor
  · intro a b hab
    by_contra hne
    exact (hincomp a b hne).1 (by rw [hab])
  · intro u hu v hv hpre
    rcases hu with ⟨a, rfl⟩
    rcases hv with ⟨b, rfl⟩
    by_contra hne
    exact (hincomp a b fun h ↦ hne (by rw [h])).1 hpre

/-- Theorem 4 (`main.tex:142-144`): no online algorithm for matching on the line produces an
optimal matching on all inputs of size `n` while reading strictly fewer than `n - 1` bits of
advice. -/
theorem theorem_optimal_advice_lower_bound (n : ℕ) (alg : OnlineAdviceAlg) :
    ¬ (∀ (s r : Fin n → ℝ), Monotone s →
        ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
          alg.HasRun s r φ pos π ∧
          IsOptimalMatching s r π ∧
          pos (Fin.last n) < n - 1) := by
  classical
  intro hall
  by_cases hn2 : n < 2
  · obtain ⟨_, pos, _, _, _, hlt⟩ := hall (canonicalServers n) (fun _ ↦ 0)
      (canonicalServers_monotone n)
    omega
  · push Not at hn2
    have hn1 : 1 ≤ n := by omega
    have hchoose : ∀ ρ : {ρ : List ℝ // ρ ∈ hardFamily n},
        ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
          alg.HasRun (canonicalServers n) (listToReq ρ.1 (hardFamily_length ρ.2)) φ pos π ∧
          IsOptimalMatching (canonicalServers n) (listToReq ρ.1 (hardFamily_length ρ.2)) π ∧
          pos (Fin.last n) < n - 1 :=
      fun ρ ↦ hall (canonicalServers n) (listToReq ρ.1 (hardFamily_length ρ.2))
        (canonicalServers_monotone n)
    let φ : {ρ : List ℝ // ρ ∈ hardFamily n} → ℕ → Bool :=
      fun ρ ↦ Classical.choose (hchoose ρ)
    let pos : {ρ : List ℝ // ρ ∈ hardFamily n} → Fin (n + 1) → ℕ :=
      fun ρ ↦ Classical.choose (Classical.choose_spec (hchoose ρ))
    let π : {ρ : List ℝ // ρ ∈ hardFamily n} → Equiv.Perm (Fin n) :=
      fun ρ ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hchoose ρ)))
    have hspec : ∀ ρ,
        alg.HasRun (canonicalServers n) (listToReq ρ.1 (hardFamily_length ρ.2))
          (φ ρ) (pos ρ) (π ρ) ∧
        IsOptimalMatching (canonicalServers n) (listToReq ρ.1 (hardFamily_length ρ.2)) (π ρ) ∧
        pos ρ (Fin.last n) < n - 1 :=
      fun ρ ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hchoose ρ)))
    obtain ⟨hinj, hpf⟩ := hardFamily_advice_prefixFree hn1 alg φ pos π
      (fun ρ ↦ (hspec ρ).1) (fun ρ ↦ (hspec ρ).2.1)
    let word : {ρ : List ℝ // ρ ∈ hardFamily n} → List Bool :=
      fun ρ ↦ tapeSlice (φ ρ) 0 (pos ρ (Fin.last n))
    let S : Finset (List Bool) := Finset.univ.image word
    have hS_coe : (S : Set (List Bool)) = Set.range word := by
      ext w
      simp [S]
    have hkraft :=
      InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one (S := S)
        (by rw [hS_coe]; exact hpf)
    simp only [Fintype.card_bool, Nat.cast_ofNat] at hkraft
    have hS_card : S.card = 2 ^ (n - 1) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
        card_hardFamily hn1]
    have hterm_ge : ∀ w ∈ S, (1 / (2 : ℝ)) ^ (n - 2) ≤ (1 / (2 : ℝ)) ^ w.length := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨ρ, _, rfl⟩
      have hlen : (word ρ).length ≤ n - 2 := by
        simp only [word, tapeSlice_length]
        have := (hspec ρ).2.2
        omega
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
    have hsum_ge : (S.card : ℝ) * (1 / (2 : ℝ)) ^ (n - 2) ≤
        ∑ w ∈ S, (1 / (2 : ℝ)) ^ w.length := by
      calc (S.card : ℝ) * (1 / (2 : ℝ)) ^ (n - 2)
          = ∑ _w ∈ S, (1 / (2 : ℝ)) ^ (n - 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ S, (1 / (2 : ℝ)) ^ w.length := Finset.sum_le_sum hterm_ge
    have htwo : (S.card : ℝ) * (1 / (2 : ℝ)) ^ (n - 2) = 2 := by
      rw [hS_card]
      have hpow_eq : n - 1 = (n - 2) + 1 := by omega
      rw [hpow_eq, pow_succ]
      push_cast
      have hne0 : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
      rw [one_div, inv_pow, mul_comm ((2 : ℝ) ^ (n - 2)) 2, mul_assoc, mul_inv_cancel₀ hne0,
        mul_one]
    linarith

/-- Explicit witness form of Theorem 4 (`main.tex:142-144`): for every `n : ℕ` and every online
algorithm with advice `alg`, there exists a monotone server configuration `s` and request sequence
`r` on which every optimal run of `alg` reads at least `n - 1` bits of advice. -/
theorem exists_instance_optimal_advice_ge (n : ℕ) (alg : OnlineAdviceAlg) :
    ∃ (s r : Fin n → ℝ), Monotone s ∧
      ∀ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
        alg.HasRun s r φ pos π → IsOptimalMatching s r π → n - 1 ≤ pos (Fin.last n) := by
  have h := theorem_optimal_advice_lower_bound n alg
  push Not at h
  exact h

end Papers.arxiv_2408_11161
