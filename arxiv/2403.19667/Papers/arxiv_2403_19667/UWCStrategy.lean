module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "The Camel-Banana
   Problem", arXiv:2403.19667 (v2), https://arxiv.org/abs/2403.19667v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19667.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Ultra Wise Camel (UWC) Strategy

Formalizes the operational UWC-strategy of Michiel de Bondt's *The Camel-Banana Problem*
(`arXiv:2403.19667v2`, compiled source `cbt.tex` lines 45–178), its meal-time pair invariants
`(b)`–`(c)`, its eating positions `e_1, ..., e_N`, its penetration distance `c(N)`, and the
fundamental recurrence `(1)`.

## Main declarations

- `Papers.arxiv_2403_19667.uwcStep` and `Papers.arxiv_2403_19667.uwcConfig`: operational
  meal-to-meal banana stock transition of the UWC-strategy (`cbt.tex` lines 45–59 and Figures 1–3).
- `Papers.arxiv_2403_19667.uwcEatPos`: eating position `e_k` (`1 ≤ k ≤ N`) where the camel eats
  its `(N + 1 - k)`-th banana in the UWC-strategy.
- `Papers.arxiv_2403_19667.uwcDist`: penetration distance `c(N)` achieved by the UWC-strategy.
- `Papers.arxiv_2403_19667.uwcConfig_even_pairs` and
  `Papers.arxiv_2403_19667.uwcConfig_odd_step`: meal-time pair invariants `(b)` and `(c)`
  (`cbt.tex` lines 92–105).
- `Papers.arxiv_2403_19667.uwcEatPos_rec`: equation `(1)`,
  `e_k = (1/4) e_{2k-2} + (1/2) e_{2k-1} + (1/4) e_{2k} + 1/2` for all `2 ≤ k` with `2k ≤ N`.

## Source correspondence

- `cbt.tex` lines 32–34 (initial penetration distances `c(1) = 1`, `c(2) = 2`, `c(3) = 7/3`)
- `cbt.tex` lines 45–110 and Figures 1–3 (UWC-strategy definition, invariants `(b)`–`(c)`, `c(N)`)
- `cbt.tex` lines 147–164 (eating positions `e_i` and equation `(1)`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_19667

public section

/-- One meal-to-meal step on a non-decreasing list of remaining banana coordinates:
- for `2` bananas `[x₀, x₁]`, eat `x₀` and carry `x₁` `1` mile forward without returning;
- for `3` bananas `[x₀, x₁, x₂]`, eat `x₀`, carry `x₁` to `x₂`, and carry both forward in turn to
  `(x₀ + 2 x₂ + 1) / 3` without returning;
- for even `2m ≥ 4` bananas, eat `x₀`, carry `x₁` to `(x₀ + x₂ + 1) / 2`, and return to `x₂`;
- for odd `2m + 1 ≥ 5` bananas, eat `x₀`, carry `x₁` to the furthest banana `y`, carry both in
  turn to `(x₀ + x₂ + 2 y + 1) / 4`, and return to `x₂`. -/
noncomputable def uwcStep : List ℝ → List ℝ
  | [] | [_] => []
  | [x₀, _] => [x₀ + 1]
  | [x₀, _, x₂] =>
      let z := (x₀ + 2 * x₂ + 1) / 3
      [z, z]
  | xs@(x₀ :: _ :: x₂ :: rest) =>
      if xs.length % 2 = 0 then
        (x₂ :: rest) ++ [(x₀ + x₂ + 1) / 2]
      else
        let y := (x₂ :: rest).getLastD x₂
        let z := (x₀ + x₂ + 2 * y + 1) / 4
        (x₂ :: rest).dropLast ++ [z, z]

@[simp]
theorem uwcStep_nil : uwcStep [] = [] := by rfl

@[simp]
theorem uwcStep_singleton (x₀ : ℝ) : uwcStep [x₀] = [] := by rfl

@[simp]
theorem uwcStep_two (x₀ x₁ : ℝ) : uwcStep [x₀, x₁] = [x₀ + 1] := by rfl

@[simp]
theorem uwcStep_three (x₀ x₁ x₂ : ℝ) :
    uwcStep [x₀, x₁, x₂] = [(x₀ + 2 * x₂ + 1) / 3, (x₀ + 2 * x₂ + 1) / 3] := by rfl

/-- Unfolding equation for `uwcStep` on lists of length at least `4`. -/
theorem uwcStep_cons4 (x₀ x₁ x₂ x₃ : ℝ) (rest : List ℝ) :
    uwcStep (x₀ :: x₁ :: x₂ :: x₃ :: rest) =
      if (x₀ :: x₁ :: x₂ :: x₃ :: rest).length % 2 = 0 then
        (x₂ :: x₃ :: rest) ++ [(x₀ + x₂ + 1) / 2]
      else
        let y := (x₂ :: x₃ :: rest).getLastD x₂
        let z := (x₀ + x₂ + 2 * y + 1) / 4
        (x₂ :: x₃ :: rest).dropLast ++ [z, z] := by
  rfl

/-- Remaining banana coordinates just before the `(t + 1)`-th meal (`0 ≤ t < N`) when applying the
UWC-strategy starting from `N` bananas at `0`. -/
noncomputable def uwcConfig (N : ℕ) : ℕ → List ℝ
  | 0 => List.replicate N 0
  | t + 1 => uwcStep (uwcConfig N t)

@[simp]
theorem uwcConfig_zero (N : ℕ) : uwcConfig N 0 = List.replicate N 0 := by rfl

@[simp]
theorem uwcConfig_succ (N t : ℕ) : uwcConfig N (t + 1) = uwcStep (uwcConfig N t) := by rfl

/-- Eating position `e_k` (`1 ≤ k ≤ N`) where the camel eats its `(N + 1 - k)`-th banana in the
UWC-strategy (`0` outside `1 ≤ k ≤ N`). -/
noncomputable def uwcEatPos (N k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ N then (uwcConfig N (N - k)).headD 0 else 0

/-- Penetration distance `c(N)` achieved by the UWC-strategy with `N` bananas (`0` for `N = 0`). -/
noncomputable def uwcDist (N : ℕ) : ℝ :=
  if N = 0 then 0 else uwcEatPos N 1 + 1

/-- Duplicates each coordinate in `ps` into an adjacent pair `[p₀, p₀, p₁, p₁, ...]`. -/
def pairList : List ℝ → List ℝ
  | [] => []
  | p :: ps => p :: p :: pairList ps

@[simp] theorem pairList_nil : pairList [] = [] := by rfl
@[simp] theorem pairList_cons (p : ℝ) (ps : List ℝ) :
    pairList (p :: ps) = p :: p :: pairList ps := by rfl

/-- Distributivity of `pairList` over list concatenation. -/
theorem pairList_append : ∀ (ps qs : List ℝ),
    pairList (ps ++ qs) = pairList ps ++ pairList qs
  | [], _ => rfl
  | p :: ps, qs => by simp [pairList_append ps qs]

private theorem length_pairList : ∀ (ps : List ℝ), (pairList ps).length = 2 * ps.length
  | [] => rfl
  | _ :: ps => by simp [length_pairList ps]; omega

private theorem pairList_replicate : ∀ (m : ℕ) (x : ℝ),
    pairList (List.replicate m x) = List.replicate (2 * m) x
  | 0, _ => rfl
  | m + 1, x => by
      rw [List.replicate_succ, pairList_cons, pairList_replicate m x,
        show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]

private theorem pairList_inj : ∀ {ps qs : List ℝ}, pairList ps = pairList qs → ps = qs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, q :: qs, h => by
      simp only [pairList_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons h.1 (pairList_inj h.2.2)

/-- On `m ≥ 2` pairs `pairList (p₀ :: p₁ :: rest)`, one banana at `p₀` is eaten and the other is
moved to `(p₀ + p₁ + 1) / 2`. -/
theorem uwcStep_pairList_even (p₀ p₁ : ℝ) (rest : List ℝ) :
    uwcStep (pairList (p₀ :: p₁ :: rest)) =
      pairList (p₁ :: rest) ++ [(p₀ + p₁ + 1) / 2] := by
  have hlen : (p₀ :: p₀ :: p₁ :: p₁ :: pairList rest).length % 2 = 0 := by
    simp [length_pairList]; omega
  dsimp only [pairList, uwcStep]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlen))]

/-- On a pair plus one furthest banana `[p₁, p₁, y]`, eating at `p₁` yields the pair
`[(p₁ + 2 * y + 1) / 3, (p₁ + 2 * y + 1) / 3]`. -/
theorem uwcStep_pairList_odd_one (p₁ y : ℝ) :
    uwcStep (pairList [p₁] ++ [y]) = pairList [(p₁ + 2 * y + 1) / 3] := by rfl

/-- On `m ≥ 2` pairs plus one furthest banana `y`, eating at `p₁` forms a new furthest pair at
`(p₁ + p₂ + 2 * y + 1) / 4`. -/
theorem uwcStep_pairList_odd_ge_two (p₁ p₂ : ℝ) (rest : List ℝ) (y : ℝ) :
    uwcStep (pairList (p₁ :: p₂ :: rest) ++ [y]) =
      pairList ((p₂ :: rest) ++ [(p₁ + p₂ + 2 * y + 1) / 4]) := by
  have hlen : ¬(p₁ :: p₁ :: p₂ :: (p₂ :: (pairList rest ++ [y]))).length % 2 = 0 := by
    simp [length_pairList]; omega
  have htail : p₂ :: p₂ :: (pairList rest ++ [y]) = pairList (p₂ :: rest) ++ [y] := rfl
  simp only [pairList_cons, List.cons_append]
  dsimp only [uwcStep]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlen h)), htail, List.getLastD_concat,
    List.dropLast_concat, pairList_append]
  rfl

@[simp]
theorem uwcDist_zero : uwcDist 0 = 0 := by simp [uwcDist]

/-- For `N ≥ 1`, `uwcDist N` equals `uwcEatPos N 1 + 1`. -/
theorem uwcDist_of_pos {N : ℕ} (hN : 1 ≤ N) : uwcDist N = uwcEatPos N 1 + 1 := by
  have h0 : N ≠ 0 := by omega
  simp [uwcDist, h0]

@[simp]
theorem uwcEatPos_of_lt_one {N k : ℕ} (hk : k = 0) : uwcEatPos N k = 0 := by
  simp [uwcEatPos, hk]

@[simp]
theorem uwcEatPos_of_gt {N k : ℕ} (hk : N < k) : uwcEatPos N k = 0 := by
  have h : ¬(1 ≤ k ∧ k ≤ N) := by omega
  simp [uwcEatPos, h]

/-- Unfolding of `uwcEatPos N k` inside the valid range `1 ≤ k ≤ N`. -/
theorem uwcEatPos_eq_headD {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    uwcEatPos N k = (uwcConfig N (N - k)).headD 0 := by
  simp [uwcEatPos, hk1, hkN]

@[simp]
theorem uwcEatPos_one_one : uwcEatPos 1 1 = 0 := by
  rw [uwcEatPos_eq_headD le_rfl le_rfl]; rfl

/-- Penetration distance `c(1) = 1`. -/
@[simp]
theorem uwcDist_one : uwcDist 1 = 1 := by
  rw [uwcDist_of_pos le_rfl, uwcEatPos_one_one]; ring

@[simp]
theorem uwcEatPos_two_two : uwcEatPos 2 2 = 0 := by
  rw [uwcEatPos_eq_headD (by omega) le_rfl]; rfl

@[simp]
theorem uwcEatPos_two_one : uwcEatPos 2 1 = 1 := by
  rw [uwcEatPos_eq_headD le_rfl (by omega)]
  change (uwcStep [0, 0]).headD 0 = 1
  simp [uwcStep]

/-- Penetration distance `c(2) = 2`. -/
@[simp]
theorem uwcDist_two : uwcDist 2 = 2 := by
  rw [uwcDist_of_pos (by omega), uwcEatPos_two_one]; ring

@[simp]
theorem uwcEatPos_three_three : uwcEatPos 3 3 = 0 := by
  rw [uwcEatPos_eq_headD (by omega) le_rfl]; rfl

@[simp]
theorem uwcEatPos_three_two : uwcEatPos 3 2 = 1 / 3 := by
  rw [uwcEatPos_eq_headD (by omega) (by omega)]
  change (uwcStep [0, 0, 0]).headD 0 = 1 / 3
  norm_num [uwcStep]

@[simp]
theorem uwcEatPos_three_one : uwcEatPos 3 1 = 4 / 3 := by
  rw [uwcEatPos_eq_headD le_rfl (by omega)]
  change (uwcStep (uwcStep [0, 0, 0])).headD 0 = 4 / 3
  norm_num [uwcStep]

/-- Penetration distance `c(3) = 7 / 3`. -/
@[simp]
theorem uwcDist_three : uwcDist 3 = 7 / 3 := by
  rw [uwcDist_of_pos (by omega), uwcEatPos_three_one]; ring

private theorem uwcConfig_odd_first_step {m : ℕ} (hm : 2 ≤ m) :
    uwcConfig (2 * m + 1) 1 = pairList (List.replicate (m - 1) 0 ++ [1 / 4]) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hrep : List.replicate (2 * (r + 2) + 1) (0 : ℝ) =
      pairList (0 :: 0 :: List.replicate r 0) ++ [0] := by
    have h1 : (0 : ℝ) :: 0 :: List.replicate r 0 = List.replicate (r + 2) 0 := rfl
    rw [h1, pairList_replicate, List.replicate_succ']
  rw [uwcConfig_succ, uwcConfig_zero, hrep, uwcStep_pairList_odd_ge_two]
  have hquarter : ((0 : ℝ) + 0 + 2 * 0 + 1) / 4 = 1 / 4 := by norm_num
  rw [hquarter]
  rfl

private theorem exists_pairList_uwcConfig {N m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ N) :
    ∃ ps : List ℝ, ps.length = m ∧ uwcConfig N (N - 2 * m) = pairList ps := by
  suffices h : ∀ d, ∀ m, 1 ≤ m → 2 * m ≤ N → N / 2 - m = d →
      ∃ ps : List ℝ, ps.length = m ∧ uwcConfig N (N - 2 * m) = pairList ps from
    h (N / 2 - m) m hm h2m rfl
  intro d
  induction d with
  | zero =>
      intro m hm h2m hd
      have htop : N = 2 * m ∨ N = 2 * m + 1 := by omega
      rcases htop with rfl | rfl
      · refine ⟨List.replicate m 0, List.length_replicate, ?_⟩
        simp [pairList_replicate]
      · rw [show 2 * m + 1 - 2 * m = 1 by omega]
        by_cases hm1 : m = 1
        · subst hm1
          refine ⟨[1 / 3], rfl, ?_⟩
          change uwcStep [0, 0, 0] = [1 / 3, 1 / 3]
          norm_num [uwcStep]
        · refine ⟨List.replicate (m - 1) 0 ++ [1 / 4], by simp; omega, ?_⟩
          exact uwcConfig_odd_first_step (by omega)
  | succ d ih =>
      intro m hm h2m hd
      rcases ih (m + 1) (by omega) (by omega) (by omega) with ⟨ps, hlen, hcfg⟩
      rcases ps with _ | ⟨p₀, _ | ⟨p₁, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · have hrest_len : rest.length = m - 1 := by simp at hlen; omega
        have hstep1 : uwcConfig N (N - (2 * m + 1)) =
            pairList (p₁ :: rest) ++ [(p₀ + p₁ + 1) / 2] := by
          rw [show N - (2 * m + 1) = (N - 2 * (m + 1)) + 1 by omega, uwcConfig_succ, hcfg,
            uwcStep_pairList_even]
        have ht2 : N - 2 * m = (N - (2 * m + 1)) + 1 := by omega
        rcases rest with _ | ⟨p₂, rest'⟩
        · have hm1 : m = 1 := by simp at hrest_len; omega
          subst hm1
          refine ⟨[(p₁ + 2 * ((p₀ + p₁ + 1) / 2) + 1) / 3], rfl, ?_⟩
          rw [ht2, uwcConfig_succ, hstep1, uwcStep_pairList_odd_one]
        · refine ⟨(p₂ :: rest') ++ [(p₁ + p₂ + 2 * ((p₀ + p₁ + 1) / 2) + 1) / 4],
            by simp at hrest_len ⊢; omega, ?_⟩
          rw [ht2, uwcConfig_succ, hstep1, uwcStep_pairList_odd_ge_two]

private theorem pairList_entry_eq_uwcEatPos {N : ℕ} :
    ∀ (m : ℕ), 1 ≤ m → 2 * m ≤ N → ∀ (ps : List ℝ) (hlen : ps.length = m),
      uwcConfig N (N - 2 * m) = pairList ps →
      ∀ (i : ℕ) (hi : i < m), ps[i]'(by omega) = uwcEatPos N (2 * m - i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm h2m ps hlen hcfg i hi
      rcases i with _ | _ | j
      · rcases ps with _ | ⟨p₀, rest⟩
        · simp at hlen; omega
        · rw [Nat.sub_zero, uwcEatPos_eq_headD (by omega) h2m, hcfg]
          rfl
      · rcases ps with _ | ⟨p₀, _ | ⟨p₁, rest⟩⟩
        · simp at hlen; omega
        · simp at hlen; omega
        · rw [uwcEatPos_eq_headD (by omega) (by omega),
            show N - (2 * m - 1) = (N - 2 * m) + 1 by omega,
            uwcConfig_succ, hcfg, uwcStep_pairList_even]
          rfl
      · rcases ps with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, rest'⟩⟩⟩
        · simp at hlen; omega
        · simp at hlen; omega
        · simp at hlen; omega
        · set y := (p₀ + p₁ + 1) / 2
          set z := (p₁ + p₂ + 2 * y + 1) / 4
          set ps' := (p₂ :: rest') ++ [z]
          have hcfg' : uwcConfig N (N - 2 * (m - 1)) = pairList ps' := by
            rw [show N - 2 * (m - 1) = (N - 2 * m) + 2 by omega, uwcConfig_succ, uwcConfig_succ,
              hcfg, uwcStep_pairList_even, uwcStep_pairList_odd_ge_two]
          have hlen' : ps'.length = m - 1 := by simp [ps'] at hlen ⊢; omega
          have hj_lt : j < (p₂ :: rest').length := by simp at hlen ⊢; omega
          have hget : ps'[j]'(by omega) = (p₂ :: rest')[j]'hj_lt :=
            List.getElem_append_left hj_lt
          have hih := ih (m - 1) (by omega) (by omega) (by omega) ps' hlen' hcfg' j (by omega)
          rw [show 2 * (m - 1) - j = 2 * m - (j + 2) by omega] at hih
          exact hget.symm.trans hih

/-- When `2 * m` bananas remain (`1 ≤ m`, `2 * m ≤ N`), `uwcConfig N (N - 2 * m)` consists of `m`
pairs located at `e_{2m}, ..., e_{m+1}`. -/
theorem uwcConfig_even_pairs {N m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ N) :
    uwcConfig N (N - 2 * m) =
      pairList (List.ofFn (fun i : Fin m ↦ uwcEatPos N (2 * m - i.val))) := by
  rcases exists_pairList_uwcConfig hm h2m with ⟨ps, hlen, hcfg⟩
  rw [hcfg]
  congr 1
  refine List.ext_getElem (by simp [hlen]) (fun i hi1 _ ↦ ?_)
  rw [List.getElem_ofFn]
  exact pairList_entry_eq_uwcEatPos m hm h2m ps hlen hcfg i (hlen ▸ hi1)

/-- When `2 * m + 1` bananas remain after an even step (`1 ≤ m`, `2 * m + 2 ≤ N`),
`uwcConfig N (N - (2 * m + 1))` consists of `m` pairs at `e_{2m+1}, ..., e_{m+2}` plus one
furthest banana at `(e_{2m+2} + e_{2m+1} + 1) / 2`. -/
theorem uwcConfig_odd_step {N m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m + 2 ≤ N) :
    uwcConfig N (N - (2 * m + 1)) =
      pairList (List.ofFn (fun i : Fin m ↦ uwcEatPos N (2 * m + 1 - i.val))) ++
        [(uwcEatPos N (2 * m + 2) + uwcEatPos N (2 * m + 1) + 1) / 2] := by
  have heven := uwcConfig_even_pairs (N := N) (m := m + 1) (by omega) (by omega)
  have hofFn : List.ofFn (fun i : Fin (m + 1) ↦ uwcEatPos N (2 * (m + 1) - i.val)) =
      uwcEatPos N (2 * m + 2) :: uwcEatPos N (2 * m + 1) ::
        List.ofFn (fun i : Fin (m - 1) ↦ uwcEatPos N (2 * m - i.val)) := by
    refine List.ext_getElem (by simp; omega) (fun j hj1 _ ↦ ?_)
    rw [List.getElem_ofFn]
    rcases j with _ | _ | k
    · simp [show 2 * (m + 1) - 0 = 2 * m + 2 by omega]
    · simp [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    · simp only [List.getElem_cons_succ, List.getElem_ofFn]
      congr 1; omega
  have htail : uwcEatPos N (2 * m + 1) ::
      List.ofFn (fun i : Fin (m - 1) ↦ uwcEatPos N (2 * m - i.val)) =
      List.ofFn (fun i : Fin m ↦ uwcEatPos N (2 * m + 1 - i.val)) := by
    refine List.ext_getElem (by simp; omega) (fun j hj1 _ ↦ ?_)
    rw [List.getElem_ofFn]
    rcases j with _ | k
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_ofFn]
      congr 1; omega
  rw [show N - (2 * m + 1) = (N - 2 * (m + 1)) + 1 by omega, uwcConfig_succ, heven, hofFn,
    uwcStep_pairList_even, htail]

/-- Initial `m` pairs for an even number `N = 2m` (`m ≥ 2`) all lie at `0`. -/
theorem uwcEatPos_even_init {m k : ℕ} (hm : 2 ≤ m) (hk1 : m + 1 ≤ k) (hk2 : k ≤ 2 * m) :
    uwcEatPos (2 * m) k = 0 := by
  have heq := uwcConfig_even_pairs (N := 2 * m) (m := m) (by omega) le_rfl
  simp only [Nat.sub_self, uwcConfig_zero, ← pairList_replicate] at heq
  have hlist := pairList_inj heq.symm
  have hget := (List.ext_getElem_iff.mp hlist).2 (2 * m - k) (by simp; omega) (by simp; omega)
  simp only [List.getElem_ofFn, List.getElem_replicate] at hget
  rwa [show 2 * m - (2 * m - k) = k by omega] at hget

/-- For every `m : ℕ`, the first banana for `N = 2 * m + 1` is eaten at `e_{2m+1} = 0`. -/
theorem uwcEatPos_odd_top {m : ℕ} :
    uwcEatPos (2 * m + 1) (2 * m + 1) = 0 := by
  rw [uwcEatPos_eq_headD (by omega) le_rfl, Nat.sub_self, uwcConfig_zero, List.replicate_succ]
  rfl

/-- For odd `N = 2m + 1` (`m ≥ 2`), eating positions `e_{m+2}, ..., e_{2m}` all equal `0`. -/
theorem uwcEatPos_odd_mid {m k : ℕ} (hm : 2 ≤ m) (hk1 : m + 2 ≤ k) (hk2 : k ≤ 2 * m) :
    uwcEatPos (2 * m + 1) k = 0 := by
  have h1 := uwcConfig_odd_first_step hm
  have h2 := uwcConfig_even_pairs (N := 2 * m + 1) (m := m) (by omega) (by omega)
  rw [show 2 * m + 1 - 2 * m = 1 by omega, h1] at h2
  have hlist := pairList_inj h2.symm
  have hget := (List.ext_getElem_iff.mp hlist).2 (2 * m - k) (by simp; omega) (by simp; omega)
  rw [List.getElem_ofFn, List.getElem_append_left (by simp; omega), List.getElem_replicate] at hget
  rwa [show 2 * m - (2 * m - k) = k by omega] at hget

/-- For odd `N = 2m + 1` (`m ≥ 2`), the pivot pair lies at `e_{m+1} = 1/4`. -/
theorem uwcEatPos_odd_pivot {m : ℕ} (hm : 2 ≤ m) :
    uwcEatPos (2 * m + 1) (m + 1) = 1 / 4 := by
  have h1 := uwcConfig_odd_first_step hm
  have h2 := uwcConfig_even_pairs (N := 2 * m + 1) (m := m) (by omega) (by omega)
  rw [show 2 * m + 1 - 2 * m = 1 by omega, h1] at h2
  have hlist := pairList_inj h2.symm
  have hget := (List.ext_getElem_iff.mp hlist).2 (m - 1) (by simp; omega) (by simp)
  rw [List.getElem_ofFn, List.getElem_append_right (by simp)] at hget
  simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero] at hget
  rwa [show 2 * m - (m - 1) = m + 1 by omega] at hget

/-- Last-step relation `e_1 = e_2 + 1` for all `N ≥ 2`. -/
theorem uwcEatPos_one {N : ℕ} (hN : 2 ≤ N) :
    uwcEatPos N 1 = uwcEatPos N 2 + 1 := by
  have h2 := uwcConfig_even_pairs (N := N) (m := 1) le_rfl (by omega)
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.sub_zero, pairList_cons,
    pairList_nil] at h2
  rw [uwcEatPos_eq_headD le_rfl (by omega), show N - 1 = (N - 2) + 1 by omega, uwcConfig_succ,
    h2]
  rfl

/-- Relation `e_2 = (2 / 3) * e_3 + (1 / 3) * e_4 + 2 / 3` for all `N ≥ 4`. -/
theorem uwcEatPos_two {N : ℕ} (hN : 4 ≤ N) :
    uwcEatPos N 2 =
      (2 / 3) * uwcEatPos N 3 + (1 / 3) * uwcEatPos N 4 + 2 / 3 := by
  have h4 := uwcConfig_even_pairs (N := N) (m := 2) (by omega) (by omega)
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero] at h4
  have h2 := uwcConfig_even_pairs (N := N) (m := 1) le_rfl (by omega)
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.sub_zero] at h2
  have hstep : uwcConfig N (N - 2) =
      pairList [(uwcEatPos N 3 + 2 * ((uwcEatPos N 4 + uwcEatPos N 3 + 1) / 2) + 1) / 3] := by
    rw [show N - 2 = (N - 4) + 2 by omega, uwcConfig_succ, uwcConfig_succ, h4,
      uwcStep_pairList_even, uwcStep_pairList_odd_one]
  rw [h2] at hstep
  have hinj := List.head_eq_of_cons_eq (pairList_inj hstep)
  linarith

/-- Linear recurrence for eating positions: for all `2 ≤ k` with `2 * k ≤ N`,
`e_k = (1 / 4) * e_{2k-2} + (1 / 2) * e_{2k-1} + (1 / 4) * e_{2k} + 1 / 2`. -/
theorem uwcEatPos_rec {N k : ℕ} (hk : 2 ≤ k) (hNk : 2 * k ≤ N) :
    uwcEatPos N k =
      (1 / 4) * uwcEatPos N (2 * k - 2) +
        (1 / 2) * uwcEatPos N (2 * k - 1) +
        (1 / 4) * uwcEatPos N (2 * k) + 1 / 2 := by
  by_cases hk2 : k = 2
  · subst hk2
    have h2 := uwcEatPos_two (N := N) (by omega)
    rw [show 2 * 2 - 2 = 2 by rfl, show 2 * 2 - 1 = 3 by rfl, show 2 * 2 = 4 by rfl]
    linarith
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
    have htop := uwcConfig_even_pairs (N := N) (m := r + 3) (by omega) hNk
    have hofFn : List.ofFn (fun i : Fin (r + 3) ↦ uwcEatPos N (2 * (r + 3) - i.val)) =
        uwcEatPos N (2 * (r + 3)) :: uwcEatPos N (2 * (r + 3) - 1) ::
          uwcEatPos N (2 * (r + 3) - 2) ::
          List.ofFn (fun i : Fin r ↦ uwcEatPos N (2 * (r + 3) - 3 - i.val)) := by
      refine List.ext_getElem (by simp) (fun j hj1 _ ↦ ?_)
      rw [List.getElem_ofFn]
      rcases j with _ | _ | _ | k
      · simp
      · simp
      · simp
      · simp only [List.getElem_cons_succ, List.getElem_ofFn]
        congr 1; omega
    have hnext := uwcConfig_even_pairs (N := N) (m := r + 2) (by omega) (by omega)
    have hstep : uwcConfig N (N - 2 * (r + 2)) =
        pairList ((uwcEatPos N (2 * (r + 3) - 2) ::
          List.ofFn (fun i : Fin r ↦ uwcEatPos N (2 * (r + 3) - 3 - i.val))) ++
          [(uwcEatPos N (2 * (r + 3) - 1) + uwcEatPos N (2 * (r + 3) - 2) +
            2 * ((uwcEatPos N (2 * (r + 3)) + uwcEatPos N (2 * (r + 3) - 1) + 1) / 2) + 1) /
            4]) := by
      rw [show N - 2 * (r + 2) = (N - 2 * (r + 3)) + 2 by omega, uwcConfig_succ, uwcConfig_succ,
        htop, hofFn, uwcStep_pairList_even, uwcStep_pairList_odd_ge_two]
    rw [hnext] at hstep
    have hlist := pairList_inj hstep
    have hlen_l : (uwcEatPos N (2 * (r + 3) - 2) ::
        List.ofFn (fun i : Fin r ↦ uwcEatPos N (2 * (r + 3) - 3 - i.val))).length = r + 1 := by
      simp
    have hget := (List.ext_getElem_iff.mp hlist).2 (r + 1) (by simp) (by simp)
    rw [List.getElem_ofFn, List.getElem_append_right (by rw [hlen_l])] at hget
    simp only [hlen_l, Nat.sub_self, List.getElem_cons_zero] at hget
    rw [show 2 * (r + 2) - (r + 1) = r + 3 by omega] at hget
    linarith

/-- Nonnegativity of every UWC eating position `e_k`. -/
theorem uwcEatPos_nonneg (N k : ℕ) : 0 ≤ uwcEatPos N k := by
  by_cases hrange : 1 ≤ k ∧ k ≤ N
  · suffices h : ∀ d, ∀ k, 1 ≤ k → k ≤ N → N - k = d → 0 ≤ uwcEatPos N k from
      h (N - k) k hrange.1 hrange.2 rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro k hk1 hkN hd
        by_cases hN1 : N = 1
        · subst hN1; obtain rfl : k = 1 := by omega
          simp
        by_cases hN2 : N = 2
        · subst hN2; have : k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl <;> simp
        by_cases hN3 : N = 3
        · subst hN3; have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl | rfl
          · simp; norm_num
          · simp
          · simp
        by_cases htop : N < 2 * k
        · rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
          · rw [uwcEatPos_even_init (by omega) (by omega) hkN]
          · by_cases hpiv : k = m + 1
            · subst hpiv; rw [uwcEatPos_odd_pivot (by omega)]; norm_num
            · by_cases htop' : k = 2 * m + 1
              · subst htop'; rw [uwcEatPos_odd_top]
              · rw [uwcEatPos_odd_mid (by omega) (by omega) (by omega)]
        · by_cases hk1_eq : k = 1
          · subst hk1_eq
            rw [uwcEatPos_one (by omega)]
            have ih2 := ih (N - 2) (by omega) 2 (by omega) (by omega) rfl
            linarith
          · by_cases hk2_eq : k = 2
            · subst hk2_eq
              rw [uwcEatPos_two (by omega)]
              have ih3 := ih (N - 3) (by omega) 3 (by omega) (by omega) rfl
              have ih4 := ih (N - 4) (by omega) 4 (by omega) (by omega) rfl
              linarith
            · rw [uwcEatPos_rec (by omega) (by omega)]
              have iha := ih (N - (2 * k - 2)) (by omega) (2 * k - 2) (by omega) (by omega) rfl
              have ihb := ih (N - (2 * k - 1)) (by omega) (2 * k - 1) (by omega) (by omega) rfl
              have ihc := ih (N - 2 * k) (by omega) (2 * k) (by omega) (by omega) rfl
              linarith
  · simp [uwcEatPos, hrange]

/-- For every `N ≥ 1`, the first banana is eaten at `e_N = 0`. -/
theorem uwcEatPos_last {N : ℕ} (hN : 1 ≤ N) : uwcEatPos N N = 0 := by
  rw [uwcEatPos_eq_headD hN le_rfl, Nat.sub_self, uwcConfig_zero]
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [hn, List.replicate_succ]
  rfl

end

end Papers.arxiv_2403_19667
