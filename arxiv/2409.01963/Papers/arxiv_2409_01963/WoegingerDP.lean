module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.WoegingerProblem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Woeginger's Configuration Dynamic Program for Maximin Share

This module implements Woeginger's fixed-dimension configuration dynamic program (`dpTable`,
`bestDPConfigs`) over rounded large-item classes, proves its optimality invariant
(`bestDPConfigs_spec`), and certifies that `bestDPConfigs K` is `ComputableInPolyTime` for every
fixed rounding granularity `K`.

## Main definitions

* `Papers.arxiv_2409_01963.allConfigs`, `cfgRawScore`, `cfgScore`: valid single-bin large-item
  configurations and their capped rounded scores.
* `Papers.arxiv_2409_01963.targetVec`, `bestDPConfigs`: large-item supply count vector and
  optimal configuration-selection DP.

## Main results

* `Papers.arxiv_2409_01963.bestDPConfigs_sound`, `bestDPConfigs_spec`: soundness and optimality
  of `bestDPConfigs`.
* `Papers.arxiv_2409_01963.computableInPolyTime_bestDPConfigs`: native multitape polynomial-time
  certificate for `bestDPConfigs K`.
-/

public section

namespace Papers.arxiv_2409_01963

open Turing.MultiTapeTM ComputableInPolyTime

section VectorsAndConfigs

/-- Fixed-dimension vector enumeration: all length-`d` lists of naturals `≤ cap`. -/
private def allVectors (cap : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 => (allVectors cap d).flatMap fun xs => (List.range (cap + 1)).map fun x => x :: xs

/-- Fixed-dimension radix index for `allVectors cap d`. -/
private def vecIdxD (cap : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | d + 1, x :: xs => vecIdxD cap d xs * (cap + 1) + x
  | _ + 1, [] => 0

private theorem length_allVectors (cap d : ℕ) : (allVectors cap d).length = (cap + 1) ^ d := by
  induction d with
  | zero => simp [allVectors]
  | succ d ih =>
    simp only [allVectors, List.length_flatMap, List.map_const', List.length_map,
      List.length_range, List.sum_replicate, smul_eq_mul, ih, Nat.pow_succ]

private theorem mem_allVectors_iff (cap d : ℕ) (v : List ℕ) :
    v ∈ allVectors cap d ↔ v.length = d ∧ ∀ x ∈ v, x ≤ cap := by
  induction d generalizing v with
  | zero =>
    simp only [allVectors, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ d ih =>
    simp only [allVectors, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨xs, hxs, x, hx, rfl⟩
      obtain ⟨hlen, hle⟩ := (ih xs).1 hxs
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hmem
      · omega
      · exact hle y hmem
    · rintro ⟨hlen, hle⟩
      cases v with
      | nil => simp at hlen
      | cons x xs =>
        refine ⟨xs, (ih xs).2 ⟨by simp at hlen; omega, fun y hy =>
          hle y (List.mem_cons_of_mem _ hy)⟩, x, ?_, rfl⟩
        have := hle x (List.mem_cons_self ..)
        omega

private theorem nodup_allVectors (cap d : ℕ) : (allVectors cap d).Nodup := by
  induction d with
  | zero => simp [allVectors]
  | succ d ih =>
    simp only [allVectors]
    refine List.nodup_flatMap.2 ⟨fun xs _ => ?_, ?_⟩
    · exact List.nodup_range.map fun a b h => (List.cons.inj h).1
    · refine ih.pairwise_of_forall_ne fun xs _ ys _ hne z hz1 hz2 => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hz1
      obtain ⟨_, _, hEq⟩ := List.mem_map.1 hz2
      exact hne (List.cons.inj hEq).2.symm

private theorem getElem?_flatMap_const_len {α β : Type} (l : List α) (f : α → List β)
    (B : ℕ) (hB : ∀ a ∈ l, (f a).length = B) {i r : ℕ} (hi : i < l.length) (hr : r < B) :
    (l.flatMap f)[i * B + r]? = (f l[i])[r]? := by
  induction l generalizing i with
  | nil => cases hi
  | cons a l ih =>
    simp only [List.flatMap_cons]
    have haB : (f a).length = B := hB a (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i =>
      rw [List.getElem?_append_right (by rw [haB]; nlinarith)]
      have hidx : (i + 1) * B + r - (f a).length = i * B + r := by rw [haB]; ring_nf; omega
      rw [hidx]
      exact ih (fun x hx => hB x (List.mem_cons_of_mem _ hx)) (by simpa using hi)

private theorem vecIdxD_lt (cap d : ℕ) {v : List ℕ} (hlen : v.length = d)
    (hle : ∀ x ∈ v, x ≤ cap) : vecIdxD cap d v < (cap + 1) ^ d := by
  induction d generalizing v with
  | zero => simp [vecIdxD]
  | succ d ih =>
    cases v with
    | nil => simp at hlen
    | cons x xs =>
      simp only [vecIdxD, Nat.pow_succ]
      have hxs : vecIdxD cap d xs < (cap + 1) ^ d :=
        ih (by simpa using hlen) fun y hy => hle y (List.mem_cons_of_mem _ hy)
      have hx : x < cap + 1 := by have := hle x (List.mem_cons_self ..); omega
      have hstep : vecIdxD cap d xs + 1 ≤ (cap + 1) ^ d := hxs
      have hmul : (vecIdxD cap d xs + 1) * (cap + 1) ≤ (cap + 1) ^ d * (cap + 1) :=
        Nat.mul_le_mul_right (cap + 1) hstep
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega

private theorem getElem?_allVectors (cap d : ℕ) {v : List ℕ} (hlen : v.length = d)
    (hle : ∀ x ∈ v, x ≤ cap) : (allVectors cap d)[vecIdxD cap d v]? = some v := by
  induction d generalizing v with
  | zero =>
    cases v with
    | nil => simp [allVectors, vecIdxD]
    | cons _ _ => simp at hlen
  | succ d ih =>
    cases v with
    | nil => simp at hlen
    | cons x xs =>
      have hxs_len : xs.length = d := by simpa using hlen
      have hxs_le : ∀ y ∈ xs, y ≤ cap := fun y hy => hle y (List.mem_cons_of_mem _ hy)
      have hx : x < cap + 1 := by have := hle x (List.mem_cons_self ..); omega
      have hi : vecIdxD cap d xs < (allVectors cap d).length := by
        rw [length_allVectors]; exact vecIdxD_lt cap d hxs_len hxs_le
      have hget_xs : (allVectors cap d)[vecIdxD cap d xs] = xs := by
        have h := ih hxs_len hxs_le
        rw [List.getElem?_eq_getElem hi] at h
        exact Option.some.inj h
      simp only [allVectors, vecIdxD]
      rw [getElem?_flatMap_const_len (allVectors cap d)
        (fun ys => (List.range (cap + 1)).map fun y => y :: ys) (cap + 1)
        (fun _ _ => by simp) hi hx, hget_xs]
      simp [List.getElem?_map, List.getElem?_range hx]

/-- All length-`len` configurations whose entries sum to at most `budget`. -/
@[expose] def boundedVectors : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | len + 1, budget =>
    (List.range (budget + 1)).flatMap fun x =>
      (boundedVectors len (budget - x)).map fun xs => x :: xs

theorem mem_boundedVectors_iff (len budget : ℕ) (v : List ℕ) :
    v ∈ boundedVectors len budget ↔ v.length = len ∧ v.sum ≤ budget := by
  induction len generalizing budget v with
  | zero =>
    simp only [boundedVectors, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | succ len ih =>
    simp only [boundedVectors, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x, hx, xs, hxs, rfl⟩
      obtain ⟨hlen, hsum⟩ := (ih (budget - x) xs).1 hxs
      exact ⟨by simp [hlen], by simp [List.sum_cons]; omega⟩
    · rintro ⟨hlen, hsum⟩
      cases v with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons, List.sum_cons] at hlen hsum
        refine ⟨x, by omega, xs, (ih (budget - x) xs).2 ⟨by omega, by omega⟩, rfl⟩

/-- The fixed constant list of all valid single-bin large-item configurations for parameter `K`. -/
@[expose] def allConfigs (K : ℕ) : List (List ℕ) := boundedVectors (classCount K) K

theorem mem_allConfigs_iff (K : ℕ) (cfg : List ℕ) :
    cfg ∈ allConfigs K ↔ cfg.length = classCount K ∧ cfg.sum ≤ K :=
  mem_boundedVectors_iff (classCount K) K cfg

/-- Raw rounded score `∑_c cfg[c] * (K + c)` of a configuration `cfg`. -/
@[expose] def cfgRawScore (K : ℕ) (cfg : List ℕ) : ℕ :=
  (cfg.zipIdx.map fun p => p.1 * (K + p.2)).sum

theorem cfgRawScore_eq_sum_range (K : ℕ) (cfg : List ℕ) :
    cfgRawScore K cfg = ((List.range cfg.length).map fun c => cfg.getD c 0 * (K + c)).sum := by
  unfold cfgRawScore
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_zipIdx] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add,
    List.getD_eq_getElem _ _ hi]

/-- Capped rounded score `min (K^2 - K) (cfgRawScore K cfg)` of a single bin configuration. -/
@[expose] def cfgScore (K : ℕ) (cfg : List ℕ) : ℕ :=
  min (K * K - K) (cfgRawScore K cfg)

theorem cfgScore_le (K : ℕ) (cfg : List ℕ) : cfgScore K cfg ≤ K * K - K :=
  Nat.min_le_left _ _

private def vecLeConst : List ℕ → List ℕ → Bool
  | [], _ => true
  | c :: cs, v => decide (c ≤ v.headD 0) && vecLeConst cs v.tail

private def vecSubConst : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: cs, v => (v.headD 0 - c) :: vecSubConst cs v.tail

/-- Componentwise vector addition of two lists of length `d`. -/
@[expose] def vecAdd : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => (a + bs.headD 0) :: vecAdd as bs.tail

/-- Zero vector of length `d`. -/
@[expose] def zeroVec (d : ℕ) : List ℕ := List.replicate d 0

/-- Componentwise sum of a list of `d`-dimensional vectors. -/
@[expose] def vecSum (d : ℕ) (cs : List (List ℕ)) : List ℕ :=
  cs.foldr vecAdd (zeroVec d)

private theorem length_vecAdd (a b : List ℕ) : (vecAdd a b).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => simp [vecAdd, ih]

theorem length_vecSum (d : ℕ) (cs : List (List ℕ)) (h : ∀ c ∈ cs, c.length = d) :
    (vecSum d cs).length = d := by
  induction cs with
  | nil => simp [vecSum, zeroVec]
  | cons c cs _ =>
    simp only [vecSum, List.foldr_cons]
    rw [length_vecAdd, h c (List.mem_cons_self ..)]

private theorem getD_vecAdd (a b : List ℕ) (i : ℕ) (hi : i < a.length) :
    (vecAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => cases b <;> simp [vecAdd]
    | succ i =>
      cases b with
      | nil =>
        have h := ih [] i (by simpa using hi)
        simpa [vecAdd, List.getD_eq_getElem?_getD] using h
      | cons y ys =>
        have h := ih ys i (by simpa using hi)
        simpa [vecAdd, List.getD_eq_getElem?_getD] using h

private theorem length_vecSubConst (cfg v : List ℕ) :
    (vecSubConst cfg v).length = cfg.length := by
  induction cfg generalizing v with
  | nil => rfl
  | cons c cs ih => simp [vecSubConst, ih]

private theorem vecSubConst_le {cfg v : List ℕ} {cap : ℕ} (h : ∀ x ∈ v, x ≤ cap) :
    ∀ x ∈ vecSubConst cfg v, x ≤ cap := by
  induction cfg generalizing v with
  | nil => intro x hx; cases hx
  | cons c cs ih =>
    intro x hx
    simp only [vecSubConst, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · cases v with
      | nil => simp [List.headD]
      | cons y ys =>
        have hy := h y (List.mem_cons_self ..)
        rw [List.headD_cons]
        omega
    · apply ih (v := v.tail) ?_ x hmem
      intro y hy
      cases v with
      | nil => cases hy
      | cons z zs => exact h y (List.mem_cons_of_mem _ hy)

private theorem vecAdd_vecSubConst {cfg v : List ℕ} (hlen : cfg.length = v.length)
    (hle : vecLeConst cfg v = true) : vecAdd cfg (vecSubConst cfg v) = v := by
  induction cfg generalizing v with
  | nil => cases v <;> simp_all [vecAdd]
  | cons c cs ih =>
    cases v with
    | nil => simp at hlen
    | cons x xs =>
      change (decide (c ≤ x) && vecLeConst cs xs) = true at hle
      rw [Bool.and_eq_true, decide_eq_true_eq] at hle
      simp only [vecSubConst, List.headD_cons, List.tail_cons, vecAdd]
      congr 1
      · omega
      · exact ih (by simpa using hlen) hle.2

private theorem vecLeConst_vecAdd (cfg u : List ℕ) (hlen : cfg.length = u.length) :
    vecLeConst cfg (vecAdd cfg u) = true := by
  induction cfg generalizing u with
  | nil => rfl
  | cons c cs ih =>
    cases u with
    | nil => simp at hlen
    | cons x xs =>
      change (decide (c ≤ c + x) && vecLeConst cs (vecAdd cs xs)) = true
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih xs (by simpa using hlen)⟩

private theorem vecSubConst_vecAdd (cfg u : List ℕ) (hlen : cfg.length = u.length) :
    vecSubConst cfg (vecAdd cfg u) = u := by
  induction cfg generalizing u with
  | nil => cases u <;> simp_all [vecSubConst]
  | cons c cs ih =>
    cases u with
    | nil => simp at hlen
    | cons x xs =>
      simp only [vecAdd, vecSubConst, List.headD_cons, List.tail_cons]
      congr 1
      · omega
      · exact ih xs (by simpa using hlen)

theorem getD_vecSum (d : ℕ) (cs : List (List ℕ)) (h : ∀ c ∈ cs, c.length = d)
    {i : ℕ} (hi : i < d) :
    (vecSum d cs).getD i 0 = (cs.map fun c => c.getD i 0).sum := by
  induction cs with
  | nil =>
    simp [vecSum, zeroVec, List.getD_eq_getElem?_getD, hi]
  | cons c cs ih =>
    simp only [vecSum, List.foldr_cons, List.map_cons, List.sum_cons]
    have hc : c.length = d := h c (List.mem_cons_self ..)
    rw [getD_vecAdd c _ i (hc.symm ▸ hi)]
    change c.getD i 0 + (vecSum d cs).getD i 0 = _
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem vecAllZero_iff (d : ℕ) (v : List ℕ) (hlen : v.length = d) :
    v.all (· == 0) = true ↔ v = zeroVec d := by
  induction d generalizing v with
  | zero =>
    cases v with
    | nil => simp [zeroVec]
    | cons _ _ => simp at hlen
  | succ d ih =>
    cases v with
    | nil => simp at hlen
    | cons x xs =>
      have hxs := ih xs (by simpa using hlen)
      simp only [List.all_cons, beq_iff_eq, Bool.and_eq_true, hxs, zeroVec, List.replicate_succ,
        List.cons.injEq]

end VectorsAndConfigs

section DynamicProgram

/-- DP table entry: `none` (unreachable) or `some (totalScore, configsList)`. -/
abbrev DPEntry := Option (ℕ × List (List ℕ))

/-- Unary encoding of a DP table entry. -/
abbrev encDPEntry : DPEntry ↪ List Bool :=
  encOption (encPair encUnary (encList (encList encUnary)))

private def pickBetter (e₁ e₂ : DPEntry) : DPEntry :=
  match e₁, e₂ with
  | none, e₂ => e₂
  | e₁, none => e₁
  | some (s₁, c₁), some (s₂, c₂) =>
    if s₁ < s₂ then some (s₂, c₂) else some (s₁, c₁)

private def dpInit (d m : ℕ) : List DPEntry :=
  (allVectors m d).map fun v => if v.all (· == 0) then some (0, []) else none

private def bestOverConfigs (K m : ℕ) (T : List DPEntry) (v : List ℕ) :
    List (List ℕ) → DPEntry
  | [] => none
  | cfg :: rest =>
    let cand : DPEntry :=
      if vecLeConst cfg v then
        match T.getD (vecIdxD m (classCount K) (vecSubConst cfg v)) none with
        | none => none
        | some (sc, prev) => some (sc + cfgScore K cfg, cfg :: prev)
      else none
    pickBetter cand (bestOverConfigs K m T v rest)

private def dpStep (K m : ℕ) (T : List DPEntry) : List DPEntry :=
  (allVectors m (classCount K)).map fun v => bestOverConfigs K m T v (allConfigs K)

private def dpTable (K n m : ℕ) : List DPEntry :=
  (dpStep K m)^[n] (dpInit (classCount K) m)

private structure DPInv (K m j : ℕ) (T : List DPEntry) : Prop where
  len : T.length = (m + 1) ^ (classCount K)
  sound : ∀ v sc cs, v.length = classCount K → (∀ x ∈ v, x ≤ m) →
    T.getD (vecIdxD m (classCount K) v) none = some (sc, cs) →
    cs.length = j ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧
      vecSum (classCount K) cs = v ∧ sc = (cs.map (cfgScore K)).sum
  complete : ∀ cs, cs.length = j → (∀ c ∈ cs, c ∈ allConfigs K) →
    (∀ x ∈ vecSum (classCount K) cs, x ≤ m) →
    ∃ sc cs',
      T.getD (vecIdxD m (classCount K) (vecSum (classCount K) cs)) none = some (sc, cs') ∧
      (cs.map (cfgScore K)).sum ≤ sc

private theorem pickBetter_cases (e₁ e₂ : DPEntry) {sc : ℕ} {cs : List (List ℕ)}
    (h : pickBetter e₁ e₂ = some (sc, cs)) : e₁ = some (sc, cs) ∨ e₂ = some (sc, cs) := by
  cases e₁ with
  | none => exact Or.inr h
  | some p₁ =>
    rcases p₁ with ⟨s₁, c₁⟩
    cases e₂ with
    | none => exact Or.inl h
    | some p₂ =>
      rcases p₂ with ⟨s₂, c₂⟩
      dsimp only [pickBetter] at h
      split_ifs at h
      · exact Or.inr h
      · exact Or.inl h

private theorem pickBetter_ge_left (e₁ e₂ : DPEntry) {s₁ : ℕ} {c₁ : List (List ℕ)}
    (h₁ : e₁ = some (s₁, c₁)) :
    ∃ sc cs, pickBetter e₁ e₂ = some (sc, cs) ∧ s₁ ≤ sc := by
  subst h₁
  cases e₂ with
  | none => exact ⟨s₁, c₁, rfl, le_rfl⟩
  | some p₂ =>
    rcases p₂ with ⟨s₂, c₂⟩
    dsimp only [pickBetter]
    split_ifs with hlt
    · exact ⟨s₂, c₂, rfl, Nat.le_of_lt hlt⟩
    · exact ⟨s₁, c₁, rfl, le_rfl⟩

private theorem pickBetter_ge_right (e₁ e₂ : DPEntry) {s₂ : ℕ} {c₂ : List (List ℕ)}
    (h₂ : e₂ = some (s₂, c₂)) :
    ∃ sc cs, pickBetter e₁ e₂ = some (sc, cs) ∧ s₂ ≤ sc := by
  subst h₂
  cases e₁ with
  | none => exact ⟨s₂, c₂, rfl, le_rfl⟩
  | some p₁ =>
    rcases p₁ with ⟨s₁, c₁⟩
    dsimp only [pickBetter]
    split_ifs with hlt
    · exact ⟨s₂, c₂, rfl, le_rfl⟩
    · exact ⟨s₁, c₁, rfl, by omega⟩

private theorem bestOverConfigs_sound {K m j : ℕ} {T : List DPEntry} (hT : DPInv K m j T)
    {v : List ℕ} (hvlen : v.length = classCount K) (hvle : ∀ x ∈ v, x ≤ m)
    {cfgs : List (List ℕ)} (hsub : ∀ c ∈ cfgs, c ∈ allConfigs K)
    {sc : ℕ} {cs : List (List ℕ)} (heq : bestOverConfigs K m T v cfgs = some (sc, cs)) :
    cs.length = j + 1 ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧
      vecSum (classCount K) cs = v ∧ sc = (cs.map (cfgScore K)).sum := by
  induction cfgs with
  | nil => simp [bestOverConfigs] at heq
  | cons cfg rest ih =>
    unfold bestOverConfigs at heq
    rcases pickBetter_cases _ _ heq with hcand | hrest
    · by_cases hle : vecLeConst cfg v = true
      · rw [ite_eq_left hle] at hcand
        cases hprev : T.getD (vecIdxD m (classCount K) (vecSubConst cfg v)) none with
        | none => rw [hprev] at hcand; cases hcand
        | some p =>
          rcases p with ⟨s₀, prev⟩
          rw [hprev] at hcand
          injection hcand with hpair
          injection hpair with hsc hcs
          have hcfg_mem : cfg ∈ allConfigs K := hsub cfg (List.mem_cons_self ..)
          have hcfg_len : cfg.length = classCount K :=
            ((mem_boundedVectors_iff (classCount K) K cfg).1 hcfg_mem).1
          have hsub_len : (vecSubConst cfg v).length = classCount K :=
            (length_vecSubConst cfg v).trans hcfg_len
          have hsub_le : ∀ x ∈ vecSubConst cfg v, x ≤ m := vecSubConst_le hvle
          obtain ⟨hplen, hpmem, hpsum, hpsc⟩ := hT.sound _ s₀ prev hsub_len hsub_le hprev
          subst hsc; subst hcs
          refine ⟨by simp [hplen], fun c hc => ?_, ?_, by simp [hpsc, Nat.add_comm]⟩
          · rcases List.mem_cons.1 hc with rfl | hcm
            · exact hcfg_mem
            · exact hpmem c hcm
          · change vecAdd cfg (vecSum (classCount K) prev) = v
            rw [hpsum]
            exact vecAdd_vecSubConst (hcfg_len.trans hvlen.symm) hle
      · rw [ite_eq_right hle] at hcand; cases hcand
    · exact ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) hrest

private theorem bestOverConfigs_complete {K m : ℕ} {T : List DPEntry} {v : List ℕ}
    {cfgs : List (List ℕ)} {cfg : List ℕ} (hcfg : cfg ∈ cfgs) (hle : vecLeConst cfg v = true)
    {s₀ : ℕ} {prev : List (List ℕ)}
    (hprev : T.getD (vecIdxD m (classCount K) (vecSubConst cfg v)) none = some (s₀, prev)) :
    ∃ sc cs, bestOverConfigs K m T v cfgs = some (sc, cs) ∧ s₀ + cfgScore K cfg ≤ sc := by
  induction cfgs with
  | nil => cases hcfg
  | cons c rest ih =>
    unfold bestOverConfigs
    rcases List.mem_cons.1 hcfg with rfl | hmem
    · apply pickBetter_ge_left
      rw [ite_eq_left hle, hprev]
    · obtain ⟨sc, cs, hres, hge⟩ := ih hmem
      obtain ⟨sc', cs', hres', hge'⟩ := pickBetter_ge_right _ _ hres
      exact ⟨sc', cs', hres', hge.trans hge'⟩

private theorem dpInit_inv (K m : ℕ) : DPInv K m 0 (dpInit (classCount K) m) where
  len := by simp [dpInit, length_allVectors]
  sound v sc cs hvlen hvle hget := by
    have hall := getElem?_allVectors m (classCount K) hvlen hvle
    rw [List.getD_eq_getElem?_getD, dpInit, List.getElem?_map, hall] at hget
    simp only [Option.map_some, Option.getD_some] at hget
    by_cases hz : v.all (· == 0) = true
    · rw [ite_eq_left hz] at hget
      injection hget with hpair
      injection hpair with hsc hcs
      subst hsc; subst hcs
      refine ⟨rfl, (fun _ h => by cases h), ?_, rfl⟩
      exact ((vecAllZero_iff (classCount K) v hvlen).1 hz).symm
    · rw [ite_eq_right hz] at hget; cases hget
  complete cs hlen _ _ := by
    cases cs with
    | cons _ _ => simp at hlen
    | nil =>
      have hzlen : (zeroVec (classCount K)).length = classCount K := by simp [zeroVec]
      have hzle : ∀ x ∈ zeroVec (classCount K), x ≤ m := fun x hx => by
        rw [(List.mem_replicate.1 hx).2]; exact Nat.zero_le m
      have hall := getElem?_allVectors m (classCount K) hzlen hzle
      refine ⟨0, [], ?_, le_rfl⟩
      rw [vecSum, List.foldr_nil, List.getD_eq_getElem?_getD, dpInit, List.getElem?_map, hall]
      simp [zeroVec]

private theorem dpStep_inv {K m j : ℕ} {T : List DPEntry} (hT : DPInv K m j T) :
    DPInv K m (j + 1) (dpStep K m T) where
  len := by simp [dpStep, length_allVectors]
  sound v sc cs hvlen hvle hget := by
    have hall := getElem?_allVectors m (classCount K) hvlen hvle
    rw [List.getD_eq_getElem?_getD, dpStep, List.getElem?_map, hall] at hget
    simp only [Option.map_some, Option.getD_some] at hget
    exact bestOverConfigs_sound hT hvlen hvle (fun _ h => h) hget
  complete cs hlen hmem hle := by
    cases cs with
    | nil => simp at hlen
    | cons cfg prev =>
      have hcfg : cfg ∈ allConfigs K := hmem cfg (List.mem_cons_self ..)
      have hprev_mem : ∀ c ∈ prev, c ∈ allConfigs K := fun c hc =>
        hmem c (List.mem_cons_of_mem _ hc)
      have hcfg_len : cfg.length = classCount K :=
        ((mem_boundedVectors_iff (classCount K) K cfg).1 hcfg).1
      have hprev_len : (vecSum (classCount K) prev).length = classCount K :=
        length_vecSum (classCount K) prev fun c hc =>
          ((mem_boundedVectors_iff (classCount K) K c).1 (hprev_mem c hc)).1
      set v := vecSum (classCount K) (cfg :: prev)
      have hv_eq : v = vecAdd cfg (vecSum (classCount K) prev) := rfl
      have hv_len : v.length = classCount K := by rw [hv_eq, length_vecAdd, hcfg_len]
      have hle_cfg : vecLeConst cfg v = true := by
        rw [hv_eq]; exact vecLeConst_vecAdd cfg _ (hcfg_len.trans hprev_len.symm)
      have hsub_eq : vecSubConst cfg v = vecSum (classCount K) prev := by
        rw [hv_eq]; exact vecSubConst_vecAdd cfg _ (hcfg_len.trans hprev_len.symm)
      have hprev_le : ∀ x ∈ vecSum (classCount K) prev, x ≤ m := by
        rw [← hsub_eq]; exact vecSubConst_le hle
      obtain ⟨s₀, prev', hget_prev, hs₀_ge⟩ :=
        hT.complete prev (by simpa using hlen) hprev_mem hprev_le
      have hget_sub : T.getD (vecIdxD m (classCount K) (vecSubConst cfg v)) none =
          some (s₀, prev') := by rwa [hsub_eq]
      obtain ⟨sc, cs', hbest, hsc_ge⟩ := bestOverConfigs_complete hcfg hle_cfg hget_sub
      have hall := getElem?_allVectors m (classCount K) hv_len hle
      refine ⟨sc, cs', ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, dpStep, List.getElem?_map, hall]
        simpa using hbest
      · simp only [List.map_cons, List.sum_cons]
        omega

private theorem dpTable_inv (K n m : ℕ) : DPInv K m n (dpTable K n m) := by
  induction n with
  | zero => exact dpInit_inv K m
  | succ n ih =>
    rw [dpTable, Function.iterate_succ_apply']
    exact dpStep_inv ih

/-- Count vector of available large items in each class `0, ..., classCount K - 1`. -/
@[expose] def targetVec (K T : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (classCount K)).map fun c =>
    (w.filter fun wg => itemClass K T wg == some c).length

theorem targetVec_length (K T : ℕ) (w : List ℕ) :
    (targetVec K T w).length = classCount K := by
  simp [targetVec]

theorem targetVec_getD (K T : ℕ) (w : List ℕ) {c : ℕ} (hc : c < classCount K) :
    (targetVec K T w).getD c 0 = w.countP fun wg => itemClass K T wg == some c := by
  have htl : (targetVec K T w).length = classCount K := targetVec_length K T w
  rw [List.getD_eq_getElem _ _ (htl.symm ▸ hc)]
  simp [targetVec, List.countP_eq_length_filter]

private def vecLeZip (v target : List ℕ) : Bool :=
  (v.zip target).all fun p => decide (p.1 ≤ p.2)

private theorem vecLeZip_iff (v target : List ℕ) (hlen : v.length = target.length) :
    vecLeZip v target = true ↔ ∀ i < v.length, v.getD i 0 ≤ target.getD i 0 := by
  induction v generalizing target with
  | nil => simp [vecLeZip]
  | cons a vs ih =>
    cases target with
    | nil => simp at hlen
    | cons b ts =>
      simp only [vecLeZip, List.zip_cons_cons, List.all_cons, decide_eq_true_eq, Bool.and_eq_true]
      rw [← vecLeZip, ih ts (by simpa using hlen)]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i => simpa using hrest i (by simpa using hi)
      · intro h
        exact ⟨by simpa using h 0 (by simp),
          fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩

/-- Optimal DP entry over all count vectors `v ≤ targetVec K T w`. -/
def bestDPConfigs (K n T : ℕ) (w : List ℕ) : DPEntry :=
  let target := targetVec K T w
  let tbl := dpTable K n w.length
  ((allVectors w.length (classCount K)).zip tbl).foldl
    (fun acc p => if vecLeZip p.1 target then pickBetter acc p.2 else acc) none

private theorem dpTable_pairs_sound (K n m : ℕ) :
    ∀ p ∈ (allVectors m (classCount K)).zip (dpTable K n m),
      ∀ sc' cs', p.2 = some (sc', cs') →
        cs'.length = n ∧ (∀ c ∈ cs', c ∈ allConfigs K) ∧
          vecSum (classCount K) cs' = p.1 ∧ sc' = (cs'.map (cfgScore K)).sum := by
  have hinv := dpTable_inv K n m
  intro p hp sc' cs' hp2
  obtain ⟨idx, hidx_get⟩ := List.mem_iff_getElem?.1 hp
  have hlen_zip : idx < ((allVectors m (classCount K)).zip (dpTable K n m)).length :=
    (List.getElem?_eq_some_iff.1 hidx_get).1
  have hidx_a : idx < (allVectors m (classCount K)).length := by
    simp [List.length_zip] at hlen_zip; omega
  have hidx_t : idx < (dpTable K n m).length := by
    simp [List.length_zip] at hlen_zip; omega
  rw [List.getElem?_eq_getElem hlen_zip, Option.some.injEq] at hidx_get
  have hp1_eq : p.1 = (allVectors m (classCount K))[idx] := by rw [← hidx_get]; simp
  have hp2_eq : p.2 = (dpTable K n m)[idx] := by rw [← hidx_get]; simp
  have hp1_mem : p.1 ∈ allVectors m (classCount K) := hp1_eq ▸ List.getElem_mem hidx_a
  obtain ⟨hp1_len, hp1_le⟩ := (mem_allVectors_iff m (classCount K) p.1).1 hp1_mem
  have hget_v := getElem?_allVectors m (classCount K) hp1_len hp1_le
  have hlt_v : vecIdxD m (classCount K) p.1 < (allVectors m (classCount K)).length := by
    rw [length_allVectors]; exact vecIdxD_lt m (classCount K) hp1_len hp1_le
  have hidx_eq : vecIdxD m (classCount K) p.1 = idx := by
    have h1 : (allVectors m (classCount K))[vecIdxD m (classCount K) p.1]'hlt_v = p.1 := by
      rw [List.getElem?_eq_getElem hlt_v] at hget_v
      exact Option.some.inj hget_v
    exact (List.Nodup.getElem_inj_iff (nodup_allVectors m (classCount K))).1 (h1.trans hp1_eq)
  have hget_tbl : (dpTable K n m).getD (vecIdxD m (classCount K) p.1) none = some (sc', cs') := by
    rw [hidx_eq, List.getD_eq_getElem _ _ hidx_t, ← hp2_eq, hp2]
  exact hinv.sound p.1 sc' cs' hp1_len hp1_le hget_tbl

private theorem foldl_bestDP_sound {K n T : ℕ} {w : List ℕ}
    {pairs : List (List ℕ × DPEntry)} {acc : DPEntry}
    (hacc : ∀ sc cs, acc = some (sc, cs) →
      cs.length = n ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧
        vecLeZip (vecSum (classCount K) cs) (targetVec K T w) = true ∧
        sc = (cs.map (cfgScore K)).sum)
    (hpairs : ∀ p ∈ pairs, ∀ sc cs, p.2 = some (sc, cs) →
      cs.length = n ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧
        vecSum (classCount K) cs = p.1 ∧ sc = (cs.map (cfgScore K)).sum)
    {sc : ℕ} {cs : List (List ℕ)}
    (heq : pairs.foldl (fun a p => if vecLeZip p.1 (targetVec K T w) then pickBetter a p.2 else a)
      acc = some (sc, cs)) :
    cs.length = n ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧
      vecLeZip (vecSum (classCount K) cs) (targetVec K T w) = true ∧
      sc = (cs.map (cfgScore K)).sum := by
  induction pairs generalizing acc with
  | nil => exact hacc sc cs heq
  | cons p ps ih =>
    simp only [List.foldl_cons] at heq
    refine ih (fun sc' cs' hstep => ?_) (fun q hq => hpairs q (List.mem_cons_of_mem _ hq)) heq
    split_ifs at hstep with hle
    · rcases pickBetter_cases _ _ hstep with ha | hp
      · exact hacc sc' cs' ha
      · obtain ⟨h1, h2, h3, h4⟩ := hpairs p (List.mem_cons_self ..) sc' cs' hp
        exact ⟨h1, h2, h3 ▸ hle, h4⟩
    · exact hacc sc' cs' hstep

private theorem foldl_bestDP_ge_acc {target : List ℕ} (pairs : List (List ℕ × DPEntry))
    {acc : DPEntry} {s₀ : ℕ} {c₀ : List (List ℕ)} (hacc : acc = some (s₀, c₀)) :
    ∃ sc cs, pairs.foldl (fun a p => if vecLeZip p.1 target then pickBetter a p.2 else a) acc =
      some (sc, cs) ∧ s₀ ≤ sc := by
  induction pairs generalizing acc s₀ c₀ with
  | nil => exact ⟨s₀, c₀, hacc, le_rfl⟩
  | cons p ps ih =>
    simp only [List.foldl_cons]
    split_ifs
    · obtain ⟨s₁, c₁, hpb, hge⟩ := pickBetter_ge_left acc p.2 hacc
      obtain ⟨sc, cs, hres, hge'⟩ := ih hpb
      exact ⟨sc, cs, hres, hge.trans hge'⟩
    · exact ih hacc

private theorem foldl_bestDP_ge_mem {target : List ℕ} (pairs : List (List ℕ × DPEntry))
    (acc : DPEntry) {v : List ℕ} {s₀ : ℕ} {c₀ : List (List ℕ)}
    (hmem : (v, some (s₀, c₀)) ∈ pairs) (hle : vecLeZip v target = true) :
    ∃ sc cs, pairs.foldl (fun a p => if vecLeZip p.1 target then pickBetter a p.2 else a) acc =
      some (sc, cs) ∧ s₀ ≤ sc := by
  induction pairs generalizing acc with
  | nil => cases hmem
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hmem with rfl | htail
    · rw [ite_eq_left hle]
      obtain ⟨s₁, c₁, hpb, hge⟩ := pickBetter_ge_right acc (some (s₀, c₀)) rfl
      obtain ⟨sc, cs, hres, hge'⟩ := foldl_bestDP_ge_acc ps hpb
      exact ⟨sc, cs, hres, hge.trans hge'⟩
    · exact ih _ htail

theorem bestDPConfigs_sound {K n T : ℕ} {w : List ℕ} {sc : ℕ} {cs : List (List ℕ)}
    (heq : bestDPConfigs K n T w = some (sc, cs)) :
    cs.length = n ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧
      (∀ i < classCount K, (vecSum (classCount K) cs).getD i 0 ≤ (targetVec K T w).getD i 0) ∧
      sc = (cs.map (cfgScore K)).sum := by
  unfold bestDPConfigs at heq
  obtain ⟨h1, h2, h3, h4⟩ := foldl_bestDP_sound (fun _ _ h => by cases h)
    (dpTable_pairs_sound K n w.length) heq
  have hsum_len : (vecSum (classCount K) cs).length = classCount K :=
    length_vecSum (classCount K) cs fun c hc =>
      ((mem_boundedVectors_iff (classCount K) K c).1 (h2 c hc)).1
  have htarget_len : (targetVec K T w).length = classCount K := by simp [targetVec]
  exact ⟨h1, h2, fun i hi =>
    (vecLeZip_iff _ _ (hsum_len.trans htarget_len.symm)).1 h3 i (hsum_len.symm ▸ hi), h4⟩

theorem bestDPConfigs_spec {K n T : ℕ} {w : List ℕ} (csOpt : List (List ℕ))
    (hlen : csOpt.length = n) (hmem : ∀ c ∈ csOpt, c ∈ allConfigs K)
    (hle : ∀ i < classCount K,
      (vecSum (classCount K) csOpt).getD i 0 ≤ (targetVec K T w).getD i 0) :
    ∃ sc cs, bestDPConfigs K n T w = some (sc, cs) ∧
      cs.length = n ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧
      (∀ i < classCount K, (vecSum (classCount K) cs).getD i 0 ≤ (targetVec K T w).getD i 0) ∧
      (csOpt.map (cfgScore K)).sum ≤ sc ∧ sc = (cs.map (cfgScore K)).sum := by
  have hinv := dpTable_inv K n w.length
  set vOpt := vecSum (classCount K) csOpt
  have hvOpt_len : vOpt.length = classCount K :=
    length_vecSum (classCount K) csOpt fun c hc =>
      ((mem_boundedVectors_iff (classCount K) K c).1 (hmem c hc)).1
  have htarget_len : (targetVec K T w).length = classCount K := by simp [targetVec]
  have hvOpt_le_m : ∀ x ∈ vOpt, x ≤ w.length := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < classCount K := hvOpt_len ▸ hi
    have h1 : vOpt.getD i 0 ≤ (targetVec K T w).getD i 0 := hle i hi'
    have h2 : (targetVec K T w).getD i 0 ≤ w.length := by
      rw [List.getD_eq_getElem _ _ (htarget_len.symm ▸ hi')]
      simp only [targetVec, List.getElem_map, List.getElem_range]
      exact List.length_filter_le _ _
    rw [List.getD_eq_getElem _ _ hi] at h1
    omega
  obtain ⟨sc₀, cs₀, hget₀, hsc₀_ge⟩ := hinv.complete csOpt hlen hmem hvOpt_le_m
  have hidx_lt : vecIdxD w.length (classCount K) vOpt < (w.length + 1) ^ (classCount K) :=
    vecIdxD_lt w.length (classCount K) hvOpt_len hvOpt_le_m
  have hidx_a :
      vecIdxD w.length (classCount K) vOpt < (allVectors w.length (classCount K)).length :=
    (length_allVectors w.length (classCount K)).symm ▸ hidx_lt
  have hidx_t : vecIdxD w.length (classCount K) vOpt < (dpTable K n w.length).length :=
    hinv.len.symm ▸ hidx_lt
  have hidx_z : vecIdxD w.length (classCount K) vOpt <
      ((allVectors w.length (classCount K)).zip (dpTable K n w.length)).length := by
    simp [List.length_zip, hidx_a, hidx_t]
  have hall_vOpt := getElem?_allVectors w.length (classCount K) hvOpt_len hvOpt_le_m
  have hv_eq : (allVectors w.length (classCount K))[vecIdxD w.length (classCount K) vOpt]'hidx_a =
      vOpt := by
    rw [List.getElem?_eq_getElem hidx_a] at hall_vOpt
    exact Option.some.inj hall_vOpt
  have ht_eq : (dpTable K n w.length)[vecIdxD w.length (classCount K) vOpt]'hidx_t =
      some (sc₀, cs₀) := by
    rw [List.getD_eq_getElem _ _ hidx_t] at hget₀
    exact hget₀
  have hzip_mem : (vOpt, some (sc₀, cs₀)) ∈
      (allVectors w.length (classCount K)).zip (dpTable K n w.length) := by
    have hmem_get := List.getElem_mem hidx_z
    simpa only [List.getElem_zip, hv_eq, ht_eq] using hmem_get
  have hle_zip : vecLeZip vOpt (targetVec K T w) = true :=
    (vecLeZip_iff vOpt (targetVec K T w) (hvOpt_len.trans htarget_len.symm)).2
      fun i hi => hle i (hvOpt_len ▸ hi)
  obtain ⟨sc, cs, hbest, hge⟩ := foldl_bestDP_ge_mem _ none hzip_mem hle_zip
  have hbest' : bestDPConfigs K n T w = some (sc, cs) := hbest
  obtain ⟨h1, h2, h3, h4⟩ := bestDPConfigs_sound hbest'
  exact ⟨sc, cs, hbest', h1, h2, h3, hsc₀_ge.trans hge, h4⟩

end DynamicProgram

section DPPolyTime

private theorem computableInPolyTime_allVectors (d : ℕ) :
    ComputableInPolyTime (fun cap : ℕ => allVectors cap d)
      encUnary (encList (encList encUnary)) := by
  induction d with
  | zero => exact const [[]]
  | succ d ih =>
    unfold allVectors
    apply flatMapWithInput ih
    have hrng : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range (p.1 + 1))
        (encPair encUnary (encList encUnary)) (encList encUnary) :=
      range.comp (unary_add.comp ((fst encUnary (encList encUnary)).prod (const 1)))
    apply mapWithInput hrng
    exact (cons encUnary).comp
      ((snd (encPair encUnary (encList encUnary)) encUnary).prod
        ((fst (encPair encUnary (encList encUnary)) encUnary).snd'))

private theorem computableInPolyTime_vecIdxD (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => vecIdxD p.1 d p.2)
      (encPair encUnary (encList encUnary)) encUnary := by
  induction d with
  | zero => exact const 0
  | succ d ih =>
    have hrec : ComputableInPolyTime
        (fun p : ℕ × List ℕ =>
          if p.2.isEmpty then 0 else vecIdxD p.1 d p.2.tail * (p.1 + 1) + p.2.headD 0)
        (encPair encUnary (encList encUnary)) encUnary := by
      have hemp := (listIsEmpty' encUnary).comp (snd encUnary (encList encUnary))
      have htail := (fst encUnary (encList encUnary)).prod
        ((listTail encUnary).comp (snd encUnary (encList encUnary)))
      have hsub := ih.comp htail
      have hhd := (headD (encA := encUnary) (encL := encList encUnary) 0).comp
        (snd encUnary (encList encUnary))
      have hmul := unary_mul.comp
        (hsub.prod (unary_add.comp ((fst encUnary (encList encUnary)).prod (const 1))))
      exact hemp.ite (const 0) (unary_add.comp (hmul.prod hhd))
    refine hrec.of_enc_eq fun p => congrArg encUnary ?_
    cases hp : p.2 <;> simp [vecIdxD]

private theorem computableInPolyTime_vecLeConst (cfg : List ℕ) :
    ComputableInPolyTime (vecLeConst cfg) (encList encUnary) encBool := by
  induction cfg with
  | nil => exact const true
  | cons c cs ih =>
    have hle : ComputableInPolyTime (fun v : List ℕ => decide (c ≤ v.headD 0))
        (encList encUnary) encBool :=
      unary_le.comp ((const c).prod (headD 0))
    have hcomb := bool_and' hle (ih.comp (listTail encUnary))
    exact hcomb.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_vecSubConst (cfg : List ℕ) :
    ComputableInPolyTime (vecSubConst cfg) (encList encUnary) (encList encUnary) := by
  induction cfg with
  | nil => exact const []
  | cons c cs ih =>
    have hhd : ComputableInPolyTime (fun v : List ℕ => v.headD 0 - c)
        (encList encUnary) encUnary :=
      unary_sub.comp ((headD 0).prod (const c))
    have hcomb := (cons encUnary).comp (hhd.prod (ih.comp (listTail encUnary)))
    exact hcomb.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_pickBetter :
    ComputableInPolyTime (fun p : DPEntry × DPEntry => pickBetter p.1 p.2)
      (encPair encDPEntry encDPEntry) encDPEntry := by
  let encVal := encPair encUnary (encList (encList encUnary))
  let encMid := encPair (encPair encDPEntry encDPEntry) encVal
  have heq : ∀ p : DPEntry × DPEntry, pickBetter p.1 p.2 =
      p.1.elim p.2 fun x₁ =>
        p.2.elim (some x₁) fun x₂ =>
          if decide (x₁.1 < x₂.1) then some x₂ else some x₁ := by
    rintro ⟨e₁, e₂⟩
    cases e₁ with
    | none => rfl
    | some p₁ =>
      rcases p₁ with ⟨s₁, c₁⟩
      cases e₂ with
      | none => rfl
      | some p₂ =>
        rcases p₂ with ⟨s₂, c₂⟩
        simp [pickBetter]
  simp_rw [heq]
  refine optionElimWithInput (fst encDPEntry encDPEntry) (snd encDPEntry encDPEntry) ?_
  refine optionElimWithInput (fst (encPair encDPEntry encDPEntry) encVal).snd'
    ((optionSome encVal).comp (snd (encPair encDPEntry encDPEntry) encVal)) ?_
  have hlt : ComputableInPolyTime
      (fun q : ((DPEntry × DPEntry) × (ℕ × List (List ℕ))) × (ℕ × List (List ℕ)) =>
        decide (q.1.2.1 < q.2.1))
      (encPair encMid encVal) encBool :=
    unary_lt.comp (((fst encMid encVal).snd'.fst').prod ((snd encMid encVal).fst'))
  exact hlt.ite
    ((optionSome encVal).comp (snd encMid encVal))
    ((optionSome encVal).comp ((fst encMid encVal).snd'))

private theorem computableInPolyTime_bestOverConfigs (K : ℕ) (cfgs : List (List ℕ)) :
    ComputableInPolyTime
      (fun p : (ℕ × List DPEntry) × List ℕ => bestOverConfigs K p.1.1 p.1.2 p.2 cfgs)
      (encPair (encPair encUnary (encList encDPEntry)) (encList encUnary)) encDPEntry := by
  let encP := encPair (encPair encUnary (encList encDPEntry)) (encList encUnary)
  let encVal := encPair encUnary (encList (encList encUnary))
  induction cfgs with
  | nil => exact const none
  | cons cfg rest ih =>
    unfold bestOverConfigs
    have hle := (computableInPolyTime_vecLeConst cfg).comp
      (snd (encPair encUnary (encList encDPEntry)) (encList encUnary))
    have hsub := (computableInPolyTime_vecSubConst cfg).comp
      (snd (encPair encUnary (encList encDPEntry)) (encList encUnary))
    have hidx := (computableInPolyTime_vecIdxD (classCount K)).comp
      (((fst (encPair encUnary (encList encDPEntry)) (encList encUnary)).fst').prod hsub)
    have hget := listGetDWithInput
      ((fst (encPair encUnary (encList encDPEntry)) (encList encUnary)).snd') hidx none
    have hopt : ComputableInPolyTime
        (fun p : (ℕ × List DPEntry) × List ℕ =>
          (p.1.2.getD (vecIdxD p.1.1 (classCount K) (vecSubConst cfg p.2)) none).elim none
            fun q => some (q.1 + cfgScore K cfg, cfg :: q.2)) encP encDPEntry := by
      refine optionElimWithInput hget (const none) ?_
      have hsc := unary_add.comp (((snd encP encVal).fst').prod (const (cfgScore K cfg)))
      have hcs := (cons (encList encUnary)).comp ((const cfg).prod ((snd encP encVal).snd'))
      exact (optionSome encVal).comp (hsc.prod hcs)
    have hcand : ComputableInPolyTime
        (fun p : (ℕ × List DPEntry) × List ℕ =>
          if vecLeConst cfg p.2 then
            match p.1.2.getD (vecIdxD p.1.1 (classCount K) (vecSubConst cfg p.2)) none with
            | none => none
            | some (sc, prev) => some (sc + cfgScore K cfg, cfg :: prev)
          else none) encP encDPEntry := by
      refine (hle.ite hopt (const none)).of_enc_eq fun p => congrArg encDPEntry ?_
      dsimp only [Function.comp_def]
      by_cases h : vecLeConst cfg p.2 = true
      · rw [ite_eq_left h, ite_eq_left h]
        cases p.1.2.getD (vecIdxD p.1.1 (classCount K) (vecSubConst cfg p.2)) none <;> rfl
      · rw [ite_eq_right h, ite_eq_right h]
    exact computableInPolyTime_pickBetter.comp (hcand.prod ih)

private theorem computableInPolyTime_dpStep (K : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List DPEntry => dpStep K p.1 p.2)
      (encPair encUnary (encList encDPEntry)) (encList encDPEntry) := by
  unfold dpStep
  exact mapWithInput
    ((computableInPolyTime_allVectors (classCount K)).comp (fst encUnary (encList encDPEntry)))
    (computableInPolyTime_bestOverConfigs K (allConfigs K))

private theorem length_encDPEntry_le {K j : ℕ} {e : DPEntry}
    (h : ∀ sc cs, e = some (sc, cs) →
      cs.length = j ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧ sc = (cs.map (cfgScore K)).sum) :
    (encDPEntry e).length ≤
      2 * (j * (K * K) + 1) + 2 + j * (2 * (classCount K * (2 * K + 1)) + 1) := by
  cases e with
  | none =>
    simp only [encDPEntry, encOption_none, List.length_nil]
    omega
  | some p =>
    rcases p with ⟨sc, cs⟩
    obtain ⟨hlen, hmem, hsc⟩ := h sc cs rfl
    have hsc_le : sc ≤ j * (K * K) := by
      rw [hsc, ← hlen]
      have hsum : ∀ l : List (List ℕ), (l.map (cfgScore K)).sum ≤ l.length * (K * K) := by
        intro l; induction l with
        | nil => simp
        | cons c l ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := cfgScore_le K c
          omega
      exact hsum cs
    have hcfg_enc : ∀ c ∈ cs, (encList encUnary c).length ≤ classCount K * (2 * K + 1) := by
      intro c hc
      obtain ⟨hclen, hcsum⟩ := (mem_boundedVectors_iff (classCount K) K c).1 (hmem c hc)
      have hElem : ∀ x ∈ c, (encUnary x).length ≤ K := fun x hx => by
        simp only [encUnary_apply, List.length_replicate]
        exact (List.le_sum_of_mem hx).trans hcsum
      simpa [hclen] using length_encList_le encUnary c hElem
    have hcs_enc : (encList (encList encUnary) cs).length ≤
        j * (2 * (classCount K * (2 * K + 1)) + 1) := by
      simpa [hlen] using length_encList_le (encList encUnary) cs hcfg_enc
    have hpair : (encPair encUnary (encList (encList encUnary)) (sc, cs)).length ≤
        2 * (j * (K * K)) + 1 + j * (2 * (classCount K * (2 * K + 1)) + 1) := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    simp only [encDPEntry, encOption_some, List.length_cons]
    omega

private theorem dpTable_entry_spec (K j m : ℕ) :
    ∀ e ∈ dpTable K j m, ∀ sc cs, e = some (sc, cs) →
      cs.length = j ∧ (∀ c ∈ cs, c ∈ allConfigs K) ∧ sc = (cs.map (cfgScore K)).sum := by
  have hinv := dpTable_inv K j m
  intro e he sc cs heq
  obtain ⟨idx, hidx_get⟩ := List.mem_iff_getElem?.1 he
  have hidx_lt : idx < (dpTable K j m).length := (List.getElem?_eq_some_iff.1 hidx_get).1
  have hidx_v : idx < (allVectors m (classCount K)).length := by
    rw [length_allVectors, ← hinv.len]; exact hidx_lt
  let v := (allVectors m (classCount K))[idx]
  have hv_mem : v ∈ allVectors m (classCount K) := List.getElem_mem hidx_v
  obtain ⟨hv_len, hv_le⟩ := (mem_allVectors_iff m (classCount K) v).1 hv_mem
  have hget_v := getElem?_allVectors m (classCount K) hv_len hv_le
  have hlt_v : vecIdxD m (classCount K) v < (allVectors m (classCount K)).length := by
    rw [length_allVectors]; exact vecIdxD_lt m (classCount K) hv_len hv_le
  have hidx_eq : vecIdxD m (classCount K) v = idx := by
    have h1 : (allVectors m (classCount K))[vecIdxD m (classCount K) v]'hlt_v = v := by
      rw [List.getElem?_eq_getElem hlt_v] at hget_v
      exact Option.some.inj hget_v
    exact (List.Nodup.getElem_inj_iff (nodup_allVectors m (classCount K))).1 h1
  have hget_tbl : (dpTable K j m).getD (vecIdxD m (classCount K) v) none = some (sc, cs) := by
    rw [hidx_eq, List.getD_eq_getElem?_getD, hidx_get, Option.getD_some, heq]
  obtain ⟨h1, h2, _, h4⟩ := hinv.sound v sc cs hv_len hv_le hget_tbl
  exact ⟨h1, h2, h4⟩

private theorem computableInPolyTime_dpTable (K : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => dpTable K p.1 p.2)
      (encPair encUnary encUnary) (encList encDPEntry) := by
  let C : ℕ := 2 * (K * K) + (2 * (classCount K * (2 * K + 1)) + 1) + 4
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => dpInit (classCount K) p.2)
      (encPair encUnary encUnary) (encList encDPEntry) := by
    unfold dpInit
    apply mapWithInput
      ((computableInPolyTime_allVectors (classCount K)).comp (snd encUnary encUnary))
    have hall : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List ℕ => q.2.all fun x => x == 0)
        (encPair (encPair encUnary encUnary) (encList encUnary)) encBool :=
      allWith (encA := encUnary) (encP := encBool) (par := fun _ => false) (list := Prod.snd)
        (test := fun r => r.2 == 0)
        ((snd encBool encUnary).beq (const 0)) (const false)
        (snd (encPair encUnary encUnary) (encList encUnary))
    exact hall.ite (const (some (0, []))) (const none)
  have hbound : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encUnary p).length)
      (fun p : ℕ × ℕ => (p.2 + 1) ^ (classCount K) * (2 * (C * (p.1 + 1)) + 1)) := by
    refine PolyBounded.of_forall_le (2 * C + 1) (classCount K + 1) fun p => ?_
    set L := (encPair encUnary encUnary p).length
    have hp1 : p.1 ≤ L := by
      simpa only [L, encUnary_apply, List.length_replicate] using
        length_le_encPair_left encUnary encUnary p
    have hp2 : p.2 ≤ L := by
      simpa only [L, encUnary_apply, List.length_replicate] using
        length_le_encPair_right encUnary encUnary p
    have hpow : (p.2 + 1) ^ (classCount K) ≤ (L + 1) ^ (classCount K) :=
      Nat.pow_le_pow_left (by omega) _
    have hlin : 2 * (C * (p.1 + 1)) + 1 ≤ (2 * C + 1) * (L + 1) := by
      have : p.1 + 1 ≤ L + 1 := by omega
      nlinarith
    calc
      (p.2 + 1) ^ (classCount K) * (2 * (C * (p.1 + 1)) + 1)
          ≤ (L + 1) ^ (classCount K) * ((2 * C + 1) * (L + 1)) := Nat.mul_le_mul hpow hlin
      _ = (2 * C + 1) * ((L + 1) ^ (classCount K) * (L + 1)) := by ring
      _ = (2 * C + 1) * (L + 1) ^ (classCount K + 1) := by rw [Nat.pow_succ]
  exact iterateWith (encIn := encPair encUnary encUnary) (encState := encList encDPEntry)
    (encPar := encUnary) (par := Prod.snd) (count := Prod.fst)
    (init := fun p => dpInit (classCount K) p.2) (step := dpStep K)
    (snd encUnary encUnary) (fst encUnary encUnary) hinit (computableInPolyTime_dpStep K) hbound
    fun p i hi => by
      have hlen : (dpTable K i p.2).length = (p.2 + 1) ^ (classCount K) :=
        (dpTable_inv K i p.2).len
      have hElem : ∀ e ∈ dpTable K i p.2, (encDPEntry e).length ≤ C * (p.1 + 1) :=
        fun e he => by
        have h1 := length_encDPEntry_le (dpTable_entry_spec K i p.2 e he)
        have h2 : i * (K * K) ≤ p.1 * (K * K) := Nat.mul_le_mul_right _ hi
        have h3 : i * (2 * (classCount K * (2 * K + 1)) + 1) ≤
            p.1 * (2 * (classCount K * (2 * K + 1)) + 1) := Nat.mul_le_mul_right _ hi
        dsimp only [C]
        nlinarith
      change (encList encDPEntry (dpTable K i p.2)).length ≤ _
      rw [← hlen]
      exact length_encList_le encDPEntry (dpTable K i p.2) hElem

private theorem computableInPolyTime_targetVec (K : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => targetVec K p.1.2 p.2)
      (encPair (encPair encUnary encNat) (encList encNat)) (encList encUnary) := by
  let encIn := encPair (encPair encUnary encNat) (encList encNat)
  unfold targetVec
  apply mapConst (List.range (classCount K))
  intro c _
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => p.2.filter fun wg => itemClass K p.1.2 wg == some c)
      encIn (encList encNat) := by
    apply filterWithInput (snd (encPair encUnary encNat) (encList encNat))
    have hcls := (computableInPolyTime_itemClass K).comp
      (((fst encIn encNat).fst'.snd').prod (snd encIn encNat))
    exact hcls.beq (const (some c))
  exact (length_list encNat).comp hfilt

private theorem computableInPolyTime_vecLeZip :
    ComputableInPolyTime (fun q : List ℕ × List ℕ => vecLeZip q.1 q.2)
      (encPair (encList encUnary) (encList encUnary)) encBool := by
  unfold vecLeZip
  exact allWith (encA := encPair encUnary encUnary) (encP := encBool)
    (par := fun _ : List ℕ × List ℕ => false)
    (list := fun q : List ℕ × List ℕ => q.1.zip q.2)
    (test := fun r : Bool × (ℕ × ℕ) => decide (r.2.1 ≤ r.2.2))
    (unary_le.comp (((snd encBool (encPair encUnary encUnary)).fst').prod
      ((snd encBool (encPair encUnary encUnary)).snd')))
    (const false) (zip encUnary encUnary)

private theorem computableInPolyTime_bestDPStep :
    ComputableInPolyTime
      (fun q : (List ℕ × DPEntry) × (List ℕ × DPEntry) =>
        if vecLeZip q.2.1 q.1.1 then pickBetter q.1.2 q.2.2 else q.1.2)
      (encPair (encPair (encList encUnary) encDPEntry)
        (encPair (encList encUnary) encDPEntry)) encDPEntry := by
  let encS := encPair (encList encUnary) encDPEntry
  have hcond := computableInPolyTime_vecLeZip.comp
    (((snd encS encS).fst').prod ((fst encS encS).fst'))
  have hpb := computableInPolyTime_pickBetter.comp
    (((fst encS encS).snd').prod ((snd encS encS).snd'))
  exact hcond.ite hpb ((fst encS encS).snd')

private theorem bestDP_fold_mem_or_none {target : List ℕ} {tbl : List DPEntry}
    (l : List (List ℕ × DPEntry)) (acc : DPEntry)
    (hl : ∀ q ∈ l, q.2 ∈ tbl) (hacc : acc = none ∨ acc ∈ tbl) :
    let r := l.foldl (fun a q => if vecLeZip q.1 target then pickBetter a q.2 else a) acc
    r = none ∨ r ∈ tbl := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons q l ih =>
    simp only [List.foldl_cons]
    refine ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
    split_ifs
    · cases hpb : pickBetter acc q.2 with
      | none => exact Or.inl rfl
      | some s =>
        rcases pickBetter_cases acc q.2 hpb with ha | hq
        · rcases hacc with hnone | hm
          · rw [hnone] at ha; cases ha
          · exact Or.inr (ha ▸ hm)
        · exact Or.inr (hq ▸ hl q (List.mem_cons_self ..))
    · exact hacc

private theorem bestDP_size_bound (K : ℕ) (p : (ℕ × ℕ) × List ℕ) (i : ℕ) :
    (encDPEntry
      ((((allVectors p.2.length (classCount K)).zip
          (dpTable K p.1.1 p.2.length)).take i).foldl
        (fun acc q => if vecLeZip q.1 (targetVec K p.1.2 p.2) then pickBetter acc q.2 else acc)
        none)).length ≤
      (2 * (K * K) + (2 * (classCount K * (2 * K + 1)) + 1) + 4) * (p.1.1 + 1) := by
  have hreach := bestDP_fold_mem_or_none (target := targetVec K p.1.2 p.2)
    (tbl := dpTable K p.1.1 p.2.length)
    (((allVectors p.2.length (classCount K)).zip (dpTable K p.1.1 p.2.length)).take i) none
    (fun q hq => (List.of_mem_zip (List.mem_of_mem_take hq)).2) (Or.inl rfl)
  rcases hreach with hnone | hmem
  · rw [hnone]
    simp only [encDPEntry, encOption_none, List.length_nil]
    exact Nat.zero_le _
  · have h1 := length_encDPEntry_le (dpTable_entry_spec K p.1.1 p.2.length _ hmem)
    set A := 2 * (K * K)
    set B := 2 * (classCount K * (2 * K + 1)) + 1
    calc
      _ ≤ 2 * (p.1.1 * (K * K) + 1) + 2 + p.1.1 * B := h1
      _ ≤ (A + B + 4) * (p.1.1 + 1) := by dsimp only [A]; nlinarith

/-- **Polynomial-time certificate for `bestDPConfigs K`** (for every fixed rounding parameter `K`),
taking `(n, T, w)` with unary `n` and binary `T, w`. -/
theorem computableInPolyTime_bestDPConfigs (K : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => bestDPConfigs K p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) (encList encNat)) encDPEntry := by
  let encIn := encPair (encPair encUnary encNat) (encList encNat)
  let C : ℕ := 2 * (K * K) + (2 * (classCount K * (2 * K + 1)) + 1) + 4
  have htbl : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => dpTable K p.1.1 p.2.length) encIn (encList encDPEntry) :=
    (computableInPolyTime_dpTable K).comp
      (((fst (encPair encUnary encNat) (encList encNat)).fst').prod
        ((length_list encNat).comp (snd (encPair encUnary encNat) (encList encNat))))
  have hvecs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => allVectors p.2.length (classCount K))
      encIn (encList (encList encUnary)) :=
    (computableInPolyTime_allVectors (classCount K)).comp
      ((length_list encNat).comp (snd (encPair encUnary encNat) (encList encNat)))
  have hpairs : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ =>
        (allVectors p.2.length (classCount K)).zip (dpTable K p.1.1 p.2.length))
      encIn (encList (encPair (encList encUnary) encDPEntry)) :=
    (zip (encList encUnary) encDPEntry).comp (hvecs.prod htbl)
  have hB : PolyBounded (fun p : (ℕ × ℕ) × List ℕ => (encIn p).length)
      (fun p : (ℕ × ℕ) × List ℕ => C * (p.1.1 + 1)) := by
    refine PolyBounded.of_forall_le C 1 fun p => ?_
    have hn : p.1.1 ≤ (encIn p).length := by
      calc
        p.1.1 = (encUnary p.1.1).length := by simp [encUnary_apply]
        _ ≤ (encPair encUnary encNat p.1).length := length_le_encPair_left encUnary encNat p.1
        _ ≤ (encIn p).length := length_le_encPair_left _ _ p
    rw [Nat.pow_one]
    exact Nat.mul_le_mul_left C (Nat.add_le_add_right hn 1)
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ =>
        ((allVectors p.2.length (classCount K)).zip (dpTable K p.1.1 p.2.length)).foldl
          (fun acc q =>
            if vecLeZip q.1 (targetVec K p.1.2 p.2) then pickBetter acc q.2 else acc)
          none)
      encIn encDPEntry :=
    foldlWith (encP := encList encUnary) (encA := encPair (encList encUnary) encDPEntry)
      (encL := encList (encPair (encList encUnary) encDPEntry)) (encB := encDPEntry)
      (par := fun p : (ℕ × ℕ) × List ℕ => targetVec K p.1.2 p.2)
      (list := fun p : (ℕ × ℕ) × List ℕ =>
        (allVectors p.2.length (classCount K)).zip (dpTable K p.1.1 p.2.length))
      (init := fun _ : (ℕ × ℕ) × List ℕ => none)
      (step := fun target acc q => if vecLeZip q.1 target then pickBetter acc q.2 else acc)
      (computableInPolyTime_targetVec K) hpairs (const none) computableInPolyTime_bestDPStep
      hB (fun p i _ => bestDP_size_bound K p i)
  exact hfold

end DPPolyTime

end Papers.arxiv_2409_01963
