module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2407_00237.Defs
public import Papers.arxiv_2407_00237.SearchToDecision

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Appendix A.2: $\mathsf{MSO}_2$ Characterization of Even Paths and `3-DPTP`

Faithful formalization of the $\mathsf{MSO}_2$ formulas from Appendix A.2 (`main.tex:1666-1728`)
of `arXiv:2407.00237` characterizing even/odd simple directed paths, `2-DPTP`, and `3-DPTP`,
together with the single-path ordered-visit characterization of `HasThreeDPTP` used by the
bounded-treewidth dynamic program in `BoundedTreewidthDPTP.lean`.

## Main definitions

* `Papers.arxiv_2407_00237.msoDisj`, `Papers.arxiv_2407_00237.msoPart`,
  `Papers.arxiv_2407_00237.msoEdgeVerts`, `Papers.arxiv_2407_00237.msoPartEdges`.
* `Papers.arxiv_2407_00237.msoParityPath`, `Papers.arxiv_2407_00237.msoEvenPath`,
  `Papers.arxiv_2407_00237.msoOddPath`, `Papers.arxiv_2407_00237.msoTwoDPTP`,
  `Papers.arxiv_2407_00237.msoTwoDPTPLinked`, `Papers.arxiv_2407_00237.msoThreeDPTP`.

## Main results

* `Papers.arxiv_2407_00237.msoParityPath_iff`
* `Papers.arxiv_2407_00237.msoEvenPath_iff`, `Papers.arxiv_2407_00237.msoOddPath_iff`
* `Papers.arxiv_2407_00237.msoTwoDPTP_iff`, `Papers.arxiv_2407_00237.msoTwoDPTPLinked_iff`
* `Papers.arxiv_2407_00237.msoThreeDPTP_iff`
* `Papers.arxiv_2407_00237.hasThreeDPTP_iff_ordered_dipath`
-/

public section

namespace Papers.arxiv_2407_00237

section MSO2

variable {V : Type*}

/-- $\mathsf{MSO}_2$ disjointness formula $\phi_{\mathrm{disj}}(P_1, P_2)$
(`main.tex:1666-1671`). -/
@[expose] def msoDisj (P₁ P₂ : Set V) : Prop :=
  ∀ v : V, v ∈ P₁ → v ∉ P₂

/-- $\mathsf{MSO}_2$ vertex-partition formula $\phi_{\mathrm{part}}(P, A, B)$
(`main.tex:1672-1676`). -/
@[expose] def msoPart (P A B : Set V) : Prop :=
  (∀ v : V, v ∈ P ↔ v ∈ A ∨ v ∈ B) ∧ msoDisj A B

/-- Set of endpoints $V(M)$ of a directed edge set $M \subseteq V \times V$
(`main.tex:1664-1665`). -/
@[expose] def msoEdgeVerts (M : Set (V × V)) : Set V :=
  {x | ∃ y : V, (x, y) ∈ M ∨ (y, x) ∈ M}

/-- $\mathsf{MSO}_2$ endpoint-partition formula $\phi_{\mathrm{part}}(M, A, B)$
(`main.tex:1678-1679`). -/
@[expose] def msoPartEdges (M : Set (V × V)) (A B : Set V) : Prop :=
  msoPart (msoEdgeVerts M) A B

/-- $\mathsf{MSO}_2$ formula asserting that the subgraph induced on vertex set `P` contains a
simple directed path from `s` to `t` of parity `p` (`main.tex:1681-1716`). For `s ≠ t` this is
the exact edge-set bipartition formula from `main.tex:1688-1714` (following the prose degree
condition at `main.tex:1690-1692`, which fixes the display typo `\exists !u` at `main.tex:1710`);
for `s = t` and `p = 0`, the trivial length-0 path `[s]` is witnessed by `s ∈ P`. -/
@[expose] def msoParityPath (G : Digraph V) (s t : V) (p : ZMod 2) (P : Set V) : Prop :=
  (s = t ∧ s ∈ P ∧ p = 0) ∨
  ∃ M : Set (V × V),
    (∀ u v, (u, v) ∈ M → G.Adj u v) ∧
    msoEdgeVerts M ⊆ P ∧
    ∃ A B : Set V,
      msoPartEdges M A B ∧
      (∀ u v, (u, v) ∈ M → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
      s ∈ A ∧ (if p = 0 then t ∈ A else t ∈ B) ∧
      (∃! v, (s, v) ∈ M) ∧ (∀ v, (v, s) ∉ M) ∧
      (∃! v, (v, t) ∈ M) ∧ (∀ v, (t, v) ∉ M) ∧
      (∀ u ∈ msoEdgeVerts M, u ≠ s → u ≠ t → (∃! v, (u, v) ∈ M) ∧ (∃! v, (v, u) ∈ M))

/-- $\mathsf{MSO}_2$ even-path formula $\phi_{\mathrm{even}}(P)$ (`main.tex:1681-1714`). -/
@[expose] def msoEvenPath (G : Digraph V) (s t : V) (P : Set V) : Prop :=
  msoParityPath G s t 0 P

/-- $\mathsf{MSO}_2$ odd-path formula $\phi_{\mathrm{odd}}(P)$ (`main.tex:1715-1716`). -/
@[expose] def msoOddPath (G : Digraph V) (s t : V) (P : Set V) : Prop :=
  msoParityPath G s t 1 P

/-- $\mathsf{MSO}_2$ formula $\phi_{\mathrm{dpp\text{-}even}}$ for two strictly vertex-disjoint
paths `s₁ → t₁` and `s₂ → t₂` of total parity `p` (`main.tex:1717-1726`). -/
@[expose] def msoTwoDPTP (G : Digraph V) (s₁ t₁ s₂ t₂ : V) (p : ZMod 2) : Prop :=
  ∃ P₁ P₂ : Set V, msoDisj P₁ P₂ ∧
    ((msoEvenPath G s₁ t₁ P₁ ∧ msoParityPath G s₂ t₂ p P₂) ∨
     (msoOddPath G s₁ t₁ P₁ ∧ msoParityPath G s₂ t₂ (p + 1) P₂))

/-- $\mathsf{MSO}_2$ formula for the chained `2-DPTP` predicate (`HasTwoDPTP G v₂ v₃ v₄ p`,
sharing only `v₃`). -/
@[expose] def msoTwoDPTPLinked (G : Digraph V) (v₂ v₃ v₄ : V) (p : ZMod 2) : Prop :=
  ∃ P₂ P₃ : Set V, (∀ x, x ∈ P₂ → x ∈ P₃ → x = v₃) ∧
    ∃ p₂ p₃ : ZMod 2, p₂ + p₃ = p ∧
      msoParityPath G v₂ v₃ p₂ P₂ ∧ msoParityPath G v₃ v₄ p₃ P₃

/-- $\mathsf{MSO}_2$ formula for `3-DPTP` (`HasThreeDPTP G v₁ v₂ v₃ v₄ p`, `main.tex:1726-1727`):
three vertex subsets `P₁, P₂, P₃` intersecting only at `v₂` (`P₁ ∩ P₂`) and `v₃` (`P₂ ∩ P₃`), with
`P₁` and `P₃` disjoint, carrying paths `v₁ → v₂`, `v₂ → v₃`, `v₃ → v₄` of total parity `p`. -/
@[expose] def msoThreeDPTP (G : Digraph V) (v₁ v₂ v₃ v₄ : V) (p : ZMod 2) : Prop :=
  ∃ P₁ P₂ P₃ : Set V,
    (∀ x, x ∈ P₁ → x ∈ P₂ → x = v₂) ∧
    (∀ x, x ∈ P₂ → x ∈ P₃ → x = v₃) ∧
    msoDisj P₁ P₃ ∧
    ∃ p₁ p₂ p₃ : ZMod 2, p₁ + p₂ + p₃ = p ∧
      msoParityPath G v₁ v₂ p₁ P₁ ∧
      msoParityPath G v₂ v₃ p₂ P₂ ∧
      msoParityPath G v₃ v₄ p₃ P₃

private lemma zmod2_eq_zero_or_one (p : ZMod 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma even_iff_zmod2_eq_zero (k : ℕ) : Even k ↔ (k : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma odd_iff_zmod2_eq_one (k : ℕ) : Odd k ↔ (k : ZMod 2) = 1 := by
  constructor
  · rintro ⟨m, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · intro h
    rcases Nat.even_or_odd k with he | ho
    · have h0 : (k : ZMod 2) = 0 := (even_iff_zmod2_eq_zero k).mp he
      rw [h0] at h
      exact absurd h (by decide)
    · exact ho

/-- Soundness and completeness of the $\mathsf{MSO}_2$ parity-path formula (`main.tex:1681-1716`)
on any finite digraph. -/
theorem msoParityPath_iff [Finite V] (G : Digraph V) (s t : V) (p : ZMod 2) (P : Set V) :
    msoParityPath G s t p P ↔
      ∃ Q : List V, G.IsDipath s t Q ∧ (∀ x ∈ Q, x ∈ P) ∧ pathParity Q = p := by
  classical
  constructor
  · rintro (⟨rfl, hsP, rfl⟩ | ⟨M, hMG, hMP, A, B, ⟨hABcov, hABdisj⟩, hMbip, hsA, htAB,
      hs_out, hs_in, ht_in, ht_out, hint⟩)
    · refine ⟨[s], isDipath_singleton G s, fun x hx ↦ ?_, by simp [pathParity_singleton]⟩
      simp only [List.mem_singleton] at hx
      exact hx ▸ hsP
    · have hst : s ≠ t := by
        intro h; subst h
        obtain ⟨v, hsv, _⟩ := hs_out
        exact ht_out v hsv
      -- Define the deterministic next-vertex function along `M`.
      let step : V → V := fun u ↦
        if h : ∃ v, (u, v) ∈ M then h.choose else u
      let walkStep : V → V := fun u ↦ if u = t then t else step u
      let walk : ℕ → V := fun k ↦ Nat.rec s (fun _ u ↦ walkStep u) k
      have hwalk0 : walk 0 = s := rfl
      have hwalk_succ : ∀ k : ℕ, walk (k + 1) = walkStep (walk k) := fun _ ↦ rfl
      -- Invariant while `t` has not been reached strictly before step `k`.
      have hinv : ∀ k, (∀ j < k, walk j ≠ t) →
          walk k ∈ msoEdgeVerts M ∧
          (∀ j < k, (walk j, walk (j + 1)) ∈ M) ∧
          (Even k → walk k ∈ A) ∧ (Odd k → walk k ∈ B) := by
        intro k
        induction k with
        | zero =>
          intro _
          obtain ⟨v, hsv, _⟩ := hs_out
          refine ⟨⟨v, Or.inl hsv⟩, fun j hj ↦ by omega, fun _ ↦ hsA, fun ho ↦ ?_⟩
          exact absurd ho (by simp)
        | succ k ih =>
          intro hnt
          have hnt' : ∀ j < k, walk j ≠ t := fun j hj ↦ hnt j (Nat.lt_succ_of_lt hj)
          have hkt : walk k ≠ t := hnt k (Nat.lt_succ_self k)
          obtain ⟨hkM, hkE, hkA, hkB⟩ := ih hnt'
          have hex : ∃ v, (walk k, v) ∈ M := by
            rcases Classical.em (walk k = s) with hks | hks
            · rw [hks]; obtain ⟨v, hsv, _⟩ := hs_out; exact ⟨v, hsv⟩
            · obtain ⟨⟨v, huv, _⟩, _⟩ := hint (walk k) hkM hks hkt
              exact ⟨v, huv⟩
          have hedge : (walk k, walk (k + 1)) ∈ M := by
            simp only [hwalk_succ, walkStep, eq_false hkt, ↓reduceIte, step, hex, ↓reduceDIte]
            exact hex.choose_spec
          refine ⟨⟨walk k, Or.inr hedge⟩, ?_, ?_, ?_⟩
          · intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hkE j hlt
            · exact hedge
          · intro he
            have ho : Odd k := by rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            have hB : walk k ∈ B := hkB ho
            rcases hMbip _ _ hedge with ⟨hA, _⟩ | ⟨_, hA'⟩
            · exact absurd hB (hABdisj _ hA)
            · exact hA'
          · intro ho
            have he : Even k := by rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩
            have hA : walk k ∈ A := hkA he
            rcases hMbip _ _ hedge with ⟨_, hB'⟩ | ⟨hB, _⟩
            · exact hB'
            · exact absurd hB (hABdisj _ hA)
      -- Injectivity of `walk` up to the first hit of `t`.
      have hinj : ∀ k, (∀ j < k, walk j ≠ t) →
          ∀ i j, i ≤ k → j ≤ k → walk i = walk j → i = j := by
        intro k hnt
        have hstep_inj : ∀ a b, a < k → b < k → walk (a + 1) = walk (b + 1) → walk a = walk b := by
          intro a b ha hb heq
          have hae := (hinv k hnt).2.1 a ha
          have hbe := (hinv k hnt).2.1 b hb
          rw [heq] at hae
          by_cases h1 : walk (b + 1) = s
          · exact absurd (h1 ▸ hbe) (hs_in _)
          · by_cases h2 : walk (b + 1) = t
            · rw [h2] at hae hbe
              obtain ⟨_, _, huniq⟩ := ht_in
              exact (huniq _ hae).trans (huniq _ hbe).symm
            · have hm : walk (b + 1) ∈ msoEdgeVerts M := ⟨walk b, Or.inr hbe⟩
              obtain ⟨_, _, _, huniq⟩ := hint (walk (b + 1)) hm h1 h2
              exact (huniq _ hae).trans (huniq _ hbe).symm
        -- Prove by induction on `i + j` (well-founded descent).
        intro i j
        have hwf : ∀ m i j, i + j = m → i ≤ k → j ≤ k → walk i = walk j → i = j := by
          intro m
          induction m using Nat.strongRecOn with
          | ind m ih =>
            intro i j hm hi hj heq
            rcases i with _ | i
            · rcases j with _ | j
              · rfl
              · exfalso
                have hjE := (hinv k hnt).2.1 j (by omega)
                rw [← heq, hwalk0] at hjE
                exact hs_in (walk j) hjE
            · rcases j with _ | j
              · exfalso
                have hiE := (hinv k hnt).2.1 i (by omega)
                rw [heq, hwalk0] at hiE
                exact hs_in (walk i) hiE
              · have hprev := hstep_inj i j (by omega) (by omega) heq
                have hlt : i + j < m := by omega
                exact congrArg Nat.succ (ih (i + j) hlt i j rfl (by omega) (by omega) hprev)
        exact hwf (i + j) i j rfl
      -- By finiteness of `V`, `walk` must reach `t`.
      have hreach : ∃ k, walk k = t := by
        refine Classical.byContradiction fun hno ↦ ?_
        have hno' : ∀ k, walk k ≠ t := fun k hk ↦ hno ⟨k, hk⟩
        have hall_inj : Function.Injective walk := by
          intro i j heq
          exact hinj (max i j) (fun r _ ↦ hno' r) i j (le_max_left i j) (le_max_right i j) heq
        exact @not_finite ℕ _ (Finite.of_injective walk hall_inj)
      let k := @Nat.find (fun n ↦ walk n = t) (fun _ ↦ Classical.propDecidable _) hreach
      have hkt : walk k = t :=
        @Nat.find_spec (fun n ↦ walk n = t) (fun _ ↦ Classical.propDecidable _) hreach
      have hnt : ∀ j < k, walk j ≠ t := fun j hj ↦
        @Nat.find_min (fun n ↦ walk n = t) (fun _ ↦ Classical.propDecidable _) hreach j hj
      obtain ⟨_, hkE, hkA, hkB⟩ := hinv k hnt
      let Q : List V := (List.range (k + 1)).map walk
      have hQnd : Q.Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj heq
        rw [List.mem_range] at hi hj
        exact hinj k hnt i j (by omega) (by omega) heq
      have hQhead : Q.head? = some s := by
        have : k + 1 = 1 + k := by omega
        simp [Q, List.range_succ_eq_map, hwalk0]
      have hQlast : Q.getLast? = some t := by
        simp [Q, List.range_succ, hkt]
      have hQchain : Q.IsChain G.Adj := by
        have haux : ∀ m, m ≤ k → ((List.range (m + 1)).map walk).IsChain G.Adj := by
          intro m
          induction m with
          | zero => intro _; simp [List.range_succ]
          | succ m ihm =>
            intro hm
            rw [List.range_succ, List.map_append, List.map_singleton]
            have h1 := ihm (by omega)
            have hne : (List.range (m + 1)).map walk ≠ [] := by simp
            rw [List.isChain_append]
            refine ⟨h1, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
            have hx' : x = walk m := by
              rw [List.range_succ, List.map_append, List.map_singleton,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
              exact (Option.some.inj (by simpa using hx)).symm
            have hy' : y = walk (m + 1) := (Option.some.inj (by simpa using hy)).symm
            rw [hx', hy']
            exact hMG _ _ (hkE m (by omega))
        exact haux k le_rfl
      have hQP : ∀ x ∈ Q, x ∈ P := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hj
        exact hMP (hinv j (fun r hr ↦ hnt r (by omega))).1
      have hQpar : pathParity Q = p := by
        have hlen : pathParity Q = (k : ZMod 2) := by
          simp [pathParity_eq_length, Q]
        rw [hlen]
        rcases zmod2_eq_zero_or_one p with rfl | rfl
        · simp only [↓reduceIte] at htAB
          rcases Nat.even_or_odd k with he | ho
          · exact (even_iff_zmod2_eq_zero k).mp he
          · exfalso
            have htB : t ∈ B := hkt ▸ hkB ho
            exact hABdisj t htAB htB
        · have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
          simp only [h10, ↓reduceIte] at htAB
          rcases Nat.even_or_odd k with he | ho
          · exfalso
            have htA : t ∈ A := hkt ▸ hkA he
            exact hABdisj t htA htAB
          · exact (odd_iff_zmod2_eq_one k).mp ho
      exact ⟨Q, ⟨hQnd, hQhead, hQlast, hQchain⟩, hQP, hQpar⟩
  · -- Completeness: extract `(M, A, B)` from any simple dipath `Q : s → t` inside `P`.
    rintro ⟨Q, hQ, hQP, hQpar⟩
    by_cases hst : s = t
    · subst hst
      have hQ1 : Q = [s] := by
        rcases Q with _ | ⟨a, _ | ⟨b, bs⟩⟩
        · exact absurd rfl (isDipath_ne_nil hQ)
        · have ha : a = s := Option.some.inj hQ.2.1; subst ha; rfl
        · exfalso
          have ha : a = s := Option.some.inj hQ.2.1; subst ha
          exact (List.nodup_cons.mp hQ.1).1 (List.mem_of_getLast? (by simpa using hQ.2.2.1))
      subst hQ1
      exact Or.inl ⟨rfl, hQP s List.mem_cons_self,
        by simpa [pathParity_eq_length] using hQpar.symm⟩
    · right
      have hQlen : 2 ≤ Q.length := by
        rcases Q with _ | ⟨a, _ | ⟨b, bs⟩⟩
        · exact absurd rfl (isDipath_ne_nil hQ)
        · have ha := Option.some.inj hQ.2.1
          have hl := Option.some.inj hQ.2.2.1
          exact absurd (ha.symm.trans hl) hst
        · simp
      let M : Set (V × V) :=
        {e | ∃ (i : ℕ) (hi : i + 1 < Q.length), Q[i] = e.1 ∧ Q[i + 1] = e.2}
      let A : Set V := {x | ∃ (i : ℕ) (hi : i < Q.length), Even i ∧ Q[i] = x}
      let B : Set V := {x | ∃ (i : ℕ) (hi : i < Q.length), Odd i ∧ Q[i] = x}
      have hnd_get : ∀ {i j : ℕ} (hi : i < Q.length) (hj : j < Q.length),
          Q[i] = Q[j] → i = j := by
        intro i j hi hj heq
        exact congrArg Fin.val (List.nodup_iff_injective_get.mp hQ.1
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
      have hQ0 : Q[0]'(by omega) = s := by
        have h := hQ.2.1
        rw [List.head?_eq_getElem?] at h
        rw [List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have hQend : Q[Q.length - 1]'(by omega) = t := by
        have h := hQ.2.2.1
        rw [List.getLast?_eq_getElem?] at h
        rw [List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have hVMeq : ∀ x, x ∈ msoEdgeVerts M ↔ x ∈ Q := by
        intro x
        constructor
        · rintro ⟨y, ⟨i, hi, h1, _⟩ | ⟨i, hi, _, h2⟩⟩
          · dsimp only at h1; exact h1 ▸ List.getElem_mem (by omega)
          · dsimp only at h2; exact h2 ▸ List.getElem_mem hi
        · intro hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          by_cases hlt : i + 1 < Q.length
          · exact ⟨Q[i + 1], Or.inl ⟨i, hlt, rfl, rfl⟩⟩
          · have hipos : 0 < i := by omega
            refine ⟨Q[i - 1], Or.inr ⟨i - 1, by omega, rfl, ?_⟩⟩
            have hsub : i - 1 + 1 = i := by omega
            simp [hsub]
      refine ⟨M, ?_, fun x hx ↦ hQP x ((hVMeq x).mp hx), A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩
      · rintro u v ⟨i, hi, rfl, rfl⟩
        exact List.isChain_iff_getElem.mp hQ.2.2.2 i hi
      · refine ⟨fun v ↦ ?_, fun v hvA hvB ↦ ?_⟩
        · rw [hVMeq]
          constructor
          · intro hv
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
            rcases Nat.even_or_odd i with he | ho
            · exact Or.inl ⟨i, hi, he, rfl⟩
            · exact Or.inr ⟨i, hi, ho, rfl⟩
          · rintro (⟨i, hi, _, rfl⟩ | ⟨i, hi, _, rfl⟩) <;> exact List.getElem_mem hi
        · obtain ⟨i, hi, he, rfl⟩ := hvA
          obtain ⟨j, hj, ho, hji⟩ := hvB
          have hij : i = j := hnd_get hi hj hji.symm
          subst hij
          exact (Nat.not_odd_iff_even.mpr he) ho
      · rintro u v ⟨i, hi, rfl, rfl⟩
        rcases Nat.even_or_odd i with he | ho
        · exact Or.inl ⟨⟨i, by omega, he, rfl⟩, ⟨i + 1, hi, he.add_one, rfl⟩⟩
        · exact Or.inr ⟨⟨i, by omega, ho, rfl⟩, ⟨i + 1, hi, ho.add_one, rfl⟩⟩
      · exact ⟨0, by omega, ⟨0, rfl⟩, hQ0⟩
      · rcases zmod2_eq_zero_or_one p with rfl | rfl
        · simp only [↓reduceIte]
          exact ⟨Q.length - 1, by omega, (even_iff_zmod2_eq_zero _).mpr hQpar, hQend⟩
        · have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
          simp only [h10, ↓reduceIte]
          exact ⟨Q.length - 1, by omega, (odd_iff_zmod2_eq_one _).mpr hQpar, hQend⟩
      · refine ⟨Q[1]'(by omega), ⟨0, by omega, hQ0, rfl⟩, ?_⟩
        rintro v ⟨i, hi, h1, rfl⟩
        have hi0 : i = 0 := hnd_get (by omega) (by omega) (h1.trans hQ0.symm)
        subst hi0; rfl
      · rintro v ⟨i, hi, _, h2⟩
        have hi0 : i + 1 = 0 := hnd_get hi (by omega) (h2.trans hQ0.symm)
        omega
      · refine ⟨Q[Q.length - 2]'(by omega), ⟨Q.length - 2, by omega, rfl, ?_⟩, ?_⟩
        · have hsub : Q.length - 2 + 1 = Q.length - 1 := by omega
          simpa [hsub] using hQend
        · rintro v ⟨i, hi, rfl, h2⟩
          have hi1 : i + 1 = Q.length - 1 := hnd_get hi (by omega) (h2.trans hQend.symm)
          have hieq : i = Q.length - 2 := by omega
          subst hieq; rfl
      · rintro v ⟨i, hi, h1, _⟩
        have hi1 : i = Q.length - 1 := hnd_get (by omega) (by omega) (h1.trans hQend.symm)
        omega
      · intro u huM hus hut
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hVMeq u).mp huM)
        have hi_ne0 : i ≠ 0 := fun h ↦ hus (by subst h; exact hQ0)
        have hi_nelast : i ≠ Q.length - 1 := fun h ↦ hut (by subst h; exact hQend)
        constructor
        · refine ⟨Q[i + 1]'(by omega), ⟨i, by omega, rfl, rfl⟩, ?_⟩
          rintro v ⟨j, hj, h1, rfl⟩
          have hji : j = i := hnd_get (by omega) hi h1
          subst hji; rfl
        · refine ⟨Q[i - 1]'(by omega), ⟨i - 1, by omega, rfl, ?_⟩, ?_⟩
          · have hsub : i - 1 + 1 = i := by omega
            simp [hsub]
          · rintro v ⟨j, hj, rfl, h2⟩
            have hji : j + 1 = i := hnd_get hj hi h2
            have hjeq : j = i - 1 := by omega
            subst hjeq; rfl

/-- Exact $\mathsf{MSO}_2$ characterization of even simple directed paths in an induced vertex set
(`main.tex:1681-1714`). -/
theorem msoEvenPath_iff [Finite V] (G : Digraph V) (s t : V) (P : Set V) :
    msoEvenPath G s t P ↔
      ∃ Q : List V, G.IsDipath s t Q ∧ (∀ x ∈ Q, x ∈ P) ∧ pathParity Q = 0 :=
  msoParityPath_iff G s t 0 P

/-- Exact $\mathsf{MSO}_2$ characterization of odd simple directed paths in an induced vertex set
(`main.tex:1715-1716`). -/
theorem msoOddPath_iff [Finite V] (G : Digraph V) (s t : V) (P : Set V) :
    msoOddPath G s t P ↔
      ∃ Q : List V, G.IsDipath s t Q ∧ (∀ x ∈ Q, x ∈ P) ∧ pathParity Q = 1 :=
  msoParityPath_iff G s t 1 P

/-- Exact $\mathsf{MSO}_2$ characterization of two strictly vertex-disjoint directed paths of
given total parity (`main.tex:1717-1726`). -/
theorem msoTwoDPTP_iff [Finite V] (G : Digraph V) (s₁ t₁ s₂ t₂ : V) (p : ZMod 2) :
    msoTwoDPTP G s₁ t₁ s₂ t₂ p ↔
      ∃ Q₁ Q₂ : List V, G.IsDipath s₁ t₁ Q₁ ∧ G.IsDipath s₂ t₂ Q₂ ∧
        (∀ x, x ∈ Q₁ → x ∈ Q₂ → False) ∧ pathParity Q₁ + pathParity Q₂ = p := by
  constructor
  · rintro ⟨P₁, P₂, hdisj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨Q₁, hQ₁, hQ₁P, hp1⟩ := (msoEvenPath_iff G s₁ t₁ P₁).mp h1
      obtain ⟨Q₂, hQ₂, hQ₂P, hp2⟩ := (msoParityPath_iff G s₂ t₂ p P₂).mp h2
      refine ⟨Q₁, Q₂, hQ₁, hQ₂, fun x h1' h2' ↦ hdisj x (hQ₁P x h1') (hQ₂P x h2'), ?_⟩
      rw [hp1, hp2, zero_add]
    · obtain ⟨Q₁, hQ₁, hQ₁P, hp1⟩ := (msoOddPath_iff G s₁ t₁ P₁).mp h1
      obtain ⟨Q₂, hQ₂, hQ₂P, hp2⟩ := (msoParityPath_iff G s₂ t₂ (p + 1) P₂).mp h2
      refine ⟨Q₁, Q₂, hQ₁, hQ₂, fun x h1' h2' ↦ hdisj x (hQ₁P x h1') (hQ₂P x h2'), ?_⟩
      rw [hp1, hp2]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc (1 : ZMod 2) + (p + 1) = p + (1 + 1) := by ring
        _ = p := by rw [h11, add_zero]
  · rintro ⟨Q₁, Q₂, hQ₁, hQ₂, hdisj, hpar⟩
    refine ⟨{x | x ∈ Q₁}, {x | x ∈ Q₂}, fun v hv1 hv2 ↦ hdisj v hv1 hv2, ?_⟩
    rcases zmod2_eq_zero_or_one (pathParity Q₁) with hp1 | hp1
    · left
      have hp2 : pathParity Q₂ = p := by rw [hp1, zero_add] at hpar; exact hpar
      exact ⟨(msoEvenPath_iff G s₁ t₁ _).mpr ⟨Q₁, hQ₁, fun _ h ↦ h, hp1⟩,
        (msoParityPath_iff G s₂ t₂ p _).mpr ⟨Q₂, hQ₂, fun _ h ↦ h, hp2⟩⟩
    · right
      have hp2 : pathParity Q₂ = p + 1 := by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [hp1] at hpar
        calc pathParity Q₂ = (1 + pathParity Q₂) + 1 := by
              calc pathParity Q₂ = pathParity Q₂ + 0 := (add_zero _).symm
                _ = pathParity Q₂ + (1 + 1) := by rw [h11]
                _ = (1 + pathParity Q₂) + 1 := by ring
          _ = p + 1 := by rw [hpar]
      exact ⟨(msoOddPath_iff G s₁ t₁ _).mpr ⟨Q₁, hQ₁, fun _ h ↦ h, hp1⟩,
        (msoParityPath_iff G s₂ t₂ (p + 1) _).mpr ⟨Q₂, hQ₂, fun _ h ↦ h, hp2⟩⟩

/-- Exact $\mathsf{MSO}_2$ characterization of `HasTwoDPTP` (`v₂ → v₃ → v₄`). -/
theorem msoTwoDPTPLinked_iff [Finite V] (G : Digraph V) (v₂ v₃ v₄ : V) (p : ZMod 2) :
    msoTwoDPTPLinked G v₂ v₃ v₄ p ↔ HasTwoDPTP G v₂ v₃ v₄ p := by
  constructor
  · rintro ⟨P₂, P₃, hinter, p₂, p₃, rfl, h2, h3⟩
    obtain ⟨Q₂, hQ₂, hQ₂P, hp2⟩ := (msoParityPath_iff G v₂ v₃ p₂ P₂).mp h2
    obtain ⟨Q₃, hQ₃, hQ₃P, hp3⟩ := (msoParityPath_iff G v₃ v₄ p₃ P₃).mp h3
    exact ⟨Q₂, Q₃, hQ₂, hQ₃, fun x h2' h3' ↦ hinter x (hQ₂P x h2') (hQ₃P x h3'),
      by rw [hp2, hp3]⟩
  · rintro ⟨Q₂, Q₃, hQ₂, hQ₃, hinter, hpar⟩
    exact ⟨{x | x ∈ Q₂}, {x | x ∈ Q₃}, hinter, pathParity Q₂, pathParity Q₃, hpar,
      (msoParityPath_iff G v₂ v₃ _ _).mpr ⟨Q₂, hQ₂, fun _ h ↦ h, rfl⟩,
      (msoParityPath_iff G v₃ v₄ _ _).mpr ⟨Q₃, hQ₃, fun _ h ↦ h, rfl⟩⟩

/-- Exact $\mathsf{MSO}_2$ characterization of `HasThreeDPTP` (`main.tex:1726-1727`). -/
theorem msoThreeDPTP_iff [Finite V] (G : Digraph V) (v₁ v₂ v₃ v₄ : V) (p : ZMod 2) :
    msoThreeDPTP G v₁ v₂ v₃ v₄ p ↔ HasThreeDPTP G v₁ v₂ v₃ v₄ p := by
  constructor
  · rintro ⟨P₁, P₂, P₃, h12, h23, h13, p₁, p₂, p₃, rfl, h1, h2, h3⟩
    obtain ⟨Q₁, hQ₁, hQ₁P, hp1⟩ := (msoParityPath_iff G v₁ v₂ p₁ P₁).mp h1
    obtain ⟨Q₂, hQ₂, hQ₂P, hp2⟩ := (msoParityPath_iff G v₂ v₃ p₂ P₂).mp h2
    obtain ⟨Q₃, hQ₃, hQ₃P, hp3⟩ := (msoParityPath_iff G v₃ v₄ p₃ P₃).mp h3
    exact ⟨Q₁, Q₂, Q₃, hQ₁, hQ₂, hQ₃,
      fun x hx1 hx2 ↦ h12 x (hQ₁P x hx1) (hQ₂P x hx2),
      fun x hx2 hx3 ↦ h23 x (hQ₂P x hx2) (hQ₃P x hx3),
      fun x hx1 hx3 ↦ h13 x (hQ₁P x hx1) (hQ₃P x hx3),
      by rw [hp1, hp2, hp3]⟩
  · rintro ⟨Q₁, Q₂, Q₃, hQ₁, hQ₂, hQ₃, h12, h23, h13, hpar⟩
    exact ⟨{x | x ∈ Q₁}, {x | x ∈ Q₂}, {x | x ∈ Q₃}, h12, h23, h13,
      pathParity Q₁, pathParity Q₂, pathParity Q₃, hpar,
      (msoParityPath_iff G v₁ v₂ _ _).mpr ⟨Q₁, hQ₁, fun _ h ↦ h, rfl⟩,
      (msoParityPath_iff G v₂ v₃ _ _).mpr ⟨Q₂, hQ₂, fun _ h ↦ h, rfl⟩,
      (msoParityPath_iff G v₃ v₄ _ _).mpr ⟨Q₃, hQ₃, fun _ h ↦ h, rfl⟩⟩

/-- Single-path ordered-visit characterization of `HasThreeDPTP`: a `3-DPTP` solution `(P₁, P₂, P₃)`
is equivalent to a single simple directed path `P` from `v₁` to `v₄` of parity `p` that visits
`v₂` strictly before `v₃`. -/
theorem hasThreeDPTP_iff_ordered_dipath (G : Digraph V) (v₁ v₂ v₃ v₄ : V) (p : ZMod 2) :
    HasThreeDPTP G v₁ v₂ v₃ v₄ p ↔
      ∃ (P pre mid suf : List V),
        G.IsDipath v₁ v₄ P ∧ pathParity P = p ∧ P = pre ++ v₂ :: mid ++ v₃ :: suf := by
  constructor
  · rintro ⟨P₁, P₂, P₃, h1, h2, h3, h12, h23, h13, hpar⟩
    have hv23 : v₂ ≠ v₃ := fun h ↦
      h13 v₂ (isDipath_end_mem h1) (h ▸ isDipath_start_mem h3)
    obtain ⟨h12_dip, h12_par⟩ := isDipath_append_of_inter_eq h1 h2 h12
    have h12_3 : ∀ x, x ∈ P₁ ++ P₂.tail → x ∈ P₃ → x = v₃ := by
      intro x hx12 hx3
      rcases List.mem_append.mp hx12 with hx1 | hx2
      · exact absurd (h13 x hx1 hx3) id
      · exact h23 x (List.mem_of_mem_tail hx2) hx3
    obtain ⟨h123_dip, h123_par⟩ := isDipath_append_of_inter_eq h12_dip h3 h12_3
    have h1ne : P₁ ≠ [] := isDipath_ne_nil h1
    have h1last : P₁.getLast h1ne = v₂ := by
      have h := h1.2.2.1; rw [List.getLast?_eq_some_getLast h1ne] at h; exact Option.some.inj h
    have h1eq : P₁ = P₁.dropLast ++ [v₂] := by
      conv_lhs => rw [← List.dropLast_append_getLast h1ne, h1last]
    rcases h2c : P₂ with _ | ⟨a, as⟩
    · exact absurd h2c (isDipath_ne_nil h2)
    have ha : a = v₂ := Option.some.inj (by simpa [h2c] using h2.2.1); subst ha
    have has_ne : as ≠ [] := by
      intro h; subst h
      have hl := h2.2.2.1
      rw [h2c] at hl
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact hv23 hl
    have has_last : as.getLast has_ne = v₃ := by
      have : as.getLast? = some v₃ := by
        cases as with
        | nil => exact absurd rfl has_ne
        | cons _ _ => simpa [h2c] using h2.2.2.1
      rw [List.getLast?_eq_some_getLast has_ne] at this
      exact Option.some.inj this
    have haseq : as = as.dropLast ++ [v₃] := by
      conv_lhs => rw [← List.dropLast_append_getLast has_ne, has_last]
    rcases h3c : P₃ with _ | ⟨b, bs⟩
    · exact absurd h3c (isDipath_ne_nil h3)
    have hb : b = v₃ := Option.some.inj (by simpa [h3c] using h3.2.1); subst hb
    refine ⟨(P₁ ++ P₂.tail) ++ P₃.tail, P₁.dropLast, as.dropLast, bs, h123_dip,
      by rw [h123_par, h12_par, hpar], ?_⟩
    rw [h1eq, h2c, h3c, List.tail_cons, List.tail_cons, haseq]
    simp [List.append_assoc]
  · rintro ⟨P, pre, mid, suf, hP, hpar, hPeq⟩
    have hv2P : v₂ ∈ P := by rw [hPeq]; simp
    obtain ⟨P₁, P₂₃, h1, h23, hcat1, hd1_23, _, hpar1⟩ := isDipath_split_at hP hv2P
    have hndP : (pre ++ v₂ :: mid ++ v₃ :: suf).Nodup := hPeq ▸ hP.1
    have hP₂₃_eq : P₂₃ = v₂ :: (mid ++ v₃ :: suf) := by
      have h1ne : P₁ ≠ [] := isDipath_ne_nil h1
      have h23ne : P₂₃ ≠ [] := isDipath_ne_nil h23
      rcases h23c : P₂₃ with _ | ⟨a, as⟩
      · exact absurd h23c h23ne
      have ha : a = v₂ := Option.some.inj (by simpa [h23c] using h23.2.1); subst a
      have h1last : P₁ = P₁.dropLast ++ [v₂] := by
        have hl := h1.2.2.1; rw [List.getLast?_eq_some_getLast h1ne] at hl
        conv_lhs => rw [← List.dropLast_append_getLast h1ne, Option.some.inj hl]
      rw [h1last, h23c, List.tail_cons, hPeq] at hcat1
      have hcat' : P₁.dropLast ++ v₂ :: as = pre ++ v₂ :: (mid ++ v₃ :: suf) := by
        simpa [List.append_assoc] using hcat1
      have hv2_not1 : v₂ ∉ P₁.dropLast := by
        have hnd1 := h1.1; rw [h1last, List.nodup_append] at hnd1
        exact fun hm ↦ hnd1.2.2 v₂ hm v₂ List.mem_cons_self rfl
      have hv2_not2 : v₂ ∉ pre := by
        have hnd' : (pre ++ v₂ :: (mid ++ v₃ :: suf)).Nodup := by
          simpa [List.append_assoc] using hndP
        rw [List.nodup_append] at hnd'
        exact fun hm ↦ hnd'.2.2 v₂ hm v₂ List.mem_cons_self rfl
      have haux : ∀ (l₁ l₂ : List V), v₂ ∉ l₁ → v₂ ∉ l₂ →
          l₁ ++ v₂ :: as = l₂ ++ v₂ :: (mid ++ v₃ :: suf) → as = mid ++ v₃ :: suf := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ h2 heq
          cases l₂ with
          | nil => simpa using heq
          | cons x xs =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exact absurd (heq.1 ▸ List.mem_cons_self) h2
        | cons y ys ih =>
          intro l₂ h1' h2' heq
          cases l₂ with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
            exact absurd (heq.1.symm ▸ List.mem_cons_self) h1'
          | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact ih xs (fun hm ↦ h1' (List.mem_cons_of_mem _ hm))
              (fun hm ↦ h2' (List.mem_cons_of_mem _ hm)) heq.2
      rw [haux P₁.dropLast pre hv2_not1 hv2_not2 hcat']
    have hv3_23 : v₃ ∈ P₂₃ := by rw [hP₂₃_eq]; simp
    have hv23 : v₂ ≠ v₃ := by
      have hnd23 := h23.1; rw [hP₂₃_eq, List.nodup_cons] at hnd23
      intro h; subst h; exact hnd23.1 (by simp)
    obtain ⟨P₂, P₃, h2, h3, _, hd23, hmem23, hpar2⟩ := isDipath_split_at h23 hv3_23
    refine ⟨P₁, P₂, P₃, h1, h2, h3,
      fun x hx1 hx2 ↦ hd1_23 x hx1 ((hmem23 x).mpr (Or.inl hx2)), hd23, ?_, ?_⟩
    · intro x hx1 hx3
      have hxv2 := hd1_23 x hx1 ((hmem23 x).mpr (Or.inr hx3))
      have hxv3 := hd23 x (hxv2 ▸ isDipath_start_mem h2) hx3
      exact hv23 (hxv2.symm.trans hxv3)
    · rw [add_assoc, ← hpar2, ← hpar1, hpar]

end MSO2

end Papers.arxiv_2407_00237
