module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Yong Li, Sven Schewe,
   "DFAMiner: Mining minimal separating DFAs from labelled samples", arXiv:2405.18871,
   https://arxiv.org/abs/2405.18871. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2405_18871.Defs
public import Papers.arxiv_2405_18871.SATEncoding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BFS Representative DFA SAT Encoding

This file formalises Appendix B.2 (`main.tex:690-746`): the breadth-first search (BFS)
symmetry-breaking representative encoding `φ^τ_n` (constraints B1–B4), the reachability-inflation
and canonical-BFS relabeling lemmas, **Theorem 5** (`main.tex:740-743`), the
`O(n^3 + n^2 |Σ|^2)` clause-count bound (`main.tex:745`), and the disproof of the literal B4
quantifier range `0 ≤ i < n` (`main.tex:736`).

## Main definitions

* `Papers.arxiv_2405_18871.RepVar`: Propositional variables extending `MinVar` with
  `m_{i,a,j}`, `p_{j,i}`, and `t_{i,j}` (`main.tex:713-719`).
* `Papers.arxiv_2405_18871.phiNRep`: Relabelling of `φ^N_n` into `RepVar`.
* `Papers.arxiv_2405_18871.phiTau`: Corrected BFS representative constraints B1–B4.
* `Papers.arxiv_2405_18871.phiTauLiteral`: Literal B4 variant with `0 ≤ i < n` from
  `main.tex:736`.

## Main results

* `Papers.arxiv_2405_18871.exists_reachable_dfa_same_accepts`: Every `n`-state DFA over a
  nonempty alphabet admits a language-equivalent reachable `n`-state DFA (via spanning-tree
  non-tree-edge state cloning).
* `Papers.arxiv_2405_18871.phiNRep_and_phiTau_satisfiable_iff`: **Theorem 5**
  (`main.tex:740-743`): `φ^N_n ∧ φ^τ_n` is satisfiable iff there exists a complete `n`-state
  separating DFA for `N`.
* `Papers.arxiv_2405_18871.phiTau_length_le`: Explicit `O(n^3 + n^2 c^2)` clause-count bound
  (`main.tex:745`).
* `Papers.arxiv_2405_18871.phiTauLiteral_unsatisfiable` and
  `Papers.arxiv_2405_18871.phiTauLiteral_counterexample`: Formal refutation of the literal B4
  range `0 ≤ i < n` at `main.tex:736`.
-/

public section

namespace Papers.arxiv_2405_18871

open Cslib.Logic.PL

universe v

/-! ### Reachability Restriction and Spanning-Tree State Inflation -/

/-- A DFA `D` is reachable if every state is reached from `D.start` by some word. -/
@[expose] def IsReachableDFA {α : Type*} {Q : Type*} (D : DFA α Q) : Prop :=
  ∀ q : Q, ∃ w : List α, D.eval w = q

private theorem eval_eq_of_hom {α Q₁ Q₂ : Type*} (D₁ : DFA α Q₁) (D₂ : DFA α Q₂)
    (f : Q₁ → Q₂) (hstart : f D₁.start = D₂.start)
    (hstep : ∀ q a, f (D₁.step q a) = D₂.step (f q) a) (w : List α) :
    f (D₁.eval w) = D₂.eval w := by
  induction w using List.reverseRecOn with
  | nil => simpa only [DFA.eval_nil] using hstart
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, hstep, ih]

private theorem accepts_eq_of_hom {α Q₁ Q₂ : Type*} (D₁ : DFA α Q₁) (D₂ : DFA α Q₂)
    (f : Q₁ → Q₂) (hstart : f D₁.start = D₂.start)
    (hstep : ∀ q a, f (D₁.step q a) = D₂.step (f q) a)
    (hacc : ∀ q, q ∈ D₁.accept ↔ f q ∈ D₂.accept) :
    D₁.accepts = D₂.accepts := by
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts, hacc, eval_eq_of_hom D₁ D₂ f hstart hstep w]

/-- Restricting any `n`-state DFA to its reachable states yields a language-equivalent reachable
DFA on `Fin m` with `1 ≤ m ≤ n`. -/
private theorem exists_reachable_subDFA {α : Type*} {n : ℕ} (D : DFA α (Fin n)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ ∃ D' : DFA α (Fin m),
      IsReachableDFA D' ∧ D'.accepts = D.accepts := by
  let _ := Classical.decPred (fun q : Fin n ↦ ∃ w, D.eval w = q)
  let R := {q : Fin n // ∃ w : List α, D.eval w = q}
  let DR : DFA α R :=
    { start := ⟨D.start, [], D.eval_nil⟩
      step := fun q a ↦ ⟨D.step q.1 a, q.2.elim fun w hw ↦ ⟨w ++ [a], by
        rw [DFA.eval_append_singleton, hw]⟩⟩
      accept := {q | q.1 ∈ D.accept} }
  have hhom : ∀ w, (DR.eval w).1 = D.eval w :=
    eval_eq_of_hom DR D Subtype.val rfl (fun _ _ ↦ rfl)
  have hacc : DR.accepts = D.accepts :=
    accepts_eq_of_hom DR D Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ Iff.rfl)
  have hreach : IsReachableDFA DR := by
    intro ⟨q, w, hw⟩
    exact ⟨w, Subtype.ext ((hhom w).trans hw)⟩
  let m := Fintype.card R
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨D.start, [], D.eval_nil⟩⟩
  have hm_le : m ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun q : Fin n ↦ ∃ w, D.eval w = q)
  let e : R ≃ Fin m := Fintype.equivFin R
  refine ⟨m, hm_pos, hm_le, DFA.reindex e DR, ?_, ?_⟩
  · intro q
    rcases hreach (e.symm q) with ⟨w, hw⟩
    exact ⟨w, by rw [DFA.eval_reindex, hw, Equiv.apply_symm_apply]⟩
  · rw [DFA.accepts_reindex, hacc]

/-- One-state inflation of a reachable finite DFA over a nonempty alphabet `Fin c`: cloning the
target of a non-spanning-tree edge preserves reachability and accepted language while increasing
state count by `1`. -/
private theorem inflate_reachable_step {c m : ℕ} (hc : 0 < c) (hm : 0 < m)
    (D : DFA (Fin c) (Fin m)) (hreach : IsReachableDFA D) :
    ∃ D' : DFA (Fin c) (Fin (m + 1)), IsReachableDFA D' ∧ D'.accepts = D.accepts := by
  classical
  have hdist_ex : ∀ q : Fin m, ∃ d : ℕ, ∃ w : List (Fin c), w.length = d ∧ D.eval w = q := by
    intro q
    rcases hreach q with ⟨w, hw⟩
    exact ⟨w.length, w, rfl, hw⟩
  let dist : Fin m → ℕ := fun q ↦ Nat.find (hdist_ex q)
  have hdist_spec : ∀ q : Fin m, ∃ w : List (Fin c), w.length = dist q ∧ D.eval w = q :=
    fun q ↦ Nat.find_spec (hdist_ex q)
  have hdist_min : ∀ q w, D.eval w = q → dist q ≤ w.length :=
    fun q w hw ↦ Nat.find_min' (hdist_ex q) ⟨w, rfl, hw⟩
  have hdist_start : dist D.start = 0 :=
    Nat.eq_zero_of_le_zero (hdist_min D.start [] D.eval_nil)
  have hparent_ex : ∀ q : {q : Fin m // q ≠ D.start},
      ∃ p : Fin m × Fin c, D.step p.1 p.2 = q.1 ∧ dist p.1 < dist q.1 := by
    intro ⟨q, hne⟩
    rcases hdist_spec q with ⟨w, hwlen, hweval⟩
    cases hw : w using List.reverseRecOn with
    | nil =>
      rw [hw, DFA.eval_nil] at hweval
      exact absurd hweval.symm hne
    | append_singleton w' a =>
      rw [hw, List.length_append, List.length_singleton] at hwlen
      rw [hw, DFA.eval_append_singleton] at hweval
      refine ⟨(D.eval w', a), hweval, ?_⟩
      dsimp only
      have hle := hdist_min (D.eval w') w' rfl
      omega
  let treeEdge : {q : Fin m // q ≠ D.start} → Fin m × Fin c :=
    fun q ↦ Classical.choose (hparent_ex q)
  have htree_step : ∀ q, D.step (treeEdge q).1 (treeEdge q).2 = q.1 :=
    fun q ↦ (Classical.choose_spec (hparent_ex q)).1
  have htree_dist : ∀ q, dist (treeEdge q).1 < dist q.1 :=
    fun q ↦ (Classical.choose_spec (hparent_ex q)).2
  have htree_not_surj : ¬ Function.Surjective treeEdge := by
    intro hsurj
    have hcard_le : Fintype.card (Fin m × Fin c) ≤ Fintype.card {q : Fin m // q ≠ D.start} :=
      Fintype.card_le_of_surjective treeEdge hsurj
    have hcard_sub : Fintype.card {q : Fin m // q ≠ D.start} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard_sub] at hcard_le
    have hmc : m ≤ m * c := Nat.le_mul_of_pos_right m hc
    omega
  have hnon_tree : ∃ e : Fin m × Fin c, ∀ q : {q : Fin m // q ≠ D.start}, treeEdge q ≠ e := by
    by_contra hall
    push Not at hall
    exact htree_not_surj hall
  rcases hnon_tree with ⟨⟨u₀, a₀⟩, hnot_in⟩
  let v₀ := D.step u₀ a₀
  let DO : DFA (Fin c) (Option (Fin m)) :=
    { start := some D.start
      step := fun o a ↦
        match o with
        | some q => if q = u₀ ∧ a = a₀ then none else some (D.step q a)
        | none => some (D.step v₀ a)
      accept := {o | match o with | some q => q ∈ D.accept | none => v₀ ∈ D.accept} }
  let proj : Option (Fin m) → Fin m
    | some q => q
    | none => v₀
  have hproj_step : ∀ o a, proj (DO.step o a) = D.step (proj o) a := by
    intro o a
    cases o with
    | none => rfl
    | some q =>
      change proj (if q = u₀ ∧ a = a₀ then none else some (D.step q a)) = D.step q a
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; rfl
      · rfl
  have hDO_acc : DO.accepts = D.accepts :=
    accepts_eq_of_hom DO D proj rfl hproj_step (fun o ↦ by cases o <;> rfl)
  have hreach_some : ∀ d : ℕ, ∀ q : Fin m, dist q = d → ∃ w, DO.eval w = some q := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro q hd
      by_cases hq : q = D.start
      · subst hq; exact ⟨[], DO.eval_nil⟩
      · let e := treeEdge ⟨q, hq⟩
        have hlt : dist e.1 < d := hd ▸ htree_dist ⟨q, hq⟩
        rcases ih (dist e.1) hlt e.1 rfl with ⟨w, hw⟩
        have hne : ¬ (e.1 = u₀ ∧ e.2 = a₀) := fun ⟨h1, h2⟩ ↦
          hnot_in ⟨q, hq⟩ (Prod.ext h1 h2)
        refine ⟨w ++ [e.2], ?_⟩
        rw [DFA.eval_append_singleton, hw]
        change (if e.1 = u₀ ∧ e.2 = a₀ then none else some (D.step e.1 e.2)) = some q
        simp only [hne, ↓reduceIte]
        exact congrArg some (htree_step ⟨q, hq⟩)
  have hreach_DO : IsReachableDFA DO := by
    intro o
    cases o with
    | some q => exact hreach_some (dist q) q rfl
    | none =>
      rcases hreach_some (dist u₀) u₀ rfl with ⟨w, hw⟩
      refine ⟨w ++ [a₀], ?_⟩
      rw [DFA.eval_append_singleton, hw]
      simp [DO]
  let eqv : Option (Fin m) ≃ Fin (m + 1) :=
    (Fintype.equivFin (Option (Fin m))).trans
      (finCongr (by rw [Fintype.card_option, Fintype.card_fin]))
  refine ⟨DFA.reindex eqv DO, ?_, ?_⟩
  · intro q
    rcases hreach_DO (eqv.symm q) with ⟨w, hw⟩
    exact ⟨w, by rw [DFA.eval_reindex, hw, Equiv.apply_symm_apply]⟩
  · rw [DFA.accepts_reindex, hDO_acc]

/-- Every `n`-state complete DFA over a nonempty finite alphabet `Fin c` (`c > 0, n > 0`) admits a
language-equivalent **reachable** complete DFA on `Fin n`. -/
theorem exists_reachable_dfa_same_accepts {c n : ℕ} (hc : 0 < c) (_hn : 0 < n)
    (D : DFA (Fin c) (Fin n)) :
    ∃ D' : DFA (Fin c) (Fin n), IsReachableDFA D' ∧ D'.accepts = D.accepts := by
  rcases exists_reachable_subDFA D with ⟨m, hm_pos, hm_le, Dm, hreach_m, hacc_m⟩
  have hinflate : ∀ k : ℕ, ∃ Dk : DFA (Fin c) (Fin (m + k)),
      IsReachableDFA Dk ∧ Dk.accepts = Dm.accepts := by
    intro k
    induction k with
    | zero => exact ⟨Dm, hreach_m, rfl⟩
    | succ k ih =>
      rcases ih with ⟨Dk, hrk, hak⟩
      rcases inflate_reachable_step hc (Nat.add_pos_left hm_pos k) Dk hrk with ⟨Dk', hrk', hak'⟩
      exact ⟨Dk', hrk', hak'.trans hak⟩
  rcases hinflate (n - m) with ⟨Dn, hrn, han⟩
  have hnm : m + (n - m) = n := Nat.add_sub_of_le hm_le
  let eqv : Fin (m + (n - m)) ≃ Fin n := finCongr hnm
  refine ⟨DFA.reindex eqv Dn, ?_, ?_⟩
  · intro q
    rcases hrn (eqv.symm q) with ⟨w, hw⟩
    exact ⟨w, by rw [DFA.eval_reindex, hw, Equiv.apply_symm_apply]⟩
  · rw [DFA.accepts_reindex, han, hacc_m]

/-! ### Canonical BFS Ordering of a Reachable DFA -/

/-- Inner BFS expansion of a single state `u` across colours `0, ..., k - 1`. -/
private def bfsExpandAux {c n : ℕ} (D : DFA (Fin c) (Fin n)) (u : Fin n) :
    ∀ k : ℕ, k ≤ c → List (Fin n) → List (Fin n)
  | 0, _, vis => vis
  | k + 1, hk, vis =>
    let vis₁ := bfsExpandAux D u k (Nat.le_of_succ_le hk) vis
    let v := D.step u ⟨k, hk⟩
    if v ∈ vis₁ then vis₁ else vis₁ ++ [v]

/-- Outer BFS loop expanding queue positions `idx, idx + 1, ...` for at most `fuel` steps. -/
private def bfsLoop {c n : ℕ} (D : DFA (Fin c) (Fin n)) :
    ℕ → ℕ → List (Fin n) → List (Fin n)
  | 0, _, vis => vis
  | fuel + 1, idx, vis =>
    if h : idx < vis.length then
      bfsLoop D fuel (idx + 1) (bfsExpandAux D (vis[idx]'h) c (le_refl c) vis)
    else
      vis

/-- BFS discovery invariant at outer cursor `idx` and inner letter prefix `k ≤ c`. -/
private structure BFSInv {c n : ℕ} (D : DFA (Fin c) (Fin n))
    (idx k : ℕ) (vis : List (Fin n)) : Prop where
  nodup : vis.Nodup
  pos : 0 < vis.length
  idx_le : idx ≤ vis.length
  start_eq : vis[0]'pos = D.start
  closed_prev : ∀ (t : ℕ) (ht : t < idx) (a : Fin c),
    D.step (vis[t]'(lt_of_lt_of_le ht idx_le)) a ∈ vis
  closed_cur : ∀ (hi : idx < vis.length) (a : Fin c), a.1 < k →
    D.step (vis[idx]'hi) a ∈ vis
  disc : ∃ (p : ℕ → ℕ) (l : ℕ → Fin c),
    (∀ (j : ℕ), j < vis.length → 0 < j → p j < j) ∧
    (∀ (j : ℕ), j < vis.length → 0 < j → p j < idx ∨ (p j = idx ∧ (l j).1 < k)) ∧
    (∀ (j : ℕ) (hj : j < vis.length), 0 < j →
      ∃ hp : p j < vis.length, D.step (vis[p j]'hp) (l j) = vis[j]'hj) ∧
    (∀ (j : ℕ) (hj : j < vis.length), 0 < j →
      ∀ (t : ℕ), t < p j → ∀ (ht' : t < vis.length) (b : Fin c),
        D.step (vis[t]'ht') b ≠ vis[j]'hj) ∧
    (∀ (j : ℕ) (hj : j < vis.length), 0 < j →
      ∀ (hp : p j < vis.length) (b : Fin c), b < l j →
        D.step (vis[p j]'hp) b ≠ vis[j]'hj) ∧
    (∀ (j₁ j₂ : ℕ), 0 < j₁ → j₁ < j₂ → j₂ < vis.length →
      p j₁ < p j₂ ∨ (p j₁ = p j₂ ∧ l j₁ < l j₂))

private theorem bfsInv_init {c n : ℕ} (hc : 0 < c) (D : DFA (Fin c) (Fin n)) :
    BFSInv D 0 0 [D.start] where
  nodup := List.nodup_singleton D.start
  pos := by simp
  idx_le := by simp
  start_eq := rfl
  closed_prev := fun _ ht _ ↦ absurd ht (Nat.not_lt_zero _)
  closed_cur := fun _ _ ha ↦ absurd ha (Nat.not_lt_zero _)
  disc := ⟨fun _ ↦ 0, fun _ ↦ ⟨0, hc⟩,
    fun j hj hj0 ↦ by simp at hj; omega,
    fun j hj hj0 ↦ by simp at hj; omega,
    fun j hj hj0 ↦ by simp at hj; omega,
    fun j hj hj0 ↦ by simp at hj; omega,
    fun j hj hj0 ↦ by simp at hj; omega,
    fun j₁ j₂ h1 h12 h2 ↦ by simp at h2; omega⟩

private theorem bfsExpandAux_prefix {c n : ℕ} (D : DFA (Fin c) (Fin n)) (u : Fin n)
    (k : ℕ) (hk : k ≤ c) (vis : List (Fin n)) :
    vis <+: bfsExpandAux D u k hk vis := by
  induction k with
  | zero => exact List.prefix_refl vis
  | succ k ih =>
    simp only [bfsExpandAux]
    split_ifs
    · exact ih (Nat.le_of_succ_le hk)
    · exact (ih (Nat.le_of_succ_le hk)).trans (List.prefix_append _ _)

private theorem bfsExpandAux_inv {c n : ℕ} (D : DFA (Fin c) (Fin n))
    (idx k : ℕ) (hk : k ≤ c) (vis : List (Fin n)) (hhi : idx < vis.length)
    (hInv : BFSInv D idx 0 vis) :
    BFSInv D idx k (bfsExpandAux D (vis[idx]'hhi) k hk vis) := by
  induction k with
  | zero => simpa only [bfsExpandAux] using hInv
  | succ k ih =>
    have hInv1 := ih (Nat.le_of_succ_le hk)
    set vis₁ := bfsExpandAux D (vis[idx]'hhi) k (Nat.le_of_succ_le hk) vis
    have hpre : vis <+: vis₁ := bfsExpandAux_prefix D (vis[idx]'hhi) k (Nat.le_of_succ_le hk) vis
    have hi₁ : idx < vis₁.length := lt_of_lt_of_le hhi hpre.length_le
    have hu_eq : vis[idx]'hhi = vis₁[idx]'hi₁ := by
      rcases hpre with ⟨suf, hsuf⟩
      have h : (vis ++ suf)[idx]'(hsuf.symm ▸ hi₁) = vis[idx]'hhi := List.getElem_append_left hhi
      simpa only [hsuf] using h.symm
    simp only [bfsExpandAux]
    set a : Fin c := ⟨k, hk⟩
    set v : Fin n := D.step (vis[idx]'hhi) a
    change BFSInv D idx (k + 1) (if v ∈ vis₁ then vis₁ else vis₁ ++ [v])
    split_ifs with hv
    · rcases hInv1.disc with ⟨p, l, h1, h2, h3, h4, h5, h6⟩
      refine
        { nodup := hInv1.nodup
          pos := hInv1.pos
          idx_le := hInv1.idx_le
          start_eq := hInv1.start_eq
          closed_prev := hInv1.closed_prev
          closed_cur := fun hi b hb ↦ by
            by_cases hbk : b.1 < k
            · exact hInv1.closed_cur hi b hbk
            · have hba : b = a := Fin.ext (show b.1 = k by omega)
              rw [hba, ← hu_eq]
              exact hv
          disc := ⟨p, l, h1, fun j hj hj0 ↦ by
            rcases h2 j hj hj0 with hp | ⟨hp, hl⟩
            · exact Or.inl hp
            · exact Or.inr ⟨hp, Nat.lt_succ_of_lt hl⟩, h3, h4, h5, h6⟩ }
    · have hlen : (vis₁ ++ [v]).length = vis₁.length + 1 := by simp
      have hget_old : ∀ (m : ℕ) (hm : m < vis₁.length),
          (vis₁ ++ [v])[m]'(by rw [hlen]; omega) = vis₁[m]'hm :=
        fun m hm ↦ List.getElem_append_left hm
      have hget_last : (vis₁ ++ [v])[vis₁.length]'(by rw [hlen]; omega) = v := by
        simp
      rcases hInv1.disc with ⟨p, l, h1, h2, h3, h4, h5, h6⟩
      let p' : ℕ → ℕ := fun j ↦ if j = vis₁.length then idx else p j
      let l' : ℕ → Fin c := fun j ↦ if j = vis₁.length then a else l j
      refine
        { nodup := List.nodup_append.mpr
            ⟨hInv1.nodup, List.nodup_singleton v, fun x hx y hy hxy ↦ by
              simp only [List.mem_singleton] at hy
              subst hy; subst hxy; exact hv hx⟩
          pos := by rw [hlen]; omega
          idx_le := by rw [hlen]; omega
          start_eq := by rw [hget_old 0 hInv1.pos, hInv1.start_eq]
          closed_prev := fun t ht b ↦ by
            have ht' : t < vis₁.length := lt_of_lt_of_le ht hInv1.idx_le
            rw [hget_old t ht']
            exact List.mem_append_left [v] (hInv1.closed_prev t ht b)
          closed_cur := fun _ b hb ↦ by
            rw [hget_old idx hi₁]
            by_cases hbk : b.1 < k
            · exact List.mem_append_left [v] (hInv1.closed_cur hi₁ b hbk)
            · have hba : b = a := Fin.ext (show b.1 = k by omega)
              rw [hba, ← hu_eq]
              exact List.mem_append_right vis₁ List.mem_cons_self
          disc := ⟨p', l', ?_, ?_, ?_, ?_, ?_, ?_⟩ }
      · intro j hj hj0
        by_cases hjL : j = vis₁.length
        · simp only [p', hjL, ↓reduceIte]; exact hi₁
        · have hj1 : j < vis₁.length := by rw [hlen] at hj; omega
          simp only [p', hjL, ↓reduceIte]; exact h1 j hj1 hj0
      · intro j hj hj0
        by_cases hjL : j = vis₁.length
        · simp only [p', l', hjL, ↓reduceIte]
          exact Or.inr ⟨trivial, Nat.lt_succ_self k⟩
        · have hj1 : j < vis₁.length := by rw [hlen] at hj; omega
          simp only [p', l', hjL, ↓reduceIte]
          rcases h2 j hj1 hj0 with hp | ⟨hp, hl⟩
          · exact Or.inl hp
          · exact Or.inr ⟨hp, Nat.lt_succ_of_lt hl⟩
      · intro j hj hj0
        by_cases hjL : j = vis₁.length
        · subst hjL
          simp only [p', l', ↓reduceIte]
          refine ⟨by rw [hlen]; omega, ?_⟩
          rw [hget_old idx hi₁, ← hu_eq, hget_last]
        · have hj1 : j < vis₁.length := by rw [hlen] at hj; omega
          simp only [p', l', hjL, ↓reduceIte]
          rcases h3 j hj1 hj0 with ⟨hp, hstep⟩
          refine ⟨by rw [hlen]; omega, ?_⟩
          rw [hget_old (p j) hp, hget_old j hj1, hstep]
      · intro j hj hj0 t ht ht' b
        by_cases hjL : j = vis₁.length
        · subst hjL
          simp only [p', ↓reduceIte] at ht
          have ht1 : t < vis₁.length := lt_trans ht hi₁
          rw [hget_old t ht1, hget_last]
          intro heq
          exact hv (heq ▸ hInv1.closed_prev t ht b)
        · have hj1 : j < vis₁.length := by rw [hlen] at hj; omega
          simp only [p', hjL, ↓reduceIte] at ht
          have ht1 : t < vis₁.length := lt_trans ht (lt_trans (h1 j hj1 hj0) hj1)
          rw [hget_old t ht1, hget_old j hj1]
          exact h4 j hj1 hj0 t ht ht1 b
      · intro j hj hj0 hp b hb
        by_cases hjL : j = vis₁.length
        · subst hjL
          simp only [p', l', ↓reduceIte] at hp hb ⊢
          rw [hget_old idx hi₁, hget_last]
          intro heq
          exact hv (heq ▸ hInv1.closed_cur hi₁ b hb)
        · have hj1 : j < vis₁.length := by rw [hlen] at hj; omega
          simp only [p', l', hjL, ↓reduceIte] at hp hb ⊢
          have hp1 : p j < vis₁.length := lt_trans (h1 j hj1 hj0) hj1
          rw [hget_old (p j) hp1, hget_old j hj1]
          exact h5 j hj1 hj0 hp1 b hb
      · intro j₁ j₂ hj₁ h12 hj₂
        by_cases hj₂L : j₂ = vis₁.length
        · subst hj₂L
          have hj₁ne : j₁ ≠ vis₁.length := ne_of_lt h12
          simp only [p', l', hj₁ne, ↓reduceIte]
          rcases h2 j₁ h12 hj₁ with hp | ⟨hp, hl⟩
          · exact Or.inl hp
          · exact Or.inr ⟨hp, hl⟩
        · have hj₂1 : j₂ < vis₁.length := by rw [hlen] at hj₂; omega
          have hj₁ne : j₁ ≠ vis₁.length := by omega
          simp only [p', l', hj₁ne, hj₂L, ↓reduceIte]
          exact h6 j₁ j₂ hj₁ h12 hj₂1

private theorem bfsLoop_inv {c n : ℕ} (D : DFA (Fin c) (Fin n)) (fuel idx : ℕ)
    (vis : List (Fin n)) (hInv : BFSInv D idx 0 vis) (hfuel : n ≤ idx + fuel) :
    let L := bfsLoop D fuel idx vis
    BFSInv D L.length 0 L := by
  induction fuel generalizing idx vis with
  | zero =>
    have hlen_le : vis.length ≤ n := by
      have := List.toFinset_card_of_nodup hInv.nodup
      have hcard := Finset.card_le_univ vis.toFinset
      rw [Fintype.card_fin] at hcard
      omega
    have hidx_eq : idx = vis.length := by have := hInv.idx_le; omega
    simpa only [bfsLoop, hidx_eq] using hInv
  | succ fuel ih =>
    simp only [bfsLoop]
    split_ifs with hi
    · have hInv_c := bfsExpandAux_inv D idx c (le_refl c) vis hi hInv
      set vis' := bfsExpandAux D (vis[idx]'hi) c (le_refl c) vis
      have hpre : vis <+: vis' := bfsExpandAux_prefix D (vis[idx]'hi) c (le_refl c) vis
      have hi' : idx < vis'.length := lt_of_lt_of_le hi hpre.length_le
      have hInv_next : BFSInv D (idx + 1) 0 vis' :=
        { nodup := hInv_c.nodup
          pos := hInv_c.pos
          idx_le := hi'
          start_eq := hInv_c.start_eq
          closed_prev := fun t ht a ↦ by
            by_cases hti : t < idx
            · exact hInv_c.closed_prev t hti a
            · have hteq : t = idx := by omega
              subst hteq
              exact hInv_c.closed_cur hi' a a.2
          closed_cur := fun _ _ ha ↦ absurd ha (Nat.not_lt_zero _)
          disc := by
            rcases hInv_c.disc with ⟨p, l, h1, h2, h3, h4, h5, h6⟩
            refine ⟨p, l, h1, fun j hj hj0 ↦ Or.inl ?_, h3, h4, h5, h6⟩
            rcases h2 j hj hj0 with hp | ⟨hp, _⟩
            · exact Nat.lt_succ_of_lt hp
            · omega }
      exact ih (idx + 1) vis' hInv_next (by omega)
    · have hidx_eq : idx = vis.length := by have := hInv.idx_le; omega
      simpa only [hidx_eq] using hInv

/-- Canonical BFS-ordered DFA properties (Appendix B.2, requirements A1–A2 and parent existence,
`main.tex:699-711, 723-736`). -/
@[expose] def IsBFSCanonical {c n : ℕ} (hn : 0 < n) (D : DFA (Fin c) (Fin n)) : Prop :=
  D.start = ⟨0, hn⟩ ∧
  ∃ (p : Fin n → Fin n) (a : Fin n → Fin c),
    (∀ j : Fin n, 0 < j.1 → p j < j) ∧
    (∀ j : Fin n, 0 < j.1 → D.step (p j) (a j) = j) ∧
    (∀ j : Fin n, 0 < j.1 → ∀ k : Fin n, k < p j → ∀ b : Fin c, D.step k b ≠ j) ∧
    (∀ j : Fin n, 0 < j.1 → ∀ b : Fin c, b < a j → D.step (p j) b ≠ j) ∧
    (∀ j : Fin n, ∀ hj : j.1 + 1 < n, 0 < j.1 → p j ≤ p ⟨j.1 + 1, hj⟩) ∧
    (∀ j : Fin n, ∀ hj : j.1 + 1 < n, 0 < j.1 →
      p j = p ⟨j.1 + 1, hj⟩ → a j < a ⟨j.1 + 1, hj⟩)

/-- Every reachable DFA on `Fin n` over `Fin c` (`c > 0, n > 0`) can be reindexed into a
BFS-canonical representative DFA. -/
theorem exists_bfsCanonical_of_reachable {c n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (D : DFA (Fin c) (Fin n)) (hreach : IsReachableDFA D) :
    ∃ e : Fin n ≃ Fin n, IsBFSCanonical hn (DFA.reindex e D) := by
  let L := bfsLoop D n 0 [D.start]
  have hInv : BFSInv D L.length 0 L := bfsLoop_inv D n 0 [D.start] (bfsInv_init hc D) (by omega)
  have hclosed_all : ∀ q ∈ L, ∀ a : Fin c, D.step q a ∈ L := by
    intro q hq a
    rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
    exact hInv.closed_prev t ht a
  have heval_mem : ∀ w : List (Fin c), D.eval w ∈ L := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      rw [DFA.eval_nil, ← hInv.start_eq]
      exact List.getElem_mem hInv.pos
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton]
      exact hclosed_all _ ih a
  have hmem_all : ∀ q : Fin n, q ∈ L := by
    intro q
    rcases hreach q with ⟨w, rfl⟩
    exact heval_mem w
  have hlen : L.length = n := by
    have h1 := List.toFinset_card_of_nodup hInv.nodup
    have h2 : L.toFinset = Finset.univ := by
      ext q; simp [hmem_all q]
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  let f : Fin n → Fin n := fun i ↦ L[i.1]'(hlen.symm ▸ i.2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hInv.nodup).mp hij
  have hf_bij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf_inj
  let e_inv : Fin n ≃ Fin n := Equiv.ofBijective f hf_bij
  let e : Fin n ≃ Fin n := e_inv.symm
  have he_symm : ∀ i : Fin n, e.symm i = L[i.1]'(hlen.symm ▸ i.2) := fun _ ↦ rfl
  have he_apply : ∀ i : Fin n, e (L[i.1]'(hlen.symm ▸ i.2)) = i := fun i ↦ e_inv.symm_apply_apply i
  refine ⟨e, ?_, ?_⟩
  · change e D.start = ⟨0, hn⟩
    have h0 : D.start = L[0]'(hlen.symm ▸ hn) := hInv.start_eq.symm
    rw [h0]
    exact he_apply ⟨0, hn⟩
  · rcases hInv.disc with ⟨p, l, h1, _, h3, h4, h5, h6⟩
    let pF : Fin n → Fin n := fun j ↦
      if h : 0 < j.1 then ⟨p j.1, lt_trans (h1 j.1 (hlen.symm ▸ j.2) h) j.2⟩ else ⟨0, hn⟩
    let aF : Fin n → Fin c := fun j ↦ l j.1
    refine ⟨pF, aF, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [pF, hj, ↓reduceDIte]
      exact h1 j.1 (hlen.symm ▸ j.2) hj
    · intro j hj
      simp only [pF, aF, hj, ↓reduceDIte]
      change e (D.step (e.symm ⟨p j.1, _⟩) (l j.1)) = j
      rw [he_symm]
      rcases h3 j.1 (hlen.symm ▸ j.2) hj with ⟨_, hst⟩
      rw [hst]
      exact he_apply j
    · intro j hj k hk b heq
      simp only [pF, hj, ↓reduceDIte] at hk
      change e (D.step (e.symm k) b) = j at heq
      rw [he_symm] at heq
      have hstep : D.step (L[k.1]'(hlen.symm ▸ k.2)) b = L[j.1]'(hlen.symm ▸ j.2) := by
        have := congrArg e.symm heq
        rw [Equiv.symm_apply_apply] at this
        exact this.trans (he_symm j)
      exact h4 j.1 (hlen.symm ▸ j.2) hj k.1 hk (hlen.symm ▸ k.2) b hstep
    · intro j hj b hb heq
      simp only [pF, aF, hj, ↓reduceDIte] at hb heq
      change e (D.step (e.symm ⟨p j.1, _⟩) b) = j at heq
      rw [he_symm] at heq
      have hstep : D.step (L[p j.1]'(by have := h1 j.1 (hlen.symm ▸ j.2) hj; omega)) b =
          L[j.1]'(hlen.symm ▸ j.2) := by
        have := congrArg e.symm heq
        rw [Equiv.symm_apply_apply] at this
        exact this.trans (he_symm j)
      exact h5 j.1 (hlen.symm ▸ j.2) hj (by have := h1 j.1 (hlen.symm ▸ j.2) hj; omega) b hb hstep
    · intro j hj hj0
      have hj1 : 0 < j.1 + 1 := Nat.succ_pos j.1
      simp only [pF, hj0, hj1, ↓reduceDIte]
      rcases h6 j.1 (j.1 + 1) hj0 (Nat.lt_succ_self j.1) (hlen.symm ▸ hj) with hlt | ⟨heq, _⟩
      · exact Fin.mk_le_mk.mpr (Nat.le_of_lt hlt)
      · exact Fin.mk_le_mk.mpr (le_of_eq heq)
    · intro j hj hj0 hpEq
      have hj1 : 0 < j.1 + 1 := Nat.succ_pos j.1
      simp only [pF, hj0, hj1, ↓reduceDIte, Fin.mk.injEq] at hpEq
      simp only [aF]
      rcases h6 j.1 (j.1 + 1) hj0 (Nat.lt_succ_self j.1) (hlen.symm ▸ hj) with hlt | ⟨_, hlt⟩
      · omega
      · exact hlt

/-! ### Propositional Variables and Constraints B1–B4 (Appendix B.2) -/

/-- Extended propositional variables for the BFS representative encoding (`main.tex:713-719`):
* `base v`: variables `e_{i,a,j}`, `f_i`, `d_{p,i}` from Appendix B.1,
* `bfsEdge i a j`: BFS tree edge variable `m_{i,a,j}`,
* `parent j i`: BFS parent variable `p_{j,i}` ("`j` is a child of `i`"),
* `hasTrans i j`: transition existence variable `t_{i,j}`. -/
inductive RepVar (Q : Type v) (c n : ℕ) where
  | base (v : MinVar Q (Fin c) n)
  | bfsEdge (i : Fin n) (a : Fin c) (j : Fin n)
  | parent (j i : Fin n)
  | hasTrans (i j : Fin n)
  deriving DecidableEq

/-- Relabelled base formula `φ^N_n` over `RepVar Q c n`. -/
@[expose] noncomputable def phiNRep {Q : Type v} [Fintype Q] {c : ℕ}
    (N : Multi3DFA (Fin c) Q) (n : ℕ) (hn : 0 < n) : CNF (RepVar Q c n) :=
  (phiN N n hn).relabel RepVar.base

theorem eval_phiNRep {Q : Type v} [Fintype Q] {c : ℕ}
    (N : Multi3DFA (Fin c) Q) (n : ℕ) (hn : 0 < n) (σ : RepVar Q c n → Bool) :
    (phiNRep N n hn).eval σ = (phiN N n hn).eval (σ ∘ RepVar.base) :=
  CNF.eval_relabel RepVar.base σ (phiN N n hn)

/-- B1.1 (Minimal parent definition, `main.tex:725`): for `0 ≤ i < j < n`,
`p_{j,i} ⇔ t_{i,j} ∧ ⋀_{0 ≤ k < i} ¬t_{k,j}`. -/
@[expose] def clausesB1_1 (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (fun j ↦ i < j)).flatMap fun j ↦
      [[(RepVar.parent j i, false), (RepVar.hasTrans i j, true)]] ++
      (((List.finRange n).filter (fun k ↦ k < i)).map fun k ↦
        [(RepVar.parent j i, false), (RepVar.hasTrans k j, false)]) ++
      [[(RepVar.hasTrans i j, false)] ++
        (((List.finRange n).filter (fun k ↦ k < i)).map fun k ↦ (RepVar.hasTrans k j, true)) ++
        [(RepVar.parent j i, true)]]

/-- B1.2 (Parent monotonicity, `main.tex:726`, with boundary guard `j + 1 < n`): for
`0 ≤ k < i < j` with `j + 1 < n`, `p_{j,i} ⇒ ¬p_{j+1,k}`. -/
@[expose] def clausesB1_2 (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  (List.finRange n).flatMap fun k ↦
    ((List.finRange n).filter (fun i ↦ k < i)).flatMap fun i ↦
      ((List.finRange n).filter (fun j ↦ i < j)).flatMap fun j ↦
        if hj : j.1 + 1 < n then
          [[(RepVar.parent j i, false), (RepVar.parent ⟨j.1 + 1, hj⟩ k, false)]]
        else
          []

/-- B2.1 (Minimal letter edge definition, `main.tex:732`): for `0 ≤ i < j < n` and `a : Fin c`,
`m_{i,a,j} ⇔ e_{i,a,j} ∧ ⋀_{0 ≤ b < a} ¬e_{i,b,j}`. -/
@[expose] def clausesB2_1 (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (fun j ↦ i < j)).flatMap fun j ↦
      (List.finRange c).flatMap fun a ↦
        [[(RepVar.bfsEdge i a j, false), (RepVar.base (MinVar.edge i a j), true)]] ++
        (((List.finRange c).filter (fun b ↦ b < a)).map fun b ↦
          [(RepVar.bfsEdge i a j, false), (RepVar.base (MinVar.edge i b j), false)]) ++
        [[(RepVar.base (MinVar.edge i a j), false)] ++
          (((List.finRange c).filter (fun b ↦ b < a)).map fun b ↦
            (RepVar.base (MinVar.edge i b j), true)) ++
          [(RepVar.bfsEdge i a j, true)]]

/-- B2.2 (Sibling letter monotonicity, `main.tex:733`, with boundary guard `j + 1 < n`): for
`0 ≤ i < j` with `j + 1 < n` and `0 ≤ a < b < c`,
`p_{j,i} ∧ p_{j+1,i} ∧ m_{i,b,j} ⇒ ¬m_{i,a,j+1}`. -/
@[expose] def clausesB2_2 (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (fun j ↦ i < j)).flatMap fun j ↦
      if hj : j.1 + 1 < n then
        (List.finRange c).flatMap fun a ↦
          ((List.finRange c).filter (fun b ↦ a < b)).map fun b ↦
            [(RepVar.parent j i, false),
             (RepVar.parent ⟨j.1 + 1, hj⟩ i, false),
             (RepVar.bfsEdge i b j, false),
             (RepVar.bfsEdge i a ⟨j.1 + 1, hj⟩, false)]
      else
        []

/-- B3 (Edge consistency, `main.tex:735`): for `0 ≤ i < j < n`,
`t_{i,j} ⇔ ⋁_{0 ≤ a < c} e_{i,a,j}`. -/
@[expose] def clausesB3 (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (fun j ↦ i < j)).flatMap fun j ↦
      [[(RepVar.hasTrans i j, false)] ++
        ((List.finRange c).map fun a ↦ (RepVar.base (MinVar.edge i a j), true))] ++
      ((List.finRange c).map fun a ↦
        [(RepVar.base (MinVar.edge i a j), false), (RepVar.hasTrans i j, true)])

/-- B4 (Parent existence, repaired from `main.tex:736`): for every non-initial state `1 ≤ j < n`,
`⋁_{0 ≤ i < j} p_{j,i}`. -/
@[expose] def clausesB4 (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  ((List.finRange n).filter (fun j ↦ 0 < j.1)).map fun j ↦
    ((List.finRange n).filter (fun i ↦ i < j)).map fun i ↦ (RepVar.parent j i, true)

/-- Corrected BFS representative formula `φ^τ_n` combining B1.1, B1.2, B2.1, B2.2, B3, and B4. -/
@[expose] def phiTau (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  clausesB1_1 Q c n ++ clausesB1_2 Q c n ++ clausesB2_1 Q c n ++
    clausesB2_2 Q c n ++ clausesB3 Q c n ++ clausesB4 Q c n

/-- Canonical satisfying assignment of `φ^N_n ∧ φ^τ_n` built from a BFS-canonical separating
DFA `D`. -/
@[expose] noncomputable def repAssignmentOfDFA {Q : Type v} {c n : ℕ}
    (N : Multi3DFA (Fin c) Q) (D : DFA (Fin c) (Fin n)) : RepVar Q c n → Bool
  | .base v => assignmentOfDFA N D v
  | .hasTrans i j => Classical.propDecidable (∃ a : Fin c, D.step i a = j) |>.decide
  | .parent j i =>
      Classical.propDecidable
        ((∃ a : Fin c, D.step i a = j) ∧ ∀ k : Fin n, k < i → ∀ a : Fin c, D.step k a ≠ j)
        |>.decide
  | .bfsEdge i a j =>
      Classical.propDecidable (D.step i a = j ∧ ∀ b : Fin c, b < a → D.step i b ≠ j) |>.decide

theorem eval_phiTau_repAssignmentOfDFA {Q : Type v} {c n : ℕ} {hn : 0 < n}
    (N : Multi3DFA (Fin c) Q) {D : DFA (Fin c) (Fin n)} (hbfs : IsBFSCanonical hn D) :
    (phiTau Q c n).eval (repAssignmentOfDFA N D) = true := by
  rcases hbfs with ⟨_, p, a, hp_lt, hp_step, hp_min, ha_min, hp_mono, ha_mono⟩
  set σ := repAssignmentOfDFA N D
  have hpar_iff : ∀ j : Fin n, 0 < j.1 → ∀ i : Fin n, σ (RepVar.parent j i) = true ↔ i = p j := by
    intro j hj i
    simp only [σ, repAssignmentOfDFA, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨b, hb⟩, hmin⟩
      rcases lt_trichotomy i (p j) with hlt | rfl | hgt
      · exact absurd hb (hp_min j hj i hlt b)
      · rfl
      · exact absurd (hp_step j hj) (hmin (p j) hgt (a j))
    · rintro rfl
      exact ⟨⟨a j, hp_step j hj⟩, hp_min j hj⟩
  have hedge_iff : ∀ j : Fin n, 0 < j.1 → ∀ b : Fin c,
      σ (RepVar.bfsEdge (p j) b j) = true ↔ b = a j := by
    intro j hj b
    simp only [σ, repAssignmentOfDFA, decide_eq_true_eq]
    constructor
    · rintro ⟨hb, hmin⟩
      rcases lt_trichotomy b (a j) with hlt | rfl | hgt
      · exact absurd hb (ha_min j hj b hlt)
      · rfl
      · exact absurd (hp_step j hj) (hmin (a j) hgt)
    · rintro rfl
      exact ⟨hp_step j hj, ha_min j hj⟩
  have hB1_1 : (clausesB1_1 Q c n).eval σ = true := by
    simp only [clausesB1_1, CNF.eval_flatMap_eq_true_iff, CNF.eval_append, CNF.eval_map_eq_true_iff,
      CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, List.mem_finRange,
      List.mem_filter, true_and, decide_eq_true_eq, forall_const, Clause.eval_eq_true_iff,
      List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_map, or_false]
    intro i j _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hpi : σ (RepVar.parent j i) = true
      · simp only [σ, repAssignmentOfDFA, decide_eq_true_eq] at hpi
        exact ⟨(RepVar.hasTrans i j, true), Or.inr rfl, by simp [σ, repAssignmentOfDFA, hpi.1]⟩
      · exact ⟨(RepVar.parent j i, false), Or.inl rfl, Bool.eq_false_iff.mpr hpi⟩
    · intro k hki
      by_cases hpi : σ (RepVar.parent j i) = true
      · simp only [σ, repAssignmentOfDFA, decide_eq_true_eq] at hpi
        refine ⟨(RepVar.hasTrans k j, false), Or.inr rfl, ?_⟩
        simp only [σ, repAssignmentOfDFA, decide_eq_false_iff_not, not_exists]
        exact hpi.2 k hki
      · exact ⟨(RepVar.parent j i, false), Or.inl rfl, Bool.eq_false_iff.mpr hpi⟩
    · by_cases htr : ∃ b, D.step i b = j
      · by_cases hmin : ∀ k : Fin n, k < i → ∀ b, D.step k b ≠ j
        · refine ⟨(RepVar.parent j i, true), Or.inr rfl, ?_⟩
          simp only [σ, repAssignmentOfDFA, decide_eq_true_eq]
          exact ⟨htr, hmin⟩
        · push Not at hmin
          rcases hmin with ⟨k, hki, b, hkb⟩
          refine ⟨(RepVar.hasTrans k j, true), Or.inl (Or.inr ⟨k, hki, rfl⟩), ?_⟩
          simp only [σ, repAssignmentOfDFA, decide_eq_true_eq]
          exact ⟨b, hkb⟩
      · refine ⟨(RepVar.hasTrans i j, false), Or.inl (Or.inl rfl), ?_⟩
        simp [σ, repAssignmentOfDFA, htr]
  have hB1_2 : (clausesB1_2 Q c n).eval σ = true := by
    simp only [clausesB1_2, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, List.mem_filter,
      true_and, decide_eq_true_eq, forall_const]
    intro k i hki j hij
    split_ifs with hj
    · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff,
        List.mem_cons, List.not_mem_nil, or_false]
      have hj0 : 0 < j.1 := by have : k.1 < i.1 := hki; have : i.1 < j.1 := hij; omega
      have hj1 : 0 < (⟨j.1 + 1, hj⟩ : Fin n).1 := Nat.succ_pos j.1
      by_cases hp1 : σ (RepVar.parent j i) = true
      · have hip : i = p j := (hpar_iff j hj0 i).mp hp1
        refine ⟨(RepVar.parent ⟨j.1 + 1, hj⟩ k, false), Or.inr rfl, ?_⟩
        apply Bool.eq_false_iff.mpr
        intro hp2
        have hkp : k = p ⟨j.1 + 1, hj⟩ := (hpar_iff ⟨j.1 + 1, hj⟩ hj1 k).mp hp2
        have hle := hp_mono j hj hj0
        rw [← hip, ← hkp] at hle
        exact not_le_of_gt hki hle
      · exact ⟨(RepVar.parent j i, false), Or.inl rfl, Bool.eq_false_iff.mpr hp1⟩
    · exact CNF.eval_nil σ
  have hB2_1 : (clausesB2_1 Q c n).eval σ = true := by
    simp only [clausesB2_1, CNF.eval_flatMap_eq_true_iff, CNF.eval_append, CNF.eval_map_eq_true_iff,
      CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, List.mem_finRange,
      List.mem_filter, true_and, decide_eq_true_eq, forall_const, Clause.eval_eq_true_iff,
      List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_map, or_false]
    intro i j _ x
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hm : σ (RepVar.bfsEdge i x j) = true
      · simp only [σ, repAssignmentOfDFA, decide_eq_true_eq] at hm
        refine ⟨(RepVar.base (MinVar.edge i x j), true), Or.inr rfl, ?_⟩
        exact (assignmentOfDFA_edge_eq_true_iff N D i x j).mpr hm.1
      · exact ⟨(RepVar.bfsEdge i x j, false), Or.inl rfl, Bool.eq_false_iff.mpr hm⟩
    · intro b hbx
      by_cases hm : σ (RepVar.bfsEdge i x j) = true
      · simp only [σ, repAssignmentOfDFA, decide_eq_true_eq] at hm
        refine ⟨(RepVar.base (MinVar.edge i b j), false), Or.inr rfl, ?_⟩
        exact (assignmentOfDFA_edge_eq_false_iff N D i b j).mpr (hm.2 b hbx)
      · exact ⟨(RepVar.bfsEdge i x j, false), Or.inl rfl, Bool.eq_false_iff.mpr hm⟩
    · by_cases hst : D.step i x = j
      · by_cases hmin : ∀ b : Fin c, b < x → D.step i b ≠ j
        · refine ⟨(RepVar.bfsEdge i x j, true), Or.inr rfl, ?_⟩
          simp only [σ, repAssignmentOfDFA, decide_eq_true_eq]
          exact ⟨hst, hmin⟩
        · push Not at hmin
          rcases hmin with ⟨b, hbx, hbst⟩
          refine ⟨(RepVar.base (MinVar.edge i b j), true),
            Or.inl (Or.inr ⟨b, hbx, rfl⟩), ?_⟩
          exact (assignmentOfDFA_edge_eq_true_iff N D i b j).mpr hbst
      · refine ⟨(RepVar.base (MinVar.edge i x j), false), Or.inl (Or.inl rfl), ?_⟩
        exact (assignmentOfDFA_edge_eq_false_iff N D i x j).mpr hst
  have hB2_2 : (clausesB2_2 Q c n).eval σ = true := by
    simp only [clausesB2_2, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, List.mem_filter,
      true_and, decide_eq_true_eq, forall_const]
    intro i j hij
    split_ifs with hj
    · simp only [CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_finRange,
        List.mem_filter, true_and, decide_eq_true_eq, forall_const, Clause.eval_eq_true_iff,
        List.mem_cons, List.not_mem_nil, or_false]
      intro x y hxy
      have hj0 : 0 < j.1 := by have : i.1 < j.1 := hij; omega
      have hj1 : 0 < (⟨j.1 + 1, hj⟩ : Fin n).1 := Nat.succ_pos j.1
      by_cases hp1 : σ (RepVar.parent j i) = true
      · by_cases hp2 : σ (RepVar.parent ⟨j.1 + 1, hj⟩ i) = true
        · by_cases hm1 : σ (RepVar.bfsEdge i y j) = true
          · refine ⟨(RepVar.bfsEdge i x ⟨j.1 + 1, hj⟩, false), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
            apply Bool.eq_false_iff.mpr
            intro hm2
            have hi1 : i = p j := (hpar_iff j hj0 i).mp hp1
            have hi2 : i = p ⟨j.1 + 1, hj⟩ := (hpar_iff ⟨j.1 + 1, hj⟩ hj1 i).mp hp2
            have hp_eq : p j = p ⟨j.1 + 1, hj⟩ := hi1.symm.trans hi2
            have hy_eq : y = a j := (hedge_iff j hj0 y).mp (hi1 ▸ hm1)
            have hx_eq : x = a ⟨j.1 + 1, hj⟩ := (hedge_iff ⟨j.1 + 1, hj⟩ hj1 x).mp (hi2 ▸ hm2)
            have hlt := ha_mono j hj hj0 hp_eq
            rw [← hy_eq, ← hx_eq] at hlt
            exact not_lt_of_gt hxy hlt
          · exact ⟨(RepVar.bfsEdge i y j, false), Or.inr (Or.inr (Or.inl rfl)),
              Bool.eq_false_iff.mpr hm1⟩
        · exact ⟨(RepVar.parent ⟨j.1 + 1, hj⟩ i, false), Or.inr (Or.inl rfl),
            Bool.eq_false_iff.mpr hp2⟩
      · exact ⟨(RepVar.parent j i, false), Or.inl rfl, Bool.eq_false_iff.mpr hp1⟩
    · exact CNF.eval_nil σ
  have hB3 : (clausesB3 Q c n).eval σ = true := by
    simp only [clausesB3, CNF.eval_flatMap_eq_true_iff, CNF.eval_append, CNF.eval_map_eq_true_iff,
      CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, List.mem_finRange,
      List.mem_filter, true_and, decide_eq_true_eq, forall_const, Clause.eval_eq_true_iff,
      List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_map, or_false]
    intro i j _
    constructor
    · by_cases htr : ∃ b : Fin c, D.step i b = j
      · rcases htr with ⟨b, hb⟩
        refine ⟨(RepVar.base (MinVar.edge i b j), true), Or.inr ⟨b, rfl⟩, ?_⟩
        exact (assignmentOfDFA_edge_eq_true_iff N D i b j).mpr hb
      · refine ⟨(RepVar.hasTrans i j, false), Or.inl rfl, ?_⟩
        simp [σ, repAssignmentOfDFA, htr]
    · intro b
      by_cases hb : D.step i b = j
      · refine ⟨(RepVar.hasTrans i j, true), Or.inr rfl, ?_⟩
        simp only [σ, repAssignmentOfDFA, decide_eq_true_eq]
        exact ⟨b, hb⟩
      · refine ⟨(RepVar.base (MinVar.edge i b j), false), Or.inl rfl, ?_⟩
        exact (assignmentOfDFA_edge_eq_false_iff N D i b j).mpr hb
  have hB4 : (clausesB4 Q c n).eval σ = true := by
    simp only [clausesB4, CNF.eval_map_eq_true_iff, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Clause.eval_eq_true_iff, List.mem_map]
    intro j hj
    exact ⟨(RepVar.parent j (p j), true), ⟨p j, hp_lt j hj, rfl⟩,
      (hpar_iff j hj (p j)).mpr rfl⟩
  simp only [phiTau, CNF.eval_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hB1_1, hB1_2⟩, hB2_1⟩, hB2_2⟩, hB3⟩, hB4⟩

/-- **Theorem 5** (Appendix B.2, `main.tex:740-743`): For `c > 0` (`main.tex:695`) and `n > 0`
(`main.tex:638, 643`), `φ^N_n ∧ φ^τ_n` is satisfiable if and only if there exists a complete
separating DFA for `N` with `n` states. -/
theorem phiNRep_and_phiTau_satisfiable_iff {Q : Type v} [Fintype Q] {c n : ℕ}
    (hc : 0 < c) (hn : 0 < n) (N : Multi3DFA (Fin c) Q) :
    (phiNRep N n hn ++ phiTau Q c n).Satisfiable ↔
      ∃ D : DFA (Fin c) (Fin n), N.IsSeparatingDFA D := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true, phiNRep, CNF.eval_relabel] at hσ
    exact ⟨extractDFA hn (σ ∘ RepVar.base), extractDFA_isSeparatingDFA hσ.1⟩
  · rintro ⟨D, hD⟩
    rcases exists_reachable_dfa_same_accepts hc hn D with ⟨Dr, hreach, hacc⟩
    rcases exists_bfsCanonical_of_reachable hc hn Dr hreach with ⟨e, hbfs⟩
    let D' := DFA.reindex e Dr
    have hsep' : N.IsSeparatingDFA D' := by
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · rw [DFA.accepts_reindex, hacc]; exact hD.1 w hw
      · rw [DFA.accepts_reindex, hacc]; exact hD.2 w hw
    refine ⟨repAssignmentOfDFA N D', ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true, phiNRep, CNF.eval_relabel]
    have hcomp : repAssignmentOfDFA N D' ∘ RepVar.base = assignmentOfDFA N D' := by
      funext v; rfl
    rw [hcomp]
    exact ⟨eval_phiN_assignmentOfDFA hbfs.1 hsep', eval_phiTau_repAssignmentOfDFA N hbfs⟩

/-- Companion statement of Theorem 5 for a sample `S` when `N` recognises `S`. -/
theorem phiNRep_and_phiTau_satisfiable_iff_sample {Q : Type v} [Fintype Q] {c n : ℕ}
    (hc : 0 < c) (hn : 0 < n) {N : Multi3DFA (Fin c) Q} {S : LabelledSample (Fin c)}
    (hN : N.Recognises S) :
    (phiNRep N n hn ++ phiTau Q c n).Satisfiable ↔
      ∃ D : DFA (Fin c) (Fin n), IsSeparatingDFA S D := by
  rw [phiNRep_and_phiTau_satisfiable_iff hc hn N]
  simp only [Multi3DFA.isSeparatingDFA_iff_of_recognises hN]

/-! ### Clause-Count Bound for `φ^τ_n` (`main.tex:745`) -/

private theorem length_flatMap_le_aux {ι β : Type*} (l : List ι) (f : ι → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := hB x List.mem_cons_self
    have hxs := ih (fun y hy ↦ hB y (List.mem_cons_of_mem x hy))
    linarith

/-- Explicit clause-count bound matching `main.tex:745`:
`|φ^τ_n| = O(n^3 + n^2 · c^2)` whenever `c > 0` and `n > 0`. -/
theorem phiTau_length_le (Q : Type v) {c n : ℕ} (hc : 0 < c) (hn : 0 < n) :
    (phiTau Q c n).length ≤ 3 * n ^ 3 + 5 * n ^ 2 * c ^ 2 := by
  have hB1_1 : (clausesB1_1 Q c n).length ≤ n ^ 3 := by
    unfold clausesB1_1
    refine le_trans (length_flatMap_le_aux _ _ (n * n) ?_) ?_
    · intro i _
      refine le_trans (length_flatMap_le_aux _ _ n ?_) ?_
      · intro j hj
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
        have hsub : ((List.finRange n).filter (fun k ↦ k < i)).length ≤ i.1 := by
          have hnd : ((List.finRange n).filter (fun k ↦ k < i)).Nodup :=
            (List.nodup_finRange n).filter _
          have hcard : ((List.finRange n).filter (fun k ↦ k < i)).length =
              (((List.finRange n).filter (fun k ↦ k < i)).toFinset).card :=
            (List.toFinset_card_of_nodup hnd).symm
          rw [hcard]
          have hle : (((List.finRange n).filter (fun k ↦ k < i)).toFinset).card ≤
              (Finset.range i.1).card := by
            refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
            · intro k hk
              simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange,
                true_and, decide_eq_true_eq] at hk
              exact Finset.mem_range.mpr hk
            · intro k₁ _ k₂ _ h; exact Fin.ext h
          simpa only [Finset.card_range] using hle
        have hij : i.1 < j.1 := hj
        have hjn : j.1 < n := j.2
        omega
      · exact Nat.mul_le_mul_right n
          (le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
    · rw [List.length_finRange]; nlinarith
  have hB1_2 : (clausesB1_2 Q c n).length ≤ n ^ 3 := by
    unfold clausesB1_2
    refine le_trans (length_flatMap_le_aux _ _ (n * n) ?_) ?_
    · intro k _
      refine le_trans (length_flatMap_le_aux _ _ n ?_) ?_
      · intro i _
        refine le_trans (length_flatMap_le_aux _ _ 1 ?_) ?_
        · intro j _; split_ifs <;> simp
        · rw [mul_one]
          exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
      · exact Nat.mul_le_mul_right n
          (le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
    · rw [List.length_finRange]; nlinarith
  have hB2_1 : (clausesB2_1 Q c n).length ≤ 2 * n ^ 2 * c ^ 2 := by
    unfold clausesB2_1
    refine le_trans (length_flatMap_le_aux _ _ (n * (c * (2 * c))) ?_) ?_
    · intro i _
      refine le_trans (length_flatMap_le_aux _ _ (c * (2 * c)) ?_) ?_
      · intro j _
        refine le_trans (length_flatMap_le_aux _ _ (2 * c) ?_) ?_
        · intro a _
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
          have hsub : ((List.finRange c).filter (fun b ↦ b < a)).length ≤ c - 1 := by
            have hnd : ((List.finRange c).filter (fun b ↦ b < a)).Nodup :=
              (List.nodup_finRange c).filter _
            have hcard := (List.toFinset_card_of_nodup hnd).symm
            rw [hcard]
            have hle : (((List.finRange c).filter (fun b ↦ b < a)).toFinset).card ≤
                (Finset.range a.1).card := by
              refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
              · intro b hb
                simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange,
                  true_and, decide_eq_true_eq] at hb
                exact Finset.mem_range.mpr hb
              · intro b₁ _ b₂ _ h; exact Fin.ext h
            rw [Finset.card_range] at hle
            have ha := a.2
            omega
          omega
        · rw [List.length_finRange]
      · exact Nat.mul_le_mul_right _
          (le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
    · rw [List.length_finRange]; nlinarith
  have hB2_2 : (clausesB2_2 Q c n).length ≤ n ^ 2 * c ^ 2 := by
    unfold clausesB2_2
    refine le_trans (length_flatMap_le_aux _ _ (n * (c * c)) ?_) ?_
    · intro i _
      refine le_trans (length_flatMap_le_aux _ _ (c * c) ?_) ?_
      · intro j _
        split_ifs
        · refine le_trans (length_flatMap_le_aux _ _ c ?_) ?_
          · intro a _
            rw [List.length_map]
            exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
          · rw [List.length_finRange]
        · exact Nat.zero_le _
      · exact Nat.mul_le_mul_right _
          (le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
    · rw [List.length_finRange]; nlinarith
  have hB3 : (clausesB3 Q c n).length ≤ 2 * n ^ 2 * c ^ 2 := by
    unfold clausesB3
    refine le_trans (length_flatMap_le_aux _ _ (n * (c + 1)) ?_) ?_
    · intro i _
      refine le_trans (length_flatMap_le_aux _ _ (c + 1) ?_) ?_
      · intro j _
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_finRange]
        omega
      · exact Nat.mul_le_mul_right _
          (le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
    · rw [List.length_finRange]
      have hc1 : 1 ≤ c := hc
      have hc_le : c + 1 ≤ 2 * c ^ 2 := by nlinarith
      have h1 : n * (n * (c + 1)) = n ^ 2 * (c + 1) := by ring
      calc n * (n * (c + 1)) = n ^ 2 * (c + 1) := h1
        _ ≤ n ^ 2 * (2 * c ^ 2) := Nat.mul_le_mul_left _ hc_le
        _ = 2 * n ^ 2 * c ^ 2 := by ring
  have hB4 : (clausesB4 Q c n).length ≤ n ^ 3 := by
    rw [clausesB4, List.length_map]
    have h1 := le_trans (List.length_filter_le (fun j : Fin n ↦ decide (0 < j.1))
      (List.finRange n)) (by rw [List.length_finRange])
    have hn1 : 1 ≤ n := hn
    have hn3 : n ≤ n ^ 3 := by nlinarith
    exact le_trans h1 hn3
  simp only [phiTau, List.length_append]
  linarith

/-! ### Formal Refutation of the Literal B4 Formulation (`main.tex:736`) -/

/-- Literal B4 constraint as written at `main.tex:736`: for each `0 ≤ i < n`,
`⋁_{0 ≤ j < i} p_{j,i}`. Including `i = 0` inserts an empty clause `[]`. -/
@[expose] def clausesB4Literal (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  (List.finRange n).map fun i ↦
    ((List.finRange n).filter (fun j ↦ j < i)).map fun j ↦ (RepVar.parent j i, true)

/-- Literal BFS formula `φ^τ_n` with `clausesB4Literal` in place of `clausesB4`. -/
@[expose] def phiTauLiteral (Q : Type v) (c n : ℕ) : CNF (RepVar Q c n) :=
  clausesB1_1 Q c n ++ clausesB1_2 Q c n ++ clausesB2_1 Q c n ++
    clausesB2_2 Q c n ++ clausesB3 Q c n ++ clausesB4Literal Q c n

/-- Disproof of the literal B4 formulation (`main.tex:736`): for every `n > 0`, `c`, and `N`,
`φ^N_n ∧ φ^τ_{n, literal}` is unsatisfiable because `i = 0` generates the empty disjunction. -/
theorem phiTauLiteral_unsatisfiable {Q : Type v} [Fintype Q] {c n : ℕ} (hn : 0 < n)
    (N : Multi3DFA (Fin c) Q) :
    ¬ (phiNRep N n hn ++ phiTauLiteral Q c n).Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hmem : ([] : Clause (RepVar Q c n)) ∈ phiNRep N n hn ++ phiTauLiteral Q c n := by
    refine List.mem_append_right _ (List.mem_append_right _ ?_)
    rw [clausesB4Literal, List.mem_map]
    refine ⟨⟨0, hn⟩, List.mem_finRange _, ?_⟩
    have hempty : (List.finRange n).filter (fun j : Fin n ↦ j < ⟨0, hn⟩) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j _
      simp [Fin.lt_def]
    rw [hempty, List.map_nil]
  have hcl := (CNF.eval_eq_true_iff σ _).mp hσ [] hmem
  rw [Clause.eval_nil] at hcl
  cases hcl

/-- Concrete non-vacuous counterexample witnessing the literal B4 defect (`main.tex:736`): on the
single-word sample `S = ({[]}, ∅)` over `Fin 1`, a 1-state separating DFA exists, yet the literal
`φ^N_1 ∧ φ^τ_{1, literal}` is unsatisfiable. -/
theorem phiTauLiteral_counterexample :
    let S : LabelledSample (Fin 1) := ⟨{[]}, ∅, Finset.disjoint_empty_right _⟩
    let M : Partial3DFA (Fin 1) Unit := ⟨(), fun _ _ ↦ none, fun _ ↦ .accept⟩
    let N := Multi3DFA.ofPartial3DFA M
    N.Recognises S ∧
    (∃ D : DFA (Fin 1) (Fin 1), N.IsSeparatingDFA D) ∧
    ¬ (phiNRep N 1 Nat.one_pos ++ phiTauLiteral Unit 1 1).Satisfiable := by
  intro S M N
  have hM : M.Recognises S := by
    intro w
    cases w with
    | nil =>
      rw [Partial3DFA.classify_nil]
      exact ((LabelledSample.classify_eq_accept_iff S []).mpr (by simp [S])).symm
    | cons a w =>
      rw [Partial3DFA.classify_cons]
      have hne : a :: w ≠ [] := List.cons_ne_nil a w
      exact ((LabelledSample.classify_eq_dontCare_iff S (a :: w)).mpr (by simp [S, hne])).symm
  have hrec : N.Recognises S := (Multi3DFA.ofPartial3DFA_recognises_iff M S).mpr hM
  refine ⟨hrec, ?_, phiTauLiteral_unsatisfiable Nat.one_pos N⟩
  refine ⟨⟨fun _ _ ↦ 0, 0, Set.univ⟩, ?_⟩
  rw [Multi3DFA.isSeparatingDFA_iff_of_recognises hrec]
  exact ⟨fun _ _ ↦ trivial, fun u hu ↦ absurd hu (Finset.notMem_empty u)⟩

end Papers.arxiv_2405_18871
