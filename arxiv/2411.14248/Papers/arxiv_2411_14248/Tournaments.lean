module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Javier-Nol, Christian Rubio-Montiel,
   Ingrid Torres-Ramos, "The dib-chromatic number of digraphs", arXiv:2411.14248,
   https://arxiv.org/abs/2411.14248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_14248.Basic
public import «Papers».arxiv_2411_14248.Bounds
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.CliqueCover
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Mathlib.Data.ZMod.Basic

/-!
# Section 3: The `dib`-Chromatic Number on Tournaments

This module formalizes Section 3 (*On tournaments*) of Nahid Javier-Nol, Christian Rubio-Montiel,
and Ingrid Torres-Ramos, *"The dib-chromatic number of digraphs"* (`arXiv:2411.14248v1`):

- **Corollary 7 (`\label{cor7}`)**: For every finite transitive tournament `T` of order `n`,
  `dib(T) = ⌈n / 2⌉` (`IsTournament.dib_eq_ceil_div_two_of_isTrans`,
  `IsTournament.dib_real_eq_ceil_div_two_of_isTrans`).
- **Corollary 8 (`\label{cor8}`)**: For every finite tournament `T` of order `n`,
  `n ≤ 2 * dc(T) * dib(T)`. Since the paper's proof invokes Equation (`\label{eq3}`)—which is
  false for induced subdigraphs in general—we prove the transitive-subtournament lower bound
  `⌈|S| / 2⌉ ≤ dib(T)` unconditionally for `|S| ≤ 4`
  (`IsTournament.ceil_div_two_le_dib_of_isAcyclic_induce_le_four`), deduce Corollary 8
  unconditionally whenever `A(T) ≤ 4`
  (`IsTournament.le_two_mul_chromaticNumber_mul_dib_of_mais_le_four`),
  and prove the general deduction from the transitive-subtournament bound
  (`IsTournament.le_two_mul_chromaticNumber_mul_dib_of_subtournament_bound`).
- **Circulant digraphs & Corollaries 9 and 10 (`\label{cor9}`, `\label{cor10}`)**: Definition of
  the circulant digraph `circulantDigraph n J` on `ZMod n` (with canonical isomorphism
  `circulantDigraphIsoCayley` to `Digraph.cayley`), `dib(C⃗_{2m+1}({1,…,m})) = m + 1`
  (`dib_circulantDigraph_tournament`), and `dib(C⃗_n({1,…,k})) = k + 1` for `n ≥ 4` and
  `1 ≤ k ≤ ⌊(n - 2) / 2⌋` (`dib_circulantDigraph_interval`).
- **Strongly connected components**: The condensation `T.condensation` of a tournament `T` is a
  transitive tournament (`IsTournament.isTournament_condensation`,
  `IsTournament.isTrans_condensation`), `T` contains an acyclic induced subdigraph of order
  `Nat.card T.SCC` (`IsTournament.exists_isAcyclic_induce_sccCard`), and `⌈k / 2⌉ ≤ dib(T)` holds
  for `k ≤ 4` (`IsTournament.ceil_sccCard_div_two_le_dib_of_le_four`) as well as under the
  transitive-subtournament bound
  (`IsTournament.ceil_sccCard_div_two_le_dib_of_subtournament_bound`).
- **Hero tournaments**: Definition of a hero tournament (`IsHero`) and the linear-order bound
  `dib(D) = Θ(n)` on `H`-free tournaments (`IsHero.dib_theta_of_subtournament_bound`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_14248

private theorem BColorable.le_dib {V : Type*} [Finite V] {D : Digraph V} {k : ℕ}
    (h : BColorable D k) : k ≤ dib D :=
  le_csSup (bddAbove_bColorable D) h

private theorem one_le_dib_of_loopless {V : Type*} [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) : 1 ≤ dib D := by
  obtain ⟨m, hm1, _, hbm⟩ :=
    exists_bColorable_le_of_acyclic (Digraph.acyclicColorable_of_finite hD)
  exact le_trans hm1 hbm.le_dib

/-! ### Transitive Tournaments (Corollary 7) -/

section TransitiveTournaments

variable {V : Type*}

/-- **Corollary 7 (`\label{cor7}`)**: For every finite transitive tournament `T` of order `n`,
`dib(T) = ⌈n / 2⌉ = (n + 1) / 2`. -/
theorem IsTournament.dib_eq_ceil_div_two_of_isTrans [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (htrans : IsTrans V T.Adj) :
    dib T = (Fintype.card V + 1) / 2 := by
  by_cases hV : IsEmpty V
  · rw [Fintype.card_eq_zero, dib_of_isEmpty]
  · rw [not_isEmpty_iff] at hV
    have hacyc : T.IsAcyclic := hT.isTrans_iff_isAcyclic.mp htrans
    have hmais : T.mais = Fintype.card V := by
      rw [← Nat.card_eq_fintype_card]
      exact T.mais_eq_natCard_iff_isAcyclic.mpr hacyc
    have hub_real := dac_le_ceil_sub_mais_div_two hT.isLoopless
    rw [hmais] at hub_real
    have hub_le : dib T ≤ (Fintype.card V + 1) / 2 := by
      have hdib_dac : (dib T : ℝ) ≤ (dac T : ℝ) := Nat.cast_le.mpr (dib_le_dac T)
      have hceil : (dib T : ℤ) ≤ Int.ceil ((Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 2) := by
        exact_mod_cast hdib_dac.trans hub_real
      rw [Int.le_ceil_iff] at hceil
      push_cast at hceil
      have hreal2 : (2 : ℝ) * (dib T : ℝ) < (Fintype.card V : ℝ) + 2 := by linarith
      have hnat : 2 * dib T < Fintype.card V + 2 := by exact_mod_cast hreal2
      omega
    obtain ⟨l, rfl⟩ := hT.isTrans_iff_exists_ofLinearOrder.mp htrans
    let _ : LinearOrder V := l
    let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
    set n := Fintype.card V
    set m := (n + 1) / 2
    have hn_pos : 0 < n := Fintype.card_pos
    have hm_pos : 0 < m := by omega
    let c : V → Fin m := fun v ↦ ⟨min (e v).1 (n - 1 - (e v).1), by omega⟩
    have hc_val (v : V) : (c v).1 = min (e v).1 (n - 1 - (e v).1) := rfl
    have hacyc_c : (Digraph.ofLinearOrder l).IsAcyclicColoring c := by
      intro i
      exact hacyc.induce {v : V | c v = i}
    have hb_c : IsBColoring (Digraph.ofLinearOrder l) c := by
      intro j
      have hcj : c (e.symm ⟨j.1, by omega⟩) = j := by
        ext; rw [hc_val, OrderIso.apply_symm_apply]; dsimp only; omega
      have hcj' : c (e.symm ⟨n - 1 - j.1, by omega⟩) = j := by
        ext; rw [hc_val, OrderIso.apply_symm_apply]; dsimp only; omega
      refine ⟨⟨e.symm ⟨j.1, by omega⟩, hcj, fun k hk ↦ ?_⟩,
        ⟨e.symm ⟨n - 1 - j.1, by omega⟩, hcj', fun k hk ↦ ?_⟩⟩
      · rw [hcj] at hk
        refine ⟨e.symm ⟨n - 1 - k.1, by omega⟩, ?_, ?_⟩
        · ext; rw [hc_val, OrderIso.apply_symm_apply]; dsimp only; omega
        · rw [Digraph.ofLinearOrder_adj, ← e.lt_iff_lt, OrderIso.apply_symm_apply,
            OrderIso.apply_symm_apply, Fin.lt_def]
          dsimp only
          have hjk : j.1 ≠ k.1 := Fin.val_ne_of_ne hk.symm
          omega
      · rw [hcj'] at hk
        refine ⟨e.symm ⟨k.1, by omega⟩, ?_, ?_⟩
        · ext; rw [hc_val, OrderIso.apply_symm_apply]; dsimp only; omega
        · rw [Digraph.ofLinearOrder_adj, ← e.lt_iff_lt, OrderIso.apply_symm_apply,
            OrderIso.apply_symm_apply, Fin.lt_def]
          dsimp only
          have hjk : j.1 ≠ k.1 := Fin.val_ne_of_ne hk.symm
          omega
    have hlb_le : m ≤ dib (Digraph.ofLinearOrder l) :=
      BColorable.le_dib ⟨c, hacyc_c, hb_c⟩
    omega

/-- **Corollary 7 (`\label{cor7}`)**: Real ceiling form `(dib(T) : ℝ) = ⌈n / 2⌉` for every finite
transitive tournament `T` of order `n`. -/
theorem IsTournament.dib_real_eq_ceil_div_two_of_isTrans [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (htrans : IsTrans V T.Adj) :
    (dib T : ℝ) = (Int.ceil ((Fintype.card V : ℝ) / 2) : ℝ) := by
  have h := IsTournament.dib_eq_ceil_div_two_of_isTrans hT htrans
  have hceil : Int.ceil ((Fintype.card V : ℝ) / 2) = ((Fintype.card V + 1) / 2 : ℕ) := by
    set q := (Fintype.card V + 1) / 2
    have h1 : 2 * q ≤ Fintype.card V + 1 := Nat.mul_div_le _ 2
    have h2 : Fintype.card V ≤ 2 * q := by omega
    have hr1 : (2 : ℝ) * (q : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by exact_mod_cast h1
    have hr2 : (Fintype.card V : ℝ) ≤ (2 : ℝ) * (q : ℝ) := by exact_mod_cast h2
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  rw [h, hceil]
  norm_cast

end TransitiveTournaments

/-! ### Transitive Subtournaments and Corollary 8 -/

section Corollary8

variable {V : Type*}

/-- Every finite tournament of order at least `3` satisfies `2 ≤ dib(T)`. -/
theorem IsTournament.two_le_dib [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hcard : 3 ≤ Fintype.card V) : 2 ≤ dib T := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hdc : 2 ≤ T.chromaticNumber
  · exact le_trans hdc (chromaticNumber_le_dib hT.isLoopless)
  · have hacyc : T.IsAcyclic :=
      Digraph.acyclicColorable_one_iff.mp
        ((T.chromaticNumber_le_iff_acyclicColorable hT.isLoopless).mp (by omega))
    have htrans : IsTrans V T.Adj := hT.isTrans_iff_isAcyclic.mpr hacyc
    rw [IsTournament.dib_eq_ceil_div_two_of_isTrans hT htrans]
    omega

/-- If `S` induces an acyclic subdigraph of a finite tournament `T` with `S.ncard ≤ 4`, then
`⌈|S| / 2⌉ ≤ dib(T)`. -/
theorem IsTournament.ceil_div_two_le_dib_of_isAcyclic_induce_le_four [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S : Set V} (_hS : (T.induce S).IsAcyclic) (hS4 : S.ncard ≤ 4) :
    (S.ncard + 1) / 2 ≤ dib T := by
  have := Fintype.ofFinite V
  by_cases hS0 : S.ncard = 0
  · rw [hS0]
    exact Nat.zero_le _
  · by_cases hS2 : S.ncard ≤ 2
    · have h1 : (S.ncard + 1) / 2 = 1 := by omega
      rw [h1]
      obtain ⟨v, _⟩ := Set.nonempty_of_ncard_ne_zero hS0
      have : Nonempty V := ⟨v⟩
      exact one_le_dib_of_loopless hT.isLoopless
    · have h2 : (S.ncard + 1) / 2 = 2 := by omega
      rw [h2]
      have hS_le : S.ncard ≤ Fintype.card V := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ S)
      exact IsTournament.two_le_dib hT (by omega)

/-- **Corollary 8 (`\label{cor8}`)**: For every finite tournament `T` of order `n` with
`A(T) ≤ 4` (in particular every tournament of order `n ≤ 4`), `n ≤ 2 * dc(T) * dib(T)`. -/
theorem IsTournament.le_two_mul_chromaticNumber_mul_dib_of_mais_le_four [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) (hmais4 : T.mais ≤ 4) :
    Fintype.card V ≤ 2 * T.chromaticNumber * dib T := by
  by_cases hV : IsEmpty V
  · rw [Fintype.card_eq_zero]; exact Nat.zero_le _
  · rw [not_isEmpty_iff] at hV
    have h1 : Fintype.card V ≤ T.chromaticNumber * T.mais :=
      natCard_le_chromaticNumber_mul_mais hT.isLoopless
    obtain ⟨S, hS_acyc, hS_card⟩ := T.exists_finset_isAcyclic_induce_card_eq_mais
    have hS_ncard : (S : Set V).ncard = T.mais := by
      rw [Set.ncard_coe_finset, hS_card]
    have hS4 : (S : Set V).ncard ≤ 4 := hS_ncard ▸ hmais4
    have h2 : (T.mais + 1) / 2 ≤ dib T := by
      rw [← hS_ncard]
      exact IsTournament.ceil_div_two_le_dib_of_isAcyclic_induce_le_four hT hS_acyc hS4
    have h3 : T.mais ≤ 2 * dib T := by omega
    calc
      Fintype.card V ≤ T.chromaticNumber * T.mais := h1
      _ ≤ T.chromaticNumber * (2 * dib T) := Nat.mul_le_mul_left _ h3
      _ = 2 * T.chromaticNumber * dib T := by ring

/-- **Corollary 8 (`\label{cor8}`, conditional on the transitive-subtournament lower bound)**:
For every finite tournament `T` of order `n` satisfying `⌈A(T) / 2⌉ ≤ dib(T)`,
`n ≤ 2 * dc(T) * dib(T)`. -/
theorem IsTournament.le_two_mul_chromaticNumber_mul_dib_of_subtournament_bound [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) (hsub : (T.mais + 1) / 2 ≤ dib T) :
    Fintype.card V ≤ 2 * T.chromaticNumber * dib T := by
  have h1 : Fintype.card V ≤ T.chromaticNumber * T.mais :=
    natCard_le_chromaticNumber_mul_mais hT.isLoopless
  have h2 : T.mais ≤ 2 * dib T := by omega
  calc
    Fintype.card V ≤ T.chromaticNumber * T.mais := h1
    _ ≤ T.chromaticNumber * (2 * dib T) := Nat.mul_le_mul_left _ h2
    _ = 2 * T.chromaticNumber * dib T := by ring

end Corollary8

/-! ### Circulant Digraphs (Corollaries 9 and 10) -/

section Circulants

/-- The **circulant digraph** `C⃗_n(J)` on `ZMod n` with connection set `J : Set (ZMod n)`,
having a directed arc `i → j` whenever `j - i ∈ J`. -/
def circulantDigraph (n : ℕ) (J : Set (ZMod n)) : Digraph (ZMod n) where
  Adj i j := j - i ∈ J

/-- Definitional unfolding of `circulantDigraph`. -/
lemma circulantDigraph_def (n : ℕ) (J : Set (ZMod n)) :
    circulantDigraph n J = ⟨fun i j ↦ j - i ∈ J⟩ := rfl

/-- Adjacency characterization for `circulantDigraph`. -/
@[simp, grind =]
theorem circulantDigraph_adj (n : ℕ) (J : Set (ZMod n)) (i j : ZMod n) :
    (circulantDigraph n J).Adj i j ↔ j - i ∈ J := .rfl

/-- Canonical digraph isomorphism between `circulantDigraph n J` and the Cayley digraph
`Digraph.cayley (Multiplicative (ZMod n)) (Multiplicative.ofAdd '' J)`. -/
def circulantDigraphIsoCayley (n : ℕ) (J : Set (ZMod n)) :
    (circulantDigraph n J).Iso
      (Digraph.cayley (Multiplicative (ZMod n)) (Multiplicative.ofAdd '' J)) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := by
    intro i j
    simp only [Digraph.cayley_adj, circulantDigraph_adj, Set.mem_image]
    constructor
    · rintro ⟨x, hxJ, hx⟩
      have hsub : j - i = x := by
        apply Multiplicative.ofAdd.injective
        simpa [sub_eq_neg_add] using hx.symm
      exact hsub ▸ hxJ
    · intro hij
      refine ⟨j - i, hij, ?_⟩
      simp [sub_eq_neg_add]

/-- Every circulant digraph `circulantDigraph n J` has out-degree and in-degree equal to the
cardinality of `J` when `0 ∉ J`. -/
theorem outDegree_inDegree_circulantDigraph {n : ℕ} [NeZero n] (J : Set (ZMod n))
    [DecidablePred (· ∈ J)] (_h0 : (0 : ZMod n) ∉ J) (i : ZMod n) :
    (circulantDigraph n J).outDegree i = (Finset.univ.filter (· ∈ J)).card ∧
      (circulantDigraph n J).inDegree i = (Finset.univ.filter (· ∈ J)).card := by
  classical
  have hout : (circulantDigraph n J).outDegree i = (Finset.univ.filter (· ∈ J)).card := by
    rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ j - i) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj] at hj ⊢
      exact hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨i + d, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj]
      simpa using hd
  have hin : (circulantDigraph n J).inDegree i = (Finset.univ.filter (· ∈ J)).card := by
    rw [Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ i - j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ sub_right_inj.mp h)
      (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj] at hj ⊢
      exact hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨i - d, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj]
      simpa using hd
  exact ⟨hout, hin⟩

/-- **Corollary 9 (`\label{cor9}`)**: For every `m ≥ 1`, the circulant tournament
`C⃗_{2m+1}({1, 2, …, m})` satisfies `dib(C⃗_{2m+1}({1, 2, …, m})) = m + 1`. -/
theorem dib_circulantDigraph_tournament (m : ℕ) (hm : 1 ≤ m) :
    let J : Set (ZMod (2 * m + 1)) := {x | 1 ≤ x.val ∧ x.val ≤ m}
    dib (circulantDigraph (2 * m + 1) J) = m + 1 := by
  classical
  intro J
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  let D := circulantDigraph (2 * m + 1) J
  have h0 : (0 : ZMod (2 * m + 1)) ∉ J := by simp [J]
  have hJ_card : (Finset.univ.filter (· ∈ J)).card = m := by
    have hbij : (Finset.univ.filter (· ∈ J)).card = (Finset.range m).card := by
      refine Finset.card_bij (fun (x : ZMod (2 * m + 1)) _ ↦ x.val - 1)
        (fun x hx ↦ ?_) (fun x hx y hy h ↦ ?_) (fun d hd ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, Set.mem_ofPred_eq] at hx
        rw [Finset.mem_range]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, Set.mem_ofPred_eq] at hx hy
        exact ZMod.val_injective _ (by omega)
      · rw [Finset.mem_range] at hd
        refine ⟨((d + 1 : ℕ) : ZMod (2 * m + 1)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, Set.mem_ofPred_eq,
            ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d + 1 < 2 * m + 1)]
          omega
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d + 1 < 2 * m + 1)]
          omega
    rwa [Finset.card_range] at hbij
  have hdeg : ∀ i : ZMod (2 * m + 1), D.outDegree i = m ∧ D.inDegree i = m := fun i ↦ by
    have h := outDegree_inDegree_circulantDigraph J h0 i
    rwa [hJ_card] at h
  have hub : dib D ≤ m + 1 := by
    have hmax_out : maxOutDegree D ≤ m := by
      rw [maxOutDegree_def, Finset.sup_le_iff]
      intro i _; exact (hdeg i).1.le
    have hmin_deg : minMaxDegree D ≤ m := le_trans (Nat.min_le_left _ _) hmax_out
    exact le_trans (dib_le_minMaxDegree_add_one D) (Nat.add_le_add_right hmin_deg 1)
  let c : ZMod (2 * m + 1) → Fin (m + 1) := fun x ↦
    if x.val = 0 then ⟨0, Nat.zero_lt_succ m⟩
    else if hxm : x.val ≤ m then ⟨x.val, by omega⟩
    else ⟨x.val - m, by have hxlt := ZMod.val_lt x; omega⟩
  have hval_nat (k : ℕ) (hk : k < 2 * m + 1) : ((k : ZMod (2 * m + 1))).val = k := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have hzero_zmod : (2 : ZMod (2 * m + 1)) * m + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * m + 1)
  have hsub_val (a b : ℕ) (ha : a < 2 * m + 1) (hb : b < 2 * m + 1) :
      (((b : ZMod (2 * m + 1)) - (a : ZMod (2 * m + 1)))).val =
        if a ≤ b then b - a else 2 * m + 1 + b - a := by
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab]
      have hcast : ((b : ZMod (2 * m + 1)) - (a : ZMod (2 * m + 1))) =
          ((b - a : ℕ) : ZMod (2 * m + 1)) := (Nat.cast_sub hab).symm
      rw [hcast, hval_nat _ (by omega)]
    · rw [ite_eq_right hab]
      have hcast : ((b : ZMod (2 * m + 1)) - (a : ZMod (2 * m + 1))) =
          ((2 * m + 1 + b - a : ℕ) : ZMod (2 * m + 1)) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linear_combination -hzero_zmod
      rw [hcast, hval_nat _ (by omega)]
  have hc_zero : c 0 = ⟨0, Nat.zero_lt_succ m⟩ := by simp [c]
  have hc_low (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
      c (r : ZMod (2 * m + 1)) = ⟨r, by omega⟩ := by
    have hv : ((r : ZMod (2 * m + 1))).val = r := hval_nat r (by omega)
    dsimp only [c]
    rw [ite_eq_right (by omega), dite_eq_left (by omega)]
    exact Fin.ext hv
  have hc_high (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
      c ((m + r : ℕ) : ZMod (2 * m + 1)) = ⟨r, by omega⟩ := by
    have hv : (((m + r : ℕ) : ZMod (2 * m + 1))).val = m + r := hval_nat (m + r) (by omega)
    dsimp only [c]
    rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    ext
    dsimp only
    omega
  have hacyc : D.IsAcyclicColoring c := by
    intro col
    by_cases hcol0 : col.1 = 0
    · intro x hx
      have hsing : ∀ a b : {z : ZMod (2 * m + 1) | c z = col}, a = b := by
        intro a b
        have ha0 : a.1.val = 0 := by
          by_contra hne
          have ha_lt := a.1.val_lt
          have hva : (c a.1).1 ≠ 0 := by
            dsimp only [c]; split_ifs with h1 h2
            · exact False.elim (hne h1)
            · omega
            · dsimp only; omega
          exact hva ((congrArg Fin.val a.2).trans hcol0)
        have hb0 : b.1.val = 0 := by
          by_contra hne
          have hb_lt := b.1.val_lt
          have hvb : (c b.1).1 ≠ 0 := by
            dsimp only [c]; split_ifs with h1 h2
            · exact False.elim (hne h1)
            · omega
            · dsimp only; omega
          exact hvb ((congrArg Fin.val b.2).trans hcol0)
        exact Subtype.ext (ZMod.val_injective _ (ha0.trans hb0.symm))
      obtain ⟨y, hadj, _⟩ := TransGen.head'_iff.mp hx
      have heq := hsing x y
      subst heq
      rw [Digraph.induce_adj] at hadj
      simp only [D, circulantDigraph_adj, sub_self, J, Set.mem_ofPred_eq, ZMod.val_zero] at hadj
      omega
    · have hmem_cases : ∀ x : ZMod (2 * m + 1), c x = col →
          x = (col.1 : ZMod (2 * m + 1)) ∨ x = ((m + col.1 : ℕ) : ZMod (2 * m + 1)) := by
        intro x hx
        have hx_lt := x.val_lt
        have hval_eq : (c x).1 = col.1 := congrArg Fin.val hx
        dsimp only [c] at hval_eq
        split_ifs at hval_eq with h1 h2
        · exfalso; exact hcol0 (hval_eq.symm)
        · left; apply ZMod.val_injective; rw [hval_nat _ (by omega)]; exact hval_eq
        · right; apply ZMod.val_injective; rw [hval_nat _ (by omega)]; dsimp only at hval_eq; omega
      have harc_dir : ∀ a b : {z : ZMod (2 * m + 1) | c z = col},
          (D.induce {z : ZMod (2 * m + 1) | c z = col}).Adj a b →
          a.1 = (col.1 : ZMod (2 * m + 1)) ∧ b.1 = ((m + col.1 : ℕ) : ZMod (2 * m + 1)) := by
        intro a b hadj
        rw [Digraph.induce_adj] at hadj
        rcases hmem_cases a.1 a.2 with ha1 | ha2 <;> rcases hmem_cases b.1 b.2 with hb1 | hb2
        · simp only [D, circulantDigraph_adj, ha1, hb1, sub_self, J, Set.mem_ofPred_eq,
            ZMod.val_zero] at hadj
          omega
        · exact ⟨ha1, hb2⟩
        · simp only [D, circulantDigraph_adj, ha2, hb1, J, Set.mem_ofPred_eq] at hadj
          rw [hsub_val (m + col.1) col.1 (by omega) (by omega), ite_eq_right (by omega)] at hadj
          omega
        · simp only [D, circulantDigraph_adj, ha2, hb2, sub_self, J, Set.mem_ofPred_eq,
            ZMod.val_zero] at hadj
          omega
      intro x hx
      obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
      obtain ⟨hx_low, hy_high⟩ := harc_dir x y hxy
      rcases reflTransGen_iff_eq_or_transGen.mp hyx with rfl | hyx'
      · rw [hx_low] at hy_high
        have hval_eq := congrArg ZMod.val hy_high
        rw [hval_nat _ (by omega), hval_nat _ (by omega)] at hval_eq
        omega
      · obtain ⟨z, hyz, _⟩ := TransGen.head'_iff.mp hyx'
        obtain ⟨hy_low, _⟩ := harc_dir y z hyz
        rw [hy_low] at hy_high
        have hval_eq := congrArg ZMod.val hy_high
        rw [hval_nat _ (by omega), hval_nat _ (by omega)] at hval_eq
        omega
  have hb : IsBColoring D c := by
    intro r
    by_cases hr0 : r.1 = 0
    · have hr_eq : r = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hr0
      rw [hr_eq]
      refine ⟨⟨0, hc_zero, fun s hs ↦ ?_⟩, ⟨0, hc_zero, fun s hs ↦ ?_⟩⟩
      · rw [hc_zero] at hs
        have hs_pos : 1 ≤ s.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs)
        have hs_le : s.1 ≤ m := by omega
        refine ⟨(s.1 : ZMod (2 * m + 1)), hc_low s.1 hs_pos hs_le, ?_⟩
        simp only [D, circulantDigraph_adj, sub_zero, J, Set.mem_ofPred_eq,
          hval_nat s.1 (by omega)]
        exact ⟨hs_pos, hs_le⟩
      · rw [hc_zero] at hs
        have hs_pos : 1 ≤ s.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs)
        have hs_le : s.1 ≤ m := by omega
        refine ⟨((m + s.1 : ℕ) : ZMod (2 * m + 1)), hc_high s.1 hs_pos hs_le, ?_⟩
        simp only [D, circulantDigraph_adj, zero_sub, J, Set.mem_ofPred_eq]
        have hneg : (-((m + s.1 : ℕ) : ZMod (2 * m + 1))).val = m + 1 - s.1 := by
          have hcast : (-((m + s.1 : ℕ) : ZMod (2 * m + 1))) =
              ((m + 1 - s.1 : ℕ) : ZMod (2 * m + 1)) := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            linear_combination -hzero_zmod
          rw [hcast, hval_nat _ (by omega)]
        rw [hneg]; omega
    · have hr_pos : 1 ≤ r.1 := Nat.pos_of_ne_zero hr0
      have hr_le : r.1 ≤ m := by omega
      refine ⟨⟨((m + r.1 : ℕ) : ZMod (2 * m + 1)), hc_high r.1 hr_pos hr_le, fun s hs ↦ ?_⟩,
        ⟨(r.1 : ZMod (2 * m + 1)), hc_low r.1 hr_pos hr_le, fun s hs ↦ ?_⟩⟩
      · rw [hc_high r.1 hr_pos hr_le] at hs
        by_cases hs0 : s.1 = 0
        · have hs_eq : s = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hs0
          rw [hs_eq]
          refine ⟨0, hc_zero, ?_⟩
          simp only [D, circulantDigraph_adj, zero_sub, J, Set.mem_ofPred_eq]
          have hneg : (-((m + r.1 : ℕ) : ZMod (2 * m + 1))).val = m + 1 - r.1 := by
            have hcast : (-((m + r.1 : ℕ) : ZMod (2 * m + 1))) =
                ((m + 1 - r.1 : ℕ) : ZMod (2 * m + 1)) := by
              rw [Nat.cast_sub (by omega)]
              push_cast
              linear_combination -hzero_zmod
            rw [hcast, hval_nat _ (by omega)]
          rw [hneg]; omega
        · have hs_pos : 1 ≤ s.1 := Nat.pos_of_ne_zero hs0
          have hs_le : s.1 ≤ m := by omega
          have hsr : s.1 ≠ r.1 := Fin.val_ne_of_ne hs
          by_cases hlt : s.1 < r.1
          · refine ⟨(s.1 : ZMod (2 * m + 1)), hc_low s.1 hs_pos hs_le, ?_⟩
            simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq]
            rw [hsub_val (m + r.1) s.1 (by omega) (by omega), ite_eq_right (by omega)]
            omega
          · refine ⟨((m + s.1 : ℕ) : ZMod (2 * m + 1)), hc_high s.1 hs_pos hs_le, ?_⟩
            simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq]
            rw [hsub_val (m + r.1) (m + s.1) (by omega) (by omega), ite_eq_left (by omega)]
            omega
      · rw [hc_low r.1 hr_pos hr_le] at hs
        by_cases hs0 : s.1 = 0
        · have hs_eq : s = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hs0
          rw [hs_eq]
          refine ⟨0, hc_zero, ?_⟩
          simp only [D, circulantDigraph_adj, sub_zero, J, Set.mem_ofPred_eq,
            hval_nat r.1 (by omega)]
          omega
        · have hs_pos : 1 ≤ s.1 := Nat.pos_of_ne_zero hs0
          have hs_le : s.1 ≤ m := by omega
          have hsr : s.1 ≠ r.1 := Fin.val_ne_of_ne hs
          by_cases hlt : s.1 < r.1
          · refine ⟨(s.1 : ZMod (2 * m + 1)), hc_low s.1 hs_pos hs_le, ?_⟩
            simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq]
            rw [hsub_val s.1 r.1 (by omega) (by omega), ite_eq_left (by omega)]
            omega
          · refine ⟨((m + s.1 : ℕ) : ZMod (2 * m + 1)), hc_high s.1 hs_pos hs_le, ?_⟩
            simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq]
            rw [hsub_val (m + s.1) r.1 (by omega) (by omega), ite_eq_right (by omega)]
            omega
  exact le_antisymm hub (BColorable.le_dib ⟨c, hacyc, hb⟩)

/-- **Corollary 10 (`\label{cor10}`)**: For every `n ≥ 4` and `1 ≤ k ≤ ⌊(n - 2) / 2⌋`, the
circulant digraph `C⃗_n({1, 2, …, k})` satisfies `dib(C⃗_n({1, 2, …, k})) = k + 1`. -/
theorem dib_circulantDigraph_interval (n k : ℕ) (hn : 4 ≤ n) (_hk1 : 1 ≤ k)
    (hk2 : k ≤ (n - 2) / 2) :
    let J : Set (ZMod n) := {x | 1 ≤ x.val ∧ x.val ≤ k}
    dib (circulantDigraph n J) = k + 1 := by
  classical
  intro J
  have : NeZero n := ⟨by omega⟩
  let D := circulantDigraph n J
  have h2k : 2 * k + 2 ≤ n := by omega
  have h0 : (0 : ZMod n) ∉ J := by simp [J]
  have hJ_card : (Finset.univ.filter (· ∈ J)).card = k := by
    have hbij : (Finset.univ.filter (· ∈ J)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun (x : ZMod n) _ ↦ x.val - 1)
        (fun x hx ↦ ?_) (fun x hx y hy h ↦ ?_) (fun d hd ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, Set.mem_ofPred_eq] at hx
        rw [Finset.mem_range]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, Set.mem_ofPred_eq] at hx hy
        exact ZMod.val_injective _ (by omega)
      · rw [Finset.mem_range] at hd
        refine ⟨((d + 1 : ℕ) : ZMod n), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, Set.mem_ofPred_eq,
            ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d + 1 < n)]
          omega
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d + 1 < n)]
          omega
    rwa [Finset.card_range] at hbij
  have hdeg : ∀ i : ZMod n, D.outDegree i = k ∧ D.inDegree i = k := fun i ↦ by
    have h := outDegree_inDegree_circulantDigraph J h0 i
    rwa [hJ_card] at h
  have hub : dib D ≤ k + 1 := by
    have hmax_out : maxOutDegree D ≤ k := by
      rw [maxOutDegree_def, Finset.sup_le_iff]
      intro i _; exact (hdeg i).1.le
    exact le_trans (dib_le_minMaxDegree_add_one D)
      (Nat.add_le_add_right (le_trans (Nat.min_le_left _ _) hmax_out) 1)
  let c : ZMod n → Fin (k + 1) := fun x ↦ ⟨x.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hval_nat (a : ℕ) (ha : a < n) : ((a : ZMod n)).val = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  have hzero_zmod : (n : ZMod n) = 0 := ZMod.natCast_self n
  have hsub_val (a b : ℕ) (ha : a < n) (hb : b < n) :
      (((b : ZMod n) - (a : ZMod n))).val = if a ≤ b then b - a else n + b - a := by
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab]
      have hcast : ((b : ZMod n) - (a : ZMod n)) = ((b - a : ℕ) : ZMod n) := (Nat.cast_sub hab).symm
      rw [hcast, hval_nat _ (by omega)]
    · rw [ite_eq_right hab]
      have hcast : ((b : ZMod n) - (a : ZMod n)) = ((n + b - a : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linear_combination -hzero_zmod
      rw [hcast, hval_nat _ (by omega)]
  have hc_lt (a : ℕ) (ha : a < k + 1) :
      c (a : ZMod n) = ⟨a, ha⟩ := by
    ext
    dsimp only [c]
    rw [hval_nat a (by omega), Nat.mod_eq_of_lt ha]
  have hc_shift (a : ℕ) (ha : a < k + 1) :
      c ((k + 1 + a : ℕ) : ZMod n) = ⟨a, ha⟩ := by
    ext
    dsimp only [c]
    rw [hval_nat (k + 1 + a) (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  have hacyc : D.IsAcyclicColoring c := by
    intro col
    have hlt_val : ∀ x y : {z : ZMod n | c z = col},
        (D.induce {z : ZMod n | c z = col}).Adj x y → y.1.val < x.1.val := by
      intro x y hadj
      rw [Digraph.induce_adj] at hadj
      simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq] at hadj
      have hmod : x.1.val % (k + 1) = y.1.val % (k + 1) :=
        congrArg Fin.val (x.2.trans y.2.symm)
      by_contra hle
      push Not at hle
      have hdiff : (y.1 - x.1).val = y.1.val - x.1.val := by
        have hx_cast : x.1 = (x.1.val : ZMod n) := (ZMod.natCast_zmod_val x.1).symm
        have hy_cast : y.1 = (y.1.val : ZMod n) := (ZMod.natCast_zmod_val y.1).symm
        calc
          (y.1 - x.1).val = (((y.1.val : ZMod n) - (x.1.val : ZMod n))).val := by
            rw [← hy_cast, ← hx_cast]
          _ = y.1.val - x.1.val := by
            rw [hsub_val x.1.val y.1.val x.1.val_lt y.1.val_lt, ite_eq_left hle]
      rw [hdiff] at hadj
      set qx := x.1.val / (k + 1)
      set qy := y.1.val / (k + 1)
      have hq : qx ≤ qy := Nat.div_le_div_right hle
      have hdiv_x : (k + 1) * qx + x.1.val % (k + 1) = x.1.val := Nat.div_add_mod x.1.val (k + 1)
      have hdiv_y : (k + 1) * qy + y.1.val % (k + 1) = y.1.val := Nat.div_add_mod y.1.val (k + 1)
      rcases hq.eq_or_lt with heq_q | hlt_q
      · rw [heq_q] at hdiv_x; omega
      · have hmul : (k + 1) * (qx + 1) ≤ (k + 1) * qy := Nat.mul_le_mul_left (k + 1) hlt_q
        have hmul_expand : (k + 1) * (qx + 1) = (k + 1) * qx + (k + 1) := by ring
        omega
    intro x hcycle
    have htrans_lt : ∀ a b : {z : ZMod n | c z = col},
        TransGen (D.induce {z : ZMod n | c z = col}).Adj a b → b.1.val < a.1.val := by
      intro a b hab
      induction hab with
      | single h => exact hlt_val _ _ h
      | tail _ h ih => exact lt_trans (hlt_val _ _ h) ih
    exact Nat.lt_irrefl _ (htrans_lt x x hcycle)
  have hb : IsBColoring D c := by
    intro i
    refine ⟨⟨(i.1 : ZMod n), hc_lt i.1 i.isLt, fun j hj ↦ ?_⟩,
      ⟨((k + 1 + i.1 : ℕ) : ZMod n), hc_shift i.1 i.isLt, fun j hj ↦ ?_⟩⟩
    · rw [hc_lt i.1 i.isLt] at hj
      have hij : i.1 ≠ j.1 := Fin.val_ne_of_ne hj.symm
      by_cases hlt : i.1 < j.1
      · refine ⟨(j.1 : ZMod n), hc_lt j.1 j.isLt, ?_⟩
        simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq]
        rw [hsub_val i.1 j.1 (by omega) (by omega), ite_eq_left (by omega)]
        omega
      · refine ⟨((k + 1 + j.1 : ℕ) : ZMod n), hc_shift j.1 j.isLt, ?_⟩
        simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq]
        rw [hsub_val i.1 (k + 1 + j.1) (by omega) (by omega), ite_eq_left (by omega)]
        omega
    · rw [hc_shift i.1 i.isLt] at hj
      have hij : i.1 ≠ j.1 := Fin.val_ne_of_ne hj.symm
      by_cases hlt : j.1 < i.1
      · refine ⟨((k + 1 + j.1 : ℕ) : ZMod n), hc_shift j.1 j.isLt, ?_⟩
        simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq]
        rw [hsub_val (k + 1 + j.1) (k + 1 + i.1) (by omega) (by omega), ite_eq_left (by omega)]
        omega
      · refine ⟨(j.1 : ZMod n), hc_lt j.1 j.isLt, ?_⟩
        simp only [D, circulantDigraph_adj, J, Set.mem_ofPred_eq]
        rw [hsub_val j.1 (k + 1 + i.1) (by omega) (by omega), ite_eq_left (by omega)]
        omega
  exact le_antisymm hub (BColorable.le_dib ⟨c, hacyc, hb⟩)

end Circulants

/-! ### Strongly Connected Components and Hero Tournaments -/

section StrongComponentsAndHeroes

variable {V : Type*}

/-- **Strong components theorem (`\cite{MR2107429}`)**: For every tournament `T`, its condensation
`T.condensation` on `T.SCC` is a tournament. -/
theorem IsTournament.isTournament_condensation {T : Digraph V} (hT : T.IsTournament) :
    T.condensation.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨Digraph.isLoopless_condensation T, fun C₁ C₂ hne ↦ ?_⟩
  refine ⟨(Digraph.isAcyclic_condensation T).isOriented.not_adj_symm, fun hn ↦ ?_⟩
  obtain ⟨u, rfl⟩ := T.toSCC_surjective C₁
  obtain ⟨v, rfl⟩ := T.toSCC_surjective C₂
  have huv : u ≠ v := fun h ↦ hne (congrArg T.toSCC h)
  rcases hT.adj_or_adj huv with huv_adj | hvu_adj
  · exact ⟨hne, u, v, rfl, rfl, huv_adj⟩
  · exact absurd ⟨hne.symm, v, u, rfl, rfl, hvu_adj⟩ hn

/-- **Strong components theorem (`\cite{MR2107429}`)**: For every tournament `T`, its condensation
`T.condensation` on `T.SCC` is a transitive tournament. -/
theorem IsTournament.isTrans_condensation {T : Digraph V} (hT : T.IsTournament) :
    IsTrans T.SCC T.condensation.Adj :=
  (IsTournament.isTournament_condensation hT).isTrans_iff_isAcyclic.mpr
    (Digraph.isAcyclic_condensation T)

/-- Picking one representative vertex from each strongly connected component of a tournament `T`
yields an acyclic induced subdigraph of order `Nat.card T.SCC`. -/
theorem IsTournament.exists_isAcyclic_induce_sccCard {T : Digraph V} (hT : T.IsTournament) :
    ∃ S : Set V, (T.induce S).IsAcyclic ∧ S.ncard = Nat.card T.SCC := by
  classical
  let rep : T.SCC → V := fun C ↦ Classical.choose C.carrier_nonempty
  have hrep_mem : ∀ C : T.SCC, rep C ∈ C.carrier := fun C ↦
    Classical.choose_spec C.carrier_nonempty
  have hrep_toSCC : ∀ C : T.SCC, T.toSCC (rep C) = C := fun C ↦
    (Digraph.SCC.mem_carrier).mp (hrep_mem C)
  have hrep_inj : Function.Injective rep := fun C₁ C₂ h ↦ by
    rw [← hrep_toSCC C₁, ← hrep_toSCC C₂, h]
  let S : Set V := Set.range rep
  refine ⟨S, ?_, ?_⟩
  · let φ : (T.induce S).Hom T.condensation :=
      { toFun := fun x ↦ T.toSCC x.1
        map_rel' := by
          rintro ⟨_, C₁, rfl⟩ ⟨_, C₂, rfl⟩ hadj
          rw [Digraph.induce_adj] at hadj
          simp only [hrep_toSCC]
          refine ⟨fun hC ↦ ?_, rep C₁, rep C₂, hrep_mem C₁, hrep_mem C₂, hadj⟩
          subst hC
          exact hT.isLoopless.not_adj_self (rep C₁) hadj }
    exact φ.isAcyclic_of_codomain (Digraph.isAcyclic_condensation T)
  · rw [Set.ncard_range_of_injective hrep_inj]

/-- **Strong components corollary (`k ≤ 4`)**: If a finite tournament `T` has `k ≤ 4` strongly
connected components, then `⌈k / 2⌉ ≤ dib(T)`. -/
theorem IsTournament.ceil_sccCard_div_two_le_dib_of_le_four [Finite V] {T : Digraph V}
    (hT : T.IsTournament) (hk4 : Nat.card T.SCC ≤ 4) :
    (Nat.card T.SCC + 1) / 2 ≤ dib T := by
  obtain ⟨S, hS_acyc, hS_card⟩ := IsTournament.exists_isAcyclic_induce_sccCard hT
  rw [← hS_card]
  exact IsTournament.ceil_div_two_le_dib_of_isAcyclic_induce_le_four hT hS_acyc
    (hS_card ▸ hk4)

/-- **Strong components corollary (conditional on the transitive-subtournament lower bound)**:
If a finite tournament `T` has `k` strongly connected components and satisfies
`⌈A(T) / 2⌉ ≤ dib(T)`, then `⌈k / 2⌉ ≤ dib(T)`. -/
theorem IsTournament.ceil_sccCard_div_two_le_dib_of_subtournament_bound [Finite V]
    {T : Digraph V} (hT : T.IsTournament) (hsub : (T.mais + 1) / 2 ≤ dib T) :
    (Nat.card T.SCC + 1) / 2 ≤ dib T := by
  obtain ⟨S, hS_acyc, hS_card⟩ := IsTournament.exists_isAcyclic_induce_sccCard hT
  have hle_mais : S.ncard ≤ T.mais := hS_acyc.ncard_le_mais
  omega

/-- A tournament `H` is a **hero** (`\cite{MR2995716}`) if there exists `α > 0` such that every
finite `H`-free tournament `D` contains a transitive (acyclic) subset of cardinality at least
`α * |V(D)|`. -/
def IsHero {U : Type*} (H : Digraph U) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ (n : ℕ) {D : Digraph (Fin n)}, D.IsTournament →
    (∀ _ : H.Embedding D, False) →
    ∃ S : Set (Fin n), (D.induce S).IsAcyclic ∧ α * (n : ℝ) ≤ (S.ncard : ℝ)

/-- Definitional unfolding of `IsHero`. -/
lemma isHero_def {U : Type*} (H : Digraph U) :
    IsHero H = ∃ α : ℝ, 0 < α ∧ ∀ (n : ℕ) {D : Digraph (Fin n)}, D.IsTournament →
      (∀ _ : H.Embedding D, False) →
      ∃ S : Set (Fin n), (D.induce S).IsAcyclic ∧ α * (n : ℝ) ≤ (S.ncard : ℝ) := rfl

/-- **Hero tournaments corollary (`dib(D) = Θ(n)`)**: If `H` is a hero, there exist constants
`c₁, c₂ > 0` such that every nonempty finite `H`-free tournament `D` on `n` vertices satisfies
`c₁ * n ≤ dib(D) ≤ c₂ * n` (conditional on the transitive-subtournament bound
`⌈A(D) / 2⌉ ≤ dib(D)`). -/
theorem IsHero.dib_theta_of_subtournament_bound {U : Type*} {H : Digraph U} (hH : IsHero H) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {W : Type*} [Fintype W] [Nonempty W] {D : Digraph W}, D.IsTournament →
        (∀ _ : H.Embedding D, False) →
        (D.mais + 1) / 2 ≤ dib D →
        c₁ * (Fintype.card W : ℝ) ≤ (dib D : ℝ) ∧ (dib D : ℝ) ≤ c₂ * (Fintype.card W : ℝ) := by
  obtain ⟨α, hα_pos, hα⟩ := hH
  refine ⟨α / 2, 1, half_pos hα_pos, zero_lt_one, ?_⟩
  intro W _ _ D hD hfree hsub
  set n := Fintype.card W
  let e : W ≃ Fin n := Fintype.equivFin W
  let D' : Digraph (Fin n) := { Adj := fun i j ↦ D.Adj (e.symm i) (e.symm j) }
  have hiso : D.Iso D' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [D'] }
  have hD' : D'.IsTournament := hiso.isTournament_iff.mp hD
  have hfree' : ∀ _ : H.Embedding D', False := fun f ↦
    hfree
      { toEmbedding := f.toEmbedding.trans hiso.symm.toRelEmbedding.toEmbedding
        map_rel_iff' := by
          intro a b
          exact (hiso.symm.map_rel_iff).trans f.map_rel_iff }
  obtain ⟨S', hS'_acyc, hS'_card⟩ := hα n hD' hfree'
  let S : Set W := e ⁻¹' S'
  have hS_acyc : (D.induce S).IsAcyclic := by
    let φ : (D.induce S).Hom (D'.induce S') :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        map_rel' := by
          intro x y hxy
          rw [Digraph.induce_adj] at hxy ⊢
          simpa [D'] using hxy }
    exact φ.isAcyclic_of_codomain hS'_acyc
  have hS_ncard : S.ncard = S'.ncard := by
    have himg : e '' S = S' := Set.image_preimage_eq S' e.surjective
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  have hle_mais : S.ncard ≤ D.mais := hS_acyc.ncard_le_mais
  have h2dib : S.ncard ≤ 2 * dib D := by omega
  constructor
  · have hreal1 : (S.ncard : ℝ) ≤ 2 * (dib D : ℝ) := by exact_mod_cast h2dib
    rw [hS_ncard] at hreal1
    linarith
  · rw [one_mul]
    have hle_card : dib D ≤ Fintype.card W := by
      rw [← Nat.card_eq_fintype_card]; exact dib_le_natCard D
    exact Nat.cast_le.mpr hle_card

end StrongComponentsAndHeroes

end Papers.arxiv_2411_14248
