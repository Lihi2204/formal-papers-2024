module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Nana Kumbhar, B. N. Waphare,
   "Strong zero-divisor graph of p.q.-Baer $*$-rings", arXiv:2408.05949,
   https://arxiv.org/abs/2408.05949. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Papers.arxiv_2408_05949.Defs

import Mathlib.Order.Zorn

/-!
# Connectedness of the Complement of Strong Zero-Divisor Graphs

This module formalizes under standard Lean axioms the first half of Section 4 (`main.tex`,
lines 316–463) of `arXiv:2408.05949` (*Strong zero-divisor graph of p.q.-Baer $*$-rings*, by Anil
Khairnar, Nana Kumbhar, and B. N. Waphare), characterizing when the complement $\Gamma_s^*(R)^c$
of the strong zero-divisor graph of a p.q.-Baer $*$-ring $R$ is connected alongside Visweswaran's
maximal $N$-prime / $B$-prime theorem for commutative zero-divisor graphs.

## Main declarations

* `Papers.«arxiv-2408.05949».compl_connected_of_three_le_ediam`,
  `Papers.«arxiv-2408.05949».compl_connected_iff_not_join`,
  `Papers.«arxiv-2408.05949».counterexample_lem4_1_cycleGraph_five`,
  `Papers.«arxiv-2408.05949».connected_or_compl_connected`,
  `Papers.«arxiv-2408.05949».compl_top_eq_bot`,
  `Papers.«arxiv-2408.05949».not_connected_compl_completeBipartiteGraph`,
  `Papers.«arxiv-2408.05949».not_connected_compl_of_iso_completeBipartiteGraph`: General
  complement-connectedness properties of simple graphs and `cycleGraph 5` counterexample to the
  converse of the diameter bound.
* `Papers.«arxiv-2408.05949».strongZeroDivisorSet_zmod_six`,
  `Papers.«arxiv-2408.05949».not_connected_compl_strongZeroDivisorGraph_zmod_six`,
  `Papers.«arxiv-2408.05949».strongZeroDivisorSet_zmod_two_cube`,
  `Papers.«arxiv-2408.05949».connected_compl_strongZeroDivisorGraph_zmod_two_cube`: Concrete
  disconnected and connected complement examples on $\mathbb{Z}_6$ and
  $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_2$.
* `Papers.«arxiv-2408.05949».IsNPrimeZero`, `Papers.«arxiv-2408.05949».IsMaximalNPrimeZero`,
  `Papers.«arxiv-2408.05949».IsBPrimeZero`,
  `Papers.«arxiv-2408.05949».mem_nonZeroZeroDivisors_iff_exists_isMaximalNPrimeZero`,
  `Papers.«arxiv-2408.05949».zeroDivisorGraph_compl_connected_iff`: Nagata primes, maximal
  $N$-primes, Bourbaki primes of $(0)$, and Visweswaran's characterization of when $\Gamma(R)^c$
  is connected over a commutative ring $R$.
* `Papers.«arxiv-2408.05949».centralCoverVert`,
  `Papers.«arxiv-2408.05949».counterexample_lem4_4_zmod_six`,
  `Papers.«arxiv-2408.05949».edist_eq_edist_centralCover`,
  `Papers.«arxiv-2408.05949».dist_eq_dist_centralCover`,
  `Papers.«arxiv-2408.05949».edist_eq_two_of_ne_of_centralCover_eq`: Central-cover distance
  preservation when $C(a) \neq C(b)$ or $a = b$, distance $2$ within a shared central cover class,
  and the $\mathbb{Z}_6$ counterexample to the unrestricted biconditional.
* `Papers.«arxiv-2408.05949».exists_centralProjections_eq_four_of_card_eq_four`,
  `Papers.«arxiv-2408.05949».strongZeroDivisorSet_eq_union_centralCoverClass`,
  `Papers.«arxiv-2408.05949».completeBipartiteIsoOfCentralProjectionsEqFour`,
  `Papers.«arxiv-2408.05949».completeBipartiteIsoOfCardCentralProjectionsEqFour`,
  `Papers.«arxiv-2408.05949».not_connected_compl_strongZeroDivisorGraph_of_card_eq_four`: Complete
  bipartite decomposition $\Gamma_s^*(R) \cong K_{|C_e|, |C_{1-e}|}$ and disconnectedness of
  $\Gamma_s^*(R)^c$ when $|CP(R)| = 4$.
* `Papers.«arxiv-2408.05949».edist_one_sub_eq_three_of_mul_eq_zero`,
  `Papers.«arxiv-2408.05949».dist_one_sub_eq_three_of_mul_eq_zero`,
  `Papers.«arxiv-2408.05949».compl_strongZeroDivisorGraph_connected_iff`,
  `Papers.«arxiv-2408.05949».compl_strongZeroDivisorGraph_connected_iff_ediam`,
  `Papers.«arxiv-2408.05949».compl_strongZeroDivisorGraph_connected_iff_natCard`,
  `Papers.«arxiv-2408.05949».card_centralProjections_eq_four_of_exists_universal_vert`: Distance
  $3$ between $1 - e$ and $1 - f$ for orthogonal nontrivial central projections with
  $e + f \neq 1$, the main equivalence $\Gamma_s^*(R)^c\text{ connected} \leftrightarrow
  6 \le |CP(R)| \leftrightarrow 3 \le \mathrm{ediam}(\Gamma_s^*(R))$, and the universal-vertex
  corollary $|CP(R)| = 4$.

## Source correspondence

* Lemma 4.1 (`\label{Lemma of connected graph}`, `main.tex`, lines 318–326):
  `compl_connected_of_three_le_ediam` (4.1(1) sufficiency), `compl_connected_iff_not_join`
  (exact join-free characterization), `counterexample_lem4_1_cycleGraph_five` (4.1(1) necessity
  counterexample on `C₅`), `connected_or_compl_connected` (4.1(2)), `compl_top_eq_bot` (4.1(3)),
  `not_connected_compl_completeBipartiteGraph` and
  `not_connected_compl_of_iso_completeBipartiteGraph` (4.1(4)).
* Example 4.2 and Fig. 3 (`main.tex`, lines 327–405): `strongZeroDivisorSet_zmod_six`,
  `not_connected_compl_strongZeroDivisorGraph_zmod_six`, `strongZeroDivisorSet_zmod_two_cube`,
  `connected_compl_strongZeroDivisorGraph_zmod_two_cube`.
* Theorem 4.3 (`main.tex`, lines 410–415, citing Visweswaran Theorem 1.1): `IsNPrimeZero`,
  `IsMaximalNPrimeZero`, `IsBPrimeZero`, `mem_nonZeroZeroDivisors_iff_exists_isMaximalNPrimeZero`,
  `zeroDivisorGraph_compl_connected_iff`.
* Lemma 4.4 (`main.tex`, lines 417–422): `centralCoverVert`, `counterexample_lem4_4_zmod_six`,
  `edist_eq_edist_centralCover`, `dist_eq_dist_centralCover`, `edist_eq_iff_edist_centralCover_eq`,
  `dist_eq_iff_dist_centralCover_eq`, `edist_eq_two_of_ne_of_centralCover_eq`.
* Proposition 4.5 (`\label{pro2}`, `main.tex`, lines 425–431):
  `exists_centralProjections_eq_four_of_card_eq_four`,
  `strongZeroDivisorSet_eq_union_centralCoverClass`,
  `completeBipartiteIsoOfCentralProjectionsEqFour`,
  `completeBipartiteIsoOfCardCentralProjectionsEqFour`,
  `not_connected_compl_strongZeroDivisorGraph_of_card_eq_four`.
* Lemma 4.6 (`\label{lm2}`, `main.tex`, lines 433–441):
  `edist_one_sub_eq_three_of_mul_eq_zero`, `dist_one_sub_eq_three_of_mul_eq_zero`.
* Theorem 4.7 (`\label{th6}`, `main.tex`, lines 445–453):
  `compl_strongZeroDivisorGraph_connected_iff`,
  `compl_strongZeroDivisorGraph_connected_iff_ediam`,
  `compl_strongZeroDivisorGraph_connected_iff_natCard`.
* Corollary 4.8 (`main.tex`, lines 455–462):
  `card_centralProjections_eq_four_of_exists_universal_vert`.
-/

@[expose] public section

namespace Papers.arxiv_2408_05949

/-! ### 1. Complement Connectedness of General Simple Graphs (Lemma 4.1) -/

section SimpleGraphComplement

/-- Join-free characterization of connectedness of the complement $G^c$ of a nonempty simple graph:
$G^c$ is connected if and only if no bipartition $(A, A^c)$ into nonempty subsets is complete
between $A$ and $A^c$ in $G$. -/
theorem compl_connected_iff_not_join {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    Gᶜ.Connected ↔ ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty → ∃ x ∈ A, ∃ y ∈ Aᶜ, ¬ G.Adj x y := by
  constructor
  · intro hconn A ⟨u, hu⟩ ⟨v, hv⟩
    have hreach : Gᶜ.Reachable u v := hconn u v
    obtain ⟨p⟩ := hreach
    have hex : ∀ {a b : V} (w : Gᶜ.Walk a b), a ∈ A → b ∈ Aᶜ →
        ∃ x ∈ A, ∃ y ∈ Aᶜ, Gᶜ.Adj x y := by
      intro a b w
      induction w with
      | nil => intro ha hna; exact (hna ha).elim
      | @cons a m b hadj rest ih =>
        intro ha hb
        by_cases hm : m ∈ A
        · exact ih hm hb
        · exact ⟨a, ha, m, hm, hadj⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hex p hu hv
    exact ⟨x, hx, y, hy, (SimpleGraph.compl_adj G x y).mp hxy |>.2⟩
  · intro hjoin
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    obtain ⟨u⟩ := ‹Nonempty V›
    refine ⟨u, fun v ↦ ?_⟩
    by_contra hnr
    let A : Set V := {x : V | Gᶜ.Reachable u x}
    have huA : u ∈ A := SimpleGraph.Reachable.refl u
    have hvAc : v ∈ Aᶜ := hnr
    obtain ⟨x, hxA, y, hyAc, hnadj⟩ := hjoin A ⟨u, huA⟩ ⟨v, hvAc⟩
    have hxy_ne : x ≠ y := fun h ↦ hyAc (h ▸ hxA)
    have hadj_compl : Gᶜ.Adj x y := (SimpleGraph.compl_adj G x y).mpr ⟨hxy_ne, hnadj⟩
    exact hyAc (hxA.trans hadj_compl.reachable)

/-- If a simple graph $G$ has extended diameter at least $3$, then its complement $G^c$ is
connected. -/
theorem compl_connected_of_three_le_ediam {V : Type*} (G : SimpleGraph V) (h : 3 ≤ G.ediam) :
    Gᶜ.Connected := by
  have hne0 : G.ediam ≠ 0 := by
    intro h0; rw [h0] at h; exact absurd h (by decide)
  have _ : Nontrivial V := G.nontrivial_of_ediam_ne_zero hne0
  rw [compl_connected_iff_not_join]
  intro A hA hAc
  by_contra hall
  push Not at hall
  have hedist_le_two : ∀ x y : V, G.edist x y ≤ 2 := by
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · obtain ⟨w, hw⟩ := hAc
      calc
        G.edist x y ≤ G.edist x w + G.edist w y := G.edist_triangle
        _ ≤ 1 + 1 := add_le_add
          (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (hall x hx w hw)))
          (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (hall y hy w hw).symm))
        _ = 2 := rfl
    · exact (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (hall x hx y hy))).trans
        (by decide)
    · exact (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (hall y hy x hx).symm)).trans
        (by decide)
    · obtain ⟨w, hw⟩ := hA
      calc
        G.edist x y ≤ G.edist x w + G.edist w y := G.edist_triangle
        _ ≤ 1 + 1 := add_le_add
          (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (hall w hw x hx).symm))
          (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl (hall w hw y hy)))
        _ = 2 := rfl
  have hle2 : G.ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le hedist_le_two
  exact absurd (h.trans hle2) (by decide)

/-- The 5-cycle `SimpleGraph.cycleGraph 5` has connected complement while its extended diameter is
`2`, showing that $G^c$ connected does not imply $\mathrm{diam}(G) \ge 3$ for general simple
graphs. -/
theorem counterexample_lem4_1_cycleGraph_five :
    (SimpleGraph.cycleGraph 5)ᶜ.Connected ∧ (SimpleGraph.cycleGraph 5).ediam = 2 := by
  let G := SimpleGraph.cycleGraph 5
  have hc_adj : ∀ i : Fin 5, Gᶜ.Adj i (i + 2) := by
    intro i; fin_cases i <;> decide
  have hconn : Gᶜ.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    have h2 : Gᶜ.Reachable 0 2 := (hc_adj 0).reachable
    have h4 : Gᶜ.Reachable 0 4 := h2.trans (hc_adj 2).reachable
    have h1 : Gᶜ.Reachable 0 1 := h4.trans (hc_adj 4).reachable
    have h3 : Gᶜ.Reachable 0 3 := h1.trans (hc_adj 1).reachable
    fin_cases v
    exacts [.refl 0, h1, h2, h3, h4]
  have hediam : G.ediam = 2 := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      by_cases huv : u = v
      · simp [huv]
      · by_cases hadj : G.Adj u v
        · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
        · have hcn : (G.commonNeighbors u v).Nonempty := by
            revert huv hadj
            fin_cases u <;> fin_cases v <;> intro huv hadj
            all_goals
              first
              | exact (huv rfl).elim
              | exact (hadj (by decide)).elim
              | exact ⟨0, by decide⟩
              | exact ⟨1, by decide⟩
              | exact ⟨2, by decide⟩
              | exact ⟨3, by decide⟩
              | exact ⟨4, by decide⟩
          exact (SimpleGraph.edist_eq_two_iff.mpr ⟨huv, hadj, hcn⟩).le
    · have hed02 : G.edist (0 : Fin 5) 2 = 2 :=
        SimpleGraph.edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide⟩⟩
      exact hed02 ▸ SimpleGraph.edist_le_ediam
  exact ⟨hconn, hediam⟩

/-- On any nonempty vertex type, every simple graph $G$ is connected or has connected complement
$G^c$. -/
theorem connected_or_compl_connected {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    G.Connected ∨ Gᶜ.Connected := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact Or.inl ⟨fun u v ↦ Subsingleton.elim u v ▸ .refl u⟩
  · by_cases hG : G.Connected
    · exact Or.inl hG
    · refine Or.inr (compl_connected_of_three_le_ediam G ?_)
      rw [G.ediam_eq_top_of_not_connected hG]
      exact le_top

/-- The complement of the complete simple graph on `V` is the empty graph `⊥` with no edges. -/
theorem compl_top_eq_bot (V : Type*) : (⊤ : SimpleGraph V)ᶜ = ⊥ := compl_top

/-- The complement of a complete bipartite graph on nonempty parts `A` and `B` is disconnected. -/
theorem not_connected_compl_completeBipartiteGraph {A B : Type*} [Nonempty A] [Nonempty B] :
    ¬ (completeBipartiteGraph A B)ᶜ.Connected := by
  let _ : Nonempty (A ⊕ B) := ⟨Sum.inl Classical.ofNonempty⟩
  rw [compl_connected_iff_not_join]
  push Not
  refine ⟨Set.range Sum.inl, ⟨Sum.inl Classical.ofNonempty, ⟨Classical.ofNonempty, rfl⟩⟩,
    ⟨Sum.inr Classical.ofNonempty, by simp⟩, ?_⟩
  rintro _ ⟨a, rfl⟩ (a' | b) hb
  · exact (hb ⟨a', rfl⟩).elim
  · simp

/-- Any simple graph isomorphic to a complete bipartite graph on nonempty parts `A` and `B` has
disconnected complement. -/
theorem not_connected_compl_of_iso_completeBipartiteGraph {V A B : Type*}
    [Nonempty A] [Nonempty B] {G : SimpleGraph V}
    (hiso : Nonempty (G ≃g completeBipartiteGraph A B)) :
    ¬ Gᶜ.Connected := by
  obtain ⟨e⟩ := hiso
  let ec : Gᶜ ≃g (completeBipartiteGraph A B)ᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := @fun x y ↦ by
        rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, e.toEquiv.injective.ne_iff]
        exact and_congr_right fun _ ↦ not_congr e.map_rel_iff }
  intro hconn
  exact not_connected_compl_completeBipartiteGraph (ec.connected_iff.mp hconn)

end SimpleGraphComplement

/-! ### 2. Concrete Examples on $\mathbb{Z}_6$ and $\mathbb{Z}_2^3$ (Example 4.2 and Fig. 3) -/

section ConcreteExamples

/-- The strong zero-divisor vertex set of `ZMod 6` is `{2, 3, 4}`. -/
theorem strongZeroDivisorSet_zmod_six :
    strongZeroDivisorSet (ZMod 6) = ({2, 3, 4} : Set (ZMod 6)) := by
  have hdec : ∀ x c : ZMod 6, x ≠ 0 → c ≠ 0 → x * c = 0 → x = 2 ∨ x = 3 ∨ x = 4 := by decide
  have h2 : ∀ r : ZMod 6, (2 : ZMod 6) * r * 3 = 0 := by decide
  have h3 : ∀ r : ZMod 6, (3 : ZMod 6) * r * 2 = 0 := by decide
  have h4 : ∀ r : ZMod 6, (4 : ZMod 6) * r * 3 = 0 := by decide
  ext x
  rw [mem_strongZeroDivisorSet_iff_exists]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx0, c, hc0, hkill⟩
    exact hdec x c hx0 hc0 (by simpa using hkill 1)
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, 3, by decide, h2⟩
    · exact ⟨by decide, 2, by decide, h3⟩
    · exact ⟨by decide, 3, by decide, h4⟩

/-- The complement of the strong zero-divisor graph of `ZMod 6` is disconnected (`3` is isolated in
$\Gamma_s^*(\mathbb{Z}_6)^c$). -/
theorem not_connected_compl_strongZeroDivisorGraph_zmod_six :
    ¬ (strongZeroDivisorGraph (ZMod 6))ᶜ.Connected := by
  have h2 : (2 : ZMod 6) ∈ strongZeroDivisorSet (ZMod 6) := by
    rw [strongZeroDivisorSet_zmod_six]; simp
  have h3 : (3 : ZMod 6) ∈ strongZeroDivisorSet (ZMod 6) := by
    rw [strongZeroDivisorSet_zmod_six]; simp
  have hk32 : ∀ r : ZMod 6, (3 : ZMod 6) * r * 2 = 0 := by decide
  have hk34 : ∀ r : ZMod 6, (3 : ZMod 6) * r * 4 = 0 := by decide
  intro hconn
  have hreach := hconn ⟨3, h3⟩ ⟨2, h2⟩
  obtain ⟨p⟩ := hreach
  cases p with
  | @cons _ w _ hadj _ =>
    rcases (SimpleGraph.compl_adj _ _ _).mp hadj with ⟨hne, hnadj⟩
    apply hnadj
    rw [strongZeroDivisorGraph_adj]
    refine ⟨hne, fun r ↦ ?_⟩
    have hw : w.1 ∈ ({2, 3, 4} : Set (ZMod 6)) := strongZeroDivisorSet_zmod_six ▸ w.2
    rcases hw with hw2 | hw3 | hw4
    · rw [hw2]; change (3 : ZMod 6) * r * star (2 : ZMod 6) = 0
      rw [star_trivial]; exact hk32 r
    · exfalso; exact hne (Subtype.ext hw3.symm)
    · rw [hw4]; change (3 : ZMod 6) * r * star (4 : ZMod 6) = 0
      rw [star_trivial]; exact hk34 r

/-- The strong zero-divisor vertex set of `ZMod 2 × ZMod 2 × ZMod 2` consists of the six elements
different from `(0, 0, 0)` and `(1, 1, 1)`. -/
theorem strongZeroDivisorSet_zmod_two_cube :
    strongZeroDivisorSet (ZMod 2 × ZMod 2 × ZMod 2) =
      {(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)} := by
  have hdec : ∀ x y : ZMod 2 × ZMod 2 × ZMod 2, x ≠ 0 → y ≠ 0 → x * y = 0 →
      x = (1, 0, 0) ∨ x = (0, 1, 0) ∨ x = (0, 0, 1) ∨
        x = (1, 1, 0) ∨ x = (1, 0, 1) ∨ x = (0, 1, 1) := by decide
  ext x
  rw [mem_strongZeroDivisorSet_iff_exists]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, c, hc0, hkill⟩
    exact hdec x c h0 hc0 (by simpa using hkill 1)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by decide, (0, 1, 0), by decide, fun ⟨r₁, r₂, r₃⟩ ↦ by ext <;> simp⟩
    · exact ⟨by decide, (1, 0, 0), by decide, fun ⟨r₁, r₂, r₃⟩ ↦ by ext <;> simp⟩
    · exact ⟨by decide, (1, 0, 0), by decide, fun ⟨r₁, r₂, r₃⟩ ↦ by ext <;> simp⟩
    · exact ⟨by decide, (0, 0, 1), by decide, fun ⟨r₁, r₂, r₃⟩ ↦ by ext <;> simp⟩
    · exact ⟨by decide, (0, 1, 0), by decide, fun ⟨r₁, r₂, r₃⟩ ↦ by ext <;> simp⟩
    · exact ⟨by decide, (1, 0, 0), by decide, fun ⟨r₁, r₂, r₃⟩ ↦ by ext <;> simp⟩

/-- The complement of the strong zero-divisor graph of `ZMod 2 × ZMod 2 × ZMod 2` is connected. -/
theorem connected_compl_strongZeroDivisorGraph_zmod_two_cube :
    (strongZeroDivisorGraph (ZMod 2 × ZMod 2 × ZMod 2))ᶜ.Connected := by
  apply compl_connected_of_three_le_ediam
  let R := ZMod 2 × ZMod 2 × ZMod 2
  have hd : (1, 1, 0) ∈ strongZeroDivisorSet R := by
    rw [strongZeroDivisorSet_zmod_two_cube]; simp
  have he : (1, 0, 1) ∈ strongZeroDivisorSet R := by
    rw [strongZeroDivisorSet_zmod_two_cube]; simp
  let vd : strongZeroDivisorSet R := ⟨(1, 1, 0), hd⟩
  let ve : strongZeroDivisorSet R := ⟨(1, 0, 1), he⟩
  have hde_ne : vd ≠ ve := fun h ↦
    (by decide : ((1, 1, 0) : R) ≠ (1, 0, 1)) (congrArg Subtype.val h)
  have hgt2 : 2 < (strongZeroDivisorGraph R).edist vd ve := by
    rw [SimpleGraph.two_lt_edist_iff]
    refine ⟨hde_ne, ?_, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    · rw [strongZeroDivisorGraph_adj]
      rintro ⟨-, hkill⟩
      have h1 : ((1, 1, 0) : R) * 1 * star ((1, 0, 1) : R) = 0 := hkill 1
      revert h1; decide
    · rw [SimpleGraph.mem_commonNeighbors, strongZeroDivisorGraph_adj,
        strongZeroDivisorGraph_adj] at hw
      obtain ⟨⟨-, hw1⟩, ⟨-, hw2⟩⟩ := hw
      have hmem : w.1 ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)} :
          Set R) := strongZeroDivisorSet_zmod_two_cube ▸ w.2
      have hk1 : ((1, 1, 0) : R) * 1 * star w.1 = 0 := hw1 1
      have hk2 : ((1, 0, 1) : R) * 1 * star w.1 = 0 := hw2 1
      rcases hmem with h | h | h | h | h | h <;> rw [h] at hk1 hk2 <;> revert hk1 hk2 <;> decide
  exact (Order.add_one_le_of_lt hgt2).trans SimpleGraph.edist_le_ediam

end ConcreteExamples

/-! ### 3. Visweswaran's Theorem on $\Gamma(R)^c$ for Commutative Rings (Theorem 4.3) -/

section VisweswaranTheorem

variable {R : Type*} [CommRing R]

/-- A prime ideal $P$ of a commutative ring $R$ is an $N$-prime (Nagata prime) of $(0)$ if every
finite subset of $P$ has a nonzero annihilator in $R$. -/
def IsNPrimeZero (P : Ideal R) : Prop :=
  P.IsPrime ∧ ∀ F : Finset R, (↑F : Set R) ⊆ (P : Set R) → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ F, c * x = 0

theorem isNPrimeZero_def (P : Ideal R) : IsNPrimeZero P ↔
    P.IsPrime ∧ ∀ F : Finset R, (↑F : Set R) ⊆ (P : Set R) →
      ∃ c : R, c ≠ 0 ∧ ∀ x ∈ F, c * x = 0 := Iff.rfl

@[simp, grind =] theorem isNPrimeZero_iff {P : Ideal R} : IsNPrimeZero P ↔
    P.IsPrime ∧ ∀ F : Finset R, (↑F : Set R) ⊆ (P : Set R) →
      ∃ c : R, c ≠ 0 ∧ ∀ x ∈ F, c * x = 0 := Iff.rfl

/-- An ideal $P$ of $R$ is a maximal $N$-prime of $(0)$ if it is maximal with respect to inclusion
among $N$-primes of $(0)$. -/
def IsMaximalNPrimeZero (P : Ideal R) : Prop := Maximal IsNPrimeZero P

theorem isMaximalNPrimeZero_def (P : Ideal R) :
    IsMaximalNPrimeZero P ↔ Maximal IsNPrimeZero P := Iff.rfl

@[simp, grind =] theorem isMaximalNPrimeZero_iff {P : Ideal R} :
    IsMaximalNPrimeZero P ↔ Maximal IsNPrimeZero P := Iff.rfl

/-- A prime ideal $P$ of a commutative ring $R$ is a $B$-prime (Bourbaki associated prime) of $(0)$
if $P = \mathrm{ann}_R(c)$ for some nonzero $c \in R$. -/
def IsBPrimeZero (P : Ideal R) : Prop :=
  P.IsPrime ∧ ∃ c : R, c ≠ 0 ∧ P = (Ideal.span {c}).annihilator

theorem isBPrimeZero_def (P : Ideal R) :
    IsBPrimeZero P ↔ P.IsPrime ∧ ∃ c : R, c ≠ 0 ∧ P = (Ideal.span {c}).annihilator := Iff.rfl

@[simp, grind =] theorem isBPrimeZero_iff {P : Ideal R} :
    IsBPrimeZero P ↔ P.IsPrime ∧ ∃ c : R, c ≠ 0 ∧ P = (Ideal.span {c}).annihilator := Iff.rfl

private def IsNIdealZero (I : Ideal R) : Prop :=
  ∀ F : Finset R, (↑F : Set R) ⊆ (I : Set R) → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ F, c * x = 0

private lemma isNIdealZero_ne_top {I : Ideal R} (hI : IsNIdealZero I) : I ≠ ⊤ := by
  rintro rfl
  obtain ⟨c, hc0, hc1⟩ := hI {1} (by simp)
  exact hc0 (by simpa using hc1 1 (Finset.mem_singleton_self 1))

private lemma mem_annihilator_span_singleton_iff {c x : R} :
    x ∈ (Ideal.span {c}).annihilator ↔ c * x = 0 := by
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]

private lemma isNIdealZero_annihilator {c : R} (hc : c ≠ 0) :
    IsNIdealZero (Ideal.span {c}).annihilator := fun _ hF ↦
  ⟨c, hc, fun _ hx ↦ mem_annihilator_span_singleton_iff.mp (hF hx)⟩

private lemma ideal_subset_union_iff {I J K : Ideal R} :
    (I : Set R) ⊆ (J : Set R) ∪ (K : Set R) ↔ I ≤ J ∨ I ≤ K := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨x, hxI, hxJ⟩ := Set.not_subset.mp hnot.1
    obtain ⟨y, hyI, hyK⟩ := Set.not_subset.mp hnot.2
    have hxK : x ∈ K := (h hxI).resolve_left hxJ
    have hyJ : y ∈ J := (h hyI).resolve_right hyK
    rcases h (I.add_mem hxI hyI) with hxyJ | hxyK
    · exact hxJ (by simpa using J.sub_mem hxyJ hyJ)
    · exact hyK (by simpa using K.sub_mem hxyK hxK)
  · rintro (hIJ | hIK) z hz
    · exact Or.inl (hIJ hz)
    · exact Or.inr (hIK hz)

private lemma exists_le_maximal_isNIdealZero {I : Ideal R} (hI : IsNIdealZero I) :
    ∃ P : Ideal R, I ≤ P ∧ Maximal IsNIdealZero P := by
  refine zorn_le_nonempty₀ {J : Ideal R | IsNIdealZero J} (fun C hCS hchain J₀ hJ₀ ↦ ?_) I hI
  let U : Ideal R :=
    { carrier := {x : R | ∃ J ∈ C, x ∈ J}
      zero_mem' := ⟨J₀, hJ₀, J₀.zero_mem⟩
      add_mem' := by
        rintro x y ⟨J₁, hJ₁, hx⟩ ⟨J₂, hJ₂, hy⟩
        rcases hchain.total hJ₁ hJ₂ with h12 | h21
        · exact ⟨J₂, hJ₂, J₂.add_mem (h12 hx) hy⟩
        · exact ⟨J₁, hJ₁, J₁.add_mem hx (h21 hy)⟩
      smul_mem' := by
        rintro r x ⟨J, hJ, hx⟩
        exact ⟨J, hJ, J.smul_mem r hx⟩ }
  refine ⟨U, fun F hFU ↦ ?_, fun J hJC x hxJ ↦ ⟨J, hJC, hxJ⟩⟩
  suffices hfin : ∃ J ∈ C, (↑F : Set R) ⊆ (J : Set R) by
    obtain ⟨J, hJC, hFJ⟩ := hfin
    exact hCS hJC F hFJ
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨J₀, hJ₀, by simp⟩
  | @insert a F' _ ih =>
    obtain ⟨J₁, hJ₁, haJ₁⟩ : a ∈ U := hFU (by simp)
    obtain ⟨J₂, hJ₂, hF'J₂⟩ := ih (Set.Subset.trans (by simp) hFU)
    rcases hchain.total hJ₁ hJ₂ with h12 | h21
    · refine ⟨J₂, hJ₂, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨h12 haJ₁, hF'J₂⟩
    · refine ⟨J₁, hJ₁, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨haJ₁, Set.Subset.trans hF'J₂ h21⟩

private lemma isPrime_of_maximal_isNIdealZero {P : Ideal R} (hP : Maximal IsNIdealZero P) :
    P.IsPrime := by
  classical
  refine ⟨isNIdealZero_ne_top hP.prop, fun {a b} hab ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨ha, hb⟩ := hnot
  have hPa_not : ¬ IsNIdealZero (P ⊔ Ideal.span {a}) := fun hPa ↦
    ha (hP.le_of_ge hPa le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))
  have hPb_not : ¬ IsNIdealZero (P ⊔ Ideal.span {b}) := fun hPb ↦
    hb (hP.le_of_ge hPb le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b)))
  change ¬ ∀ F : Finset R, _ → _ at hPa_not hPb_not
  push Not at hPa_not hPb_not
  obtain ⟨F₁, hF₁, hkill₁⟩ := hPa_not
  obtain ⟨F₂, hF₂, hkill₂⟩ := hPb_not
  have hdecomp₁ : ∀ x : F₁, ∃ p ∈ P, ∃ r : R, x.1 = p + r * a := fun x ↦ by
    obtain ⟨p, hp, q, hq, hsum⟩ := Submodule.mem_sup.mp (hF₁ x.2)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    exact ⟨p, hp, r, hsum.symm⟩
  have hdecomp₂ : ∀ y : F₂, ∃ p ∈ P, ∃ r : R, y.1 = p + r * b := fun y ↦ by
    obtain ⟨p, hp, q, hq, hsum⟩ := Submodule.mem_sup.mp (hF₂ y.2)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    exact ⟨p, hp, r, hsum.symm⟩
  choose p₁ hp₁ r₁ hr₁ using hdecomp₁
  choose p₂ hp₂ r₂ hr₂ using hdecomp₂
  let F : Finset R := F₁.attach.image p₁ ∪ F₂.attach.image p₂ ∪ {a * b}
  have hFP : (↑F : Set R) ⊆ (P : Set R) := by
    intro z hz
    simp only [F, Finset.coe_union, Finset.coe_image, Finset.coe_attach, Set.image_univ,
      Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hz
    rcases hz with (⟨x, rfl⟩ | ⟨y, rfl⟩) | rfl
    · exact hp₁ x
    · exact hp₂ y
    · exact hab
  obtain ⟨c, hc0, hcF⟩ := hP.prop F hFP
  have hca : c * a ≠ 0 := by
    intro hca0
    obtain ⟨x, hxF₁, hcx⟩ := hkill₁ c hc0
    apply hcx
    rw [show x = p₁ ⟨x, hxF₁⟩ + r₁ ⟨x, hxF₁⟩ * a from hr₁ ⟨x, hxF₁⟩, mul_add,
      hcF (p₁ ⟨x, hxF₁⟩) (by simp [F])]
    rw [show c * (r₁ ⟨x, hxF₁⟩ * a) = r₁ ⟨x, hxF₁⟩ * (c * a) by ring, hca0, mul_zero, zero_add]
  obtain ⟨y, hyF₂, hcy⟩ := hkill₂ (c * a) hca
  apply hcy
  rw [show y = p₂ ⟨y, hyF₂⟩ + r₂ ⟨y, hyF₂⟩ * b from hr₂ ⟨y, hyF₂⟩, mul_add]
  have h1 : c * a * p₂ ⟨y, hyF₂⟩ = a * (c * p₂ ⟨y, hyF₂⟩) := by ring
  have h2 : c * a * (r₂ ⟨y, hyF₂⟩ * b) = r₂ ⟨y, hyF₂⟩ * (c * (a * b)) := by ring
  rw [h1, hcF (p₂ ⟨y, hyF₂⟩) (by simp [F]), mul_zero,
    h2, hcF (a * b) (by simp [F]), mul_zero, add_zero]

private lemma isMaximalNPrimeZero_iff_maximal_isNIdealZero {P : Ideal R} :
    IsMaximalNPrimeZero P ↔ Maximal IsNIdealZero P := by
  rw [isMaximalNPrimeZero_iff]
  constructor
  · intro hP
    refine ⟨hP.prop.2, fun I hI hPI ↦ ?_⟩
    obtain ⟨M, hIM, hM⟩ := exists_le_maximal_isNIdealZero hI
    have hMP : M ≤ P := hP.le_of_ge ⟨isPrime_of_maximal_isNIdealZero hM, hM.prop⟩ (hPI.trans hIM)
    exact hIM.trans hMP
  · intro hP
    exact ⟨⟨isPrime_of_maximal_isNIdealZero hP, hP.prop⟩,
      fun Q hQ hPQ ↦ hP.le_of_ge hQ.2 hPQ⟩

/-- Every ideal $I$ whose finite subsets all admit nonzero annihilators is contained in a maximal
$N$-prime of $(0)$. -/
theorem exists_le_isMaximalNPrimeZero_of_annihilated {I : Ideal R}
    (hI : ∀ F : Finset R, (↑F : Set R) ⊆ (I : Set R) → ∃ c : R, c ≠ 0 ∧ ∀ x ∈ F, c * x = 0) :
    ∃ P : Ideal R, I ≤ P ∧ IsMaximalNPrimeZero P := by
  obtain ⟨P, hIP, hP⟩ := exists_le_maximal_isNIdealZero hI
  exact ⟨P, hIP, isMaximalNPrimeZero_iff_maximal_isNIdealZero.mpr hP⟩

private lemma mem_nonZeroZeroDivisors_of_mem_isNPrimeZero {P : Ideal R} (hP : IsNPrimeZero P)
    {x : R} (hx0 : x ≠ 0) (hxP : x ∈ P) : x ∈ Ring.nonZeroZeroDivisors R := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  obtain ⟨c, hc0, hcx⟩ := hP.2 {x} (by simpa using hxP)
  exact ⟨hx0, c, hc0, mul_comm c x ▸ hcx x (Finset.mem_singleton_self x)⟩

/-- An element $x \in R$ is a nonzero zero-divisor if and only if $x \neq 0$ and $x$ belongs to at
least one maximal $N$-prime of $(0)$. -/
theorem mem_nonZeroZeroDivisors_iff_exists_isMaximalNPrimeZero {x : R} :
    x ∈ Ring.nonZeroZeroDivisors R ↔ x ≠ 0 ∧ ∃ P : Ideal R, IsMaximalNPrimeZero P ∧ x ∈ P := by
  constructor
  · intro hx
    rw [Ring.mem_nonZeroZeroDivisors_iff] at hx
    obtain ⟨hx0, c, hc0, hxc⟩ := hx
    obtain ⟨P, hle, hP⟩ :=
      exists_le_isMaximalNPrimeZero_of_annihilated (isNIdealZero_annihilator hc0)
    refine ⟨hx0, P, hP, hle ?_⟩
    rw [mem_annihilator_span_singleton_iff, mul_comm]
    exact hxc
  · rintro ⟨hx0, P, hP, hxP⟩
    exact mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP.prop hx0 hxP

private lemma compl_zeroDivisorGraph_reachable_of_mul_ne_zero {x y : Ring.nonZeroZeroDivisors R}
    (h : x.1 * y.1 ≠ 0) : (SimpleGraph.zeroDivisorGraph R)ᶜ.Reachable x y := by
  by_cases hxy : x = y
  · exact hxy ▸ .refl x
  · refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.compl_adj, SimpleGraph.zeroDivisorGraph_adj]
    exact ⟨hxy, fun hadj ↦ h hadj.2⟩

private lemma compl_zeroDivisorGraph_reachable_of_ann_eq
    {P₁ P₂ : Ideal R} (hP₁ : IsNPrimeZero P₁) (hP₂ : IsNPrimeZero P₂)
    (h21 : ¬ P₂ ≤ P₁) {x y : Ring.nonZeroZeroDivisors R}
    (hx : (Ideal.span {x.1}).annihilator = P₁)
    (hy : (Ideal.span {y.1}).annihilator = P₂)
    {w t₁ : R} (hw1 : w ∈ P₁) (hw2 : w ∈ P₂)
    (ht₁_1 : t₁ ∈ P₁) (ht₁_2 : t₁ ∉ P₂) (hwt : w * t₁ ≠ 0) :
    (SimpleGraph.zeroDivisorGraph R)ᶜ.Reachable x y := by
  obtain ⟨v₀, hv₀2, hv₀1⟩ := Set.not_subset.mp h21
  have ht₁_0 : t₁ ≠ 0 := fun h0 ↦ ht₁_2 (h0 ▸ P₂.zero_mem)
  have hv₀_0 : v₀ ≠ 0 := fun h0 ↦ hv₀1 (h0 ▸ P₁.zero_mem)
  have hvw_2 : v₀ + w ∈ P₂ := P₂.add_mem hv₀2 hw2
  have hvw_1 : v₀ + w ∉ P₁ := fun hmem ↦ hv₀1 (by simpa using P₁.sub_mem hmem hw1)
  have hvw_0 : v₀ + w ≠ 0 := fun h0 ↦ hvw_1 (h0 ▸ P₁.zero_mem)
  let vt : Ring.nonZeroZeroDivisors R :=
    ⟨t₁, mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₁ ht₁_0 ht₁_1⟩
  let vv : Ring.nonZeroZeroDivisors R :=
    ⟨v₀, mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₂ hv₀_0 hv₀2⟩
  let vvw : Ring.nonZeroZeroDivisors R :=
    ⟨v₀ + w, mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₂ hvw_0 hvw_2⟩
  have hty : vt.1 * y.1 ≠ 0 := by
    rw [mul_comm]
    exact fun h0 ↦ ht₁_2 (hy ▸ mem_annihilator_span_singleton_iff.mpr h0)
  have hxv : x.1 * vv.1 ≠ 0 :=
    fun h0 ↦ hv₀1 (hx ▸ mem_annihilator_span_singleton_iff.mpr h0)
  have hxvw : x.1 * vvw.1 ≠ 0 :=
    fun h0 ↦ hvw_1 (hx ▸ mem_annihilator_span_singleton_iff.mpr h0)
  by_cases htv : vv.1 * vt.1 = 0
  · have htvw : vvw.1 * vt.1 ≠ 0 := by
      change (v₀ + w) * t₁ ≠ 0
      rw [add_mul, show v₀ * t₁ = 0 from htv, zero_add]
      exact hwt
    exact (compl_zeroDivisorGraph_reachable_of_mul_ne_zero hxvw).trans
      ((compl_zeroDivisorGraph_reachable_of_mul_ne_zero htvw).trans
        (compl_zeroDivisorGraph_reachable_of_mul_ne_zero hty))
  · exact (compl_zeroDivisorGraph_reachable_of_mul_ne_zero hxv).trans
      ((compl_zeroDivisorGraph_reachable_of_mul_ne_zero htv).trans
        (compl_zeroDivisorGraph_reachable_of_mul_ne_zero hty))

/-- Visweswaran's theorem: for a commutative ring $R$ with at least two nonzero zero-divisors,
the complement $\Gamma(R)^c$ of the zero-divisor graph is connected if and only if:
(i) $R$ has a unique maximal $N$-prime $P$ of $(0)$ and $P$ is not a $B$-prime of $(0)$, or
(ii) $R$ has exactly two maximal $N$-primes $P_1 \neq P_2$ of $(0)$ and $P_1 \cap P_2 \neq (0)$,
or (iii) $R$ has at least three maximal $N$-primes of $(0)$. -/
theorem zeroDivisorGraph_compl_connected_iff (hcard : 2 ≤ ENat.card (Ring.nonZeroZeroDivisors R)) :
    (SimpleGraph.zeroDivisorGraph R)ᶜ.Connected ↔
      ((∃! P : Ideal R, IsMaximalNPrimeZero P) ∧
        ∀ P : Ideal R, IsMaximalNPrimeZero P → ¬ IsBPrimeZero P) ∨
      (∃ P₁ P₂ : Ideal R, P₁ ≠ P₂ ∧
        {P : Ideal R | IsMaximalNPrimeZero P} = {P₁, P₂} ∧ (P₁ ⊓ P₂ : Ideal R) ≠ ⊥) ∨
      3 ≤ ENat.card {P : Ideal R | IsMaximalNPrimeZero P} := by
  have _ : Nontrivial (Ring.nonZeroZeroDivisors R) :=
    (ENat.one_lt_card_iff_nontrivial _).mp (lt_of_lt_of_le (by decide) hcard)
  obtain ⟨u₀, -, -⟩ := exists_pair_ne (Ring.nonZeroZeroDivisors R)
  obtain ⟨-, P₀, hP₀, -⟩ := mem_nonZeroZeroDivisors_iff_exists_isMaximalNPrimeZero.mp u₀.2
  let MSet : Set (Ideal R) := {P : Ideal R | IsMaximalNPrimeZero P}
  have hne_M : Nonempty MSet := ⟨⟨P₀, hP₀⟩⟩
  by_cases h3 : 3 ≤ ENat.card MSet
  · refine iff_of_true ?_ (Or.inr (Or.inr h3))
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨u₀, fun y ↦ ?_⟩
    by_cases huy0 : u₀.1 * y.1 = 0
    · obtain ⟨P₁, hle₁, hP₁⟩ :=
        exists_le_isMaximalNPrimeZero_of_annihilated
          (isNIdealZero_annihilator (Ring.mem_nonZeroZeroDivisors_iff.mp u₀.2).1)
      obtain ⟨P₂, hle₂, hP₂⟩ :=
        exists_le_isMaximalNPrimeZero_of_annihilated
          (isNIdealZero_annihilator (Ring.mem_nonZeroZeroDivisors_iff.mp y.2).1)
      have hex3 : ∃ P₃ : Ideal R, IsMaximalNPrimeZero P₃ ∧ P₃ ≠ P₁ ∧ P₃ ≠ P₂ := by
        by_contra hall; push Not at hall
        let two : Fin 2 → MSet := ![⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩]
        have hsurj : ∀ q : MSet, ∃ i : Fin 2, two i = q := fun q ↦ by
          by_cases hq1 : q.1 = P₁
          · exact ⟨0, Subtype.ext hq1.symm⟩
          · exact ⟨1, Subtype.ext (hall q.1 q.2 hq1).symm⟩
        choose idx hidx using hsurj
        have hle2 := ENat.card_le_card_of_injective (f := idx) fun q₁ q₂ h12 ↦ by
          rw [← hidx q₁, ← hidx q₂, h12]
        rw [show ENat.card (Fin 2) = 2 by simp] at hle2
        exact absurd (h3.trans hle2) (by decide)
      obtain ⟨P₃, hP₃, h31, h32⟩ := hex3
      have hnle1 : ¬ P₃ ≤ P₁ := fun hle ↦ h31 (hP₃.eq_of_le hP₁.prop hle)
      have hnle2 : ¬ P₃ ≤ P₂ := fun hle ↦ h32 (hP₃.eq_of_le hP₂.prop hle)
      have hnsub : ¬ ((P₃ : Set R) ⊆ (P₁ : Set R) ∪ (P₂ : Set R)) :=
        fun hsub ↦ (ideal_subset_union_iff.mp hsub).elim hnle1 hnle2
      obtain ⟨z, hz3, hz12⟩ := Set.not_subset.mp hnsub
      have hz1 : z ∉ P₁ := fun h ↦ hz12 (Or.inl h)
      have hz2 : z ∉ P₂ := fun h ↦ hz12 (Or.inr h)
      have hz0 : z ≠ 0 := fun h0 ↦ hz1 (h0 ▸ P₁.zero_mem)
      let vz : Ring.nonZeroZeroDivisors R :=
        ⟨z, mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₃.prop hz0 hz3⟩
      have huz : u₀.1 * vz.1 ≠ 0 :=
        fun h0 ↦ hz1 (hle₁ (mem_annihilator_span_singleton_iff.mpr h0))
      have hzy : vz.1 * y.1 ≠ 0 := by
        rw [mul_comm]
        exact fun h0 ↦ hz2 (hle₂ (mem_annihilator_span_singleton_iff.mpr h0))
      exact (compl_zeroDivisorGraph_reachable_of_mul_ne_zero huz).trans
        (compl_zeroDivisorGraph_reachable_of_mul_ne_zero hzy)
    · exact compl_zeroDivisorGraph_reachable_of_mul_ne_zero huy0
  · push Not at h3
    have hfinM : Finite MSet := ENat.card_lt_top.mp (lt_trans h3 (by decide))
    let _ := Fintype.ofFinite MSet
    have h1le : 1 ≤ Fintype.card MSet := Fintype.card_pos_iff.mpr hne_M
    have hlt3 : Fintype.card MSet < 3 := by
      rw [ENat.card_eq_coe_fintype_card] at h3
      exact_mod_cast h3
    have h12 : Fintype.card MSet = 1 ∨ Fintype.card MSet = 2 := by omega
    rcases h12 with hcard1 | hcard2
    · -- Case 1: Unique maximal N-prime P₀
      have huniq : ∃! P : Ideal R, IsMaximalNPrimeZero P := by
        refine ⟨P₀, hP₀, fun Q hQ ↦ ?_⟩
        have hsub : Subsingleton MSet := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
        exact congrArg Subtype.val (hsub.elim ⟨Q, hQ⟩ ⟨P₀, hP₀⟩)
      have hnot_ii : ¬ ∃ P₁ P₂ : Ideal R, P₁ ≠ P₂ ∧ MSet = {P₁, P₂} ∧ (P₁ ⊓ P₂ : Ideal R) ≠ ⊥ := by
        rintro ⟨P₁, P₂, hne12, hset, -⟩
        obtain ⟨_, -, huniqP⟩ := huniq
        have hP₁M : IsMaximalNPrimeZero P₁ := by
          change P₁ ∈ MSet; rw [hset]; exact Or.inl rfl
        have hP₂M : IsMaximalNPrimeZero P₂ := by
          change P₂ ∈ MSet; rw [hset]; exact Or.inr rfl
        exact hne12 ((huniqP P₁ hP₁M).trans (huniqP P₂ hP₂M).symm)
      have hnot_iii : ¬ 3 ≤ ENat.card MSet := not_le_of_gt h3
      have hQP₀_eq : ∀ Q : Ideal R, IsMaximalNPrimeZero Q → Q = P₀ := fun Q hQ ↦
        (huniq.choose_spec.2 Q hQ).trans (huniq.choose_spec.2 P₀ hP₀).symm
      have hmem_P₀ : ∀ z : Ring.nonZeroZeroDivisors R, z.1 ∈ P₀ := by
        intro z
        obtain ⟨-, Q, hQ, hzQ⟩ := mem_nonZeroZeroDivisors_iff_exists_isMaximalNPrimeZero.mp z.2
        rwa [hQP₀_eq Q hQ] at hzQ
      constructor
      · intro hconn
        refine Or.inl ⟨huniq, fun P hP hBP ↦ ?_⟩
        obtain rfl := hQP₀_eq P hP
        obtain ⟨-, c, hc0, hc_ann⟩ := hBP
        have hcu₀ : c * u₀.1 = 0 :=
          mem_annihilator_span_singleton_iff.mp (hc_ann ▸ hmem_P₀ u₀)
        have hc_zd : c ∈ Ring.nonZeroZeroDivisors R :=
          Ring.mem_nonZeroZeroDivisors_iff.mpr
            ⟨hc0, u₀.1, (Ring.mem_nonZeroZeroDivisors_iff.mp u₀.2).1, hcu₀⟩
        let vc : Ring.nonZeroZeroDivisors R := ⟨c, hc_zd⟩
        obtain ⟨w, hw_ne⟩ : ∃ w : Ring.nonZeroZeroDivisors R, w ≠ vc :=
          exists_ne vc
        obtain ⟨p⟩ := hconn vc w
        cases p with
        | nil => exact hw_ne rfl
        | @cons _ z _ hadj _ =>
          rcases (SimpleGraph.compl_adj _ _ _).mp hadj with ⟨hne, hnadj⟩
          exact hnadj ⟨hne, mem_annihilator_span_singleton_iff.mp (hc_ann ▸ hmem_P₀ z)⟩
      · rintro (⟨_, hnotB⟩ | hii | hiii)
        · rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨u₀, fun y ↦ ?_⟩
          have hnB : ¬ IsBPrimeZero P₀ := hnotB P₀ hP₀
          let Au := (Ideal.span {u₀.1}).annihilator
          let Ay := (Ideal.span {y.1}).annihilator
          have hAu_le : Au ≤ P₀ := by
            obtain ⟨Q, hleQ, hQ⟩ := exists_le_isMaximalNPrimeZero_of_annihilated
              (isNIdealZero_annihilator (Ring.mem_nonZeroZeroDivisors_iff.mp u₀.2).1)
            rwa [hQP₀_eq Q hQ] at hleQ
          have hAy_le : Ay ≤ P₀ := by
            obtain ⟨Q, hleQ, hQ⟩ := exists_le_isMaximalNPrimeZero_of_annihilated
              (isNIdealZero_annihilator (Ring.mem_nonZeroZeroDivisors_iff.mp y.2).1)
            rwa [hQP₀_eq Q hQ] at hleQ
          have hnle_u : ¬ P₀ ≤ Au := fun hle ↦
            hnB ⟨hP₀.prop.1, u₀.1, (Ring.mem_nonZeroZeroDivisors_iff.mp u₀.2).1,
              le_antisymm hle hAu_le⟩
          have hnle_y : ¬ P₀ ≤ Ay := fun hle ↦
            hnB ⟨hP₀.prop.1, y.1, (Ring.mem_nonZeroZeroDivisors_iff.mp y.2).1,
              le_antisymm hle hAy_le⟩
          have hnsub : ¬ ((P₀ : Set R) ⊆ (Au : Set R) ∪ (Ay : Set R)) :=
            fun hsub ↦ (ideal_subset_union_iff.mp hsub).elim hnle_u hnle_y
          obtain ⟨z, hzP, hzAuAy⟩ := Set.not_subset.mp hnsub
          have hzAu : z ∉ Au := fun h ↦ hzAuAy (Or.inl h)
          have hzAy : z ∉ Ay := fun h ↦ hzAuAy (Or.inr h)
          have hz0 : z ≠ 0 := fun h0 ↦ hzAu (h0 ▸ Au.zero_mem)
          let vz : Ring.nonZeroZeroDivisors R :=
            ⟨z, mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₀.prop hz0 hzP⟩
          have huz : u₀.1 * vz.1 ≠ 0 :=
            fun h0 ↦ hzAu (mem_annihilator_span_singleton_iff.mpr h0)
          have hzy : vz.1 * y.1 ≠ 0 := by
            rw [mul_comm]
            exact fun h0 ↦ hzAy (mem_annihilator_span_singleton_iff.mpr h0)
          exact (compl_zeroDivisorGraph_reachable_of_mul_ne_zero huz).trans
            (compl_zeroDivisorGraph_reachable_of_mul_ne_zero hzy)
        · exact (hnot_ii hii).elim
        · exact (hnot_iii hiii).elim
    · -- Case 2: Exactly two maximal N-primes P₁ ≠ P₂
      have _ : Nontrivial MSet := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, hne_sub⟩ := exists_pair_ne MSet
      have hP12_ne : P₁ ≠ P₂ := fun h ↦ hne_sub (Subtype.ext h)
      have hMSet_eq : MSet = {P₁, P₂} := by
        classical
        have hpair : ({⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩} : Finset MSet).card = 2 :=
          Finset.card_pair hne_sub
        have huniv : ({⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩} : Finset MSet) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, hcard2, hpair])
        ext Q
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hQ ↦ ?_, ?_⟩
        · have hmem : (⟨Q, hQ⟩ : MSet) ∈ ({⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩} : Finset MSet) := by
            rw [huniv]; exact Finset.mem_univ _
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact Or.inl (congrArg Subtype.val h1)
          · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h2))
        · rintro (rfl | rfl) <;> assumption
      have hnle12 : ¬ P₁ ≤ P₂ := fun hle ↦ hP12_ne (hP₁.eq_of_le hP₂.prop hle)
      have hnle21 : ¬ P₂ ≤ P₁ := fun hle ↦ hP12_ne (hP₂.eq_of_le hP₁.prop hle).symm
      have hnot_i : ¬ ((∃! P : Ideal R, IsMaximalNPrimeZero P) ∧
          ∀ P : Ideal R, IsMaximalNPrimeZero P → ¬ IsBPrimeZero P) := by
        rintro ⟨⟨Q, -, hQ⟩, -⟩
        exact hP12_ne ((hQ P₁ hP₁).trans (hQ P₂ hP₂).symm)
      have hnot_iii : ¬ 3 ≤ ENat.card MSet := not_le_of_gt h3
      constructor
      · intro hconn
        refine Or.inr (Or.inl ⟨P₁, P₂, hP12_ne, hMSet_eq, ?_⟩)
        intro hinf_bot
        obtain ⟨a₁, ha₁_1, ha₁_2⟩ := Set.not_subset.mp hnle12
        obtain ⟨a₂, ha₂_2, ha₂_1⟩ := Set.not_subset.mp hnle21
        have ha₁_0 : a₁ ≠ 0 := fun h0 ↦ ha₁_2 (h0 ▸ P₂.zero_mem)
        have ha₂_0 : a₂ ≠ 0 := fun h0 ↦ ha₂_1 (h0 ▸ P₁.zero_mem)
        let va₁ : Ring.nonZeroZeroDivisors R :=
          ⟨a₁, mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₁.prop ha₁_0 ha₁_1⟩
        let va₂ : Ring.nonZeroZeroDivisors R :=
          ⟨a₂, mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₂.prop ha₂_0 ha₂_2⟩
        let _ : Nonempty (Ring.nonZeroZeroDivisors R) := ⟨va₁⟩
        have hjoin := (compl_connected_iff_not_join (SimpleGraph.zeroDivisorGraph R)).mp hconn
        let A : Set (Ring.nonZeroZeroDivisors R) := {z | z.1 ∈ P₁}
        obtain ⟨x, hxA, y, hyAc, hnadj⟩ := hjoin A ⟨va₁, ha₁_1⟩ ⟨va₂, ha₂_1⟩
        apply hnadj
        rw [SimpleGraph.zeroDivisorGraph_adj]
        refine ⟨fun hxy ↦ hyAc (hxy ▸ hxA), ?_⟩
        obtain ⟨-, Q, hQ, hyQ⟩ := mem_nonZeroZeroDivisors_iff_exists_isMaximalNPrimeZero.mp y.2
        have hQmem : Q ∈ ({P₁, P₂} : Set (Ideal R)) := hMSet_eq ▸ hQ
        have hyP₂ : y.1 ∈ P₂ := by
          rcases hQmem with rfl | rfl
          · exact (hyAc hyQ).elim
          · exact hyQ
        have hprod_mem : x.1 * y.1 ∈ (P₁ ⊓ P₂ : Ideal R) :=
          ⟨P₁.mul_mem_right y.1 hxA, P₂.mul_mem_left x.1 hyP₂⟩
        rwa [hinf_bot, Submodule.mem_bot] at hprod_mem
      · rintro (hi | ⟨Q₁, Q₂, _, hQeq, hQinf⟩ | hiii)
        · exact (hnot_i hi).elim
        · have hinf_ne_bot : (P₁ ⊓ P₂ : Ideal R) ≠ ⊥ := by
            have hPQ : ({P₁, P₂} : Set (Ideal R)) = {Q₁, Q₂} := hMSet_eq.symm.trans hQeq
            have hP1Q : P₁ = Q₁ ∨ P₁ = Q₂ := by
              simpa using (Set.ext_iff.mp hPQ P₁).mp (Or.inl rfl)
            have hP2Q : P₂ = Q₁ ∨ P₂ = Q₂ := by
              simpa using (Set.ext_iff.mp hPQ P₂).mp (Or.inr rfl)
            rcases hP1Q with rfl | rfl <;> rcases hP2Q with h2 | h2
            · exact (hP12_ne h2.symm).elim
            · subst h2; exact hQinf
            · subst h2; rwa [inf_comm]
            · exact (hP12_ne h2.symm).elim
          have hno_common_kill : ∀ c : R, c ≠ 0 →
              ¬ ((P₁ : Set R) ⊆ (Ideal.span {c}).annihilator ∧
                (P₂ : Set R) ⊆ (Ideal.span {c}).annihilator) := by
            rintro c hc0 ⟨hc1, hc2⟩
            obtain ⟨Q, hleQ, hQ⟩ :=
              exists_le_isMaximalNPrimeZero_of_annihilated (isNIdealZero_annihilator hc0)
            have hQ12 : Q ∈ ({P₁, P₂} : Set (Ideal R)) := hMSet_eq ▸ hQ
            rcases hQ12 with rfl | rfl
            · exact hnle21 (Set.Subset.trans hc2 hleQ)
            · exact hnle12 (Set.Subset.trans hc1 hleQ)
          rw [SimpleGraph.connected_iff_exists_forall_reachable]
          refine ⟨u₀, fun y ↦ ?_⟩
          by_cases huy0 : u₀.1 * y.1 = 0
          · let Au := (Ideal.span {u₀.1}).annihilator
            let Ay := (Ideal.span {y.1}).annihilator
            by_cases hexz : ∃ z : R, (z ∈ P₁ ∨ z ∈ P₂) ∧ z ∉ Au ∧ z ∉ Ay
            · obtain ⟨z, hz12, hzAu, hzAy⟩ := hexz
              have hz0 : z ≠ 0 := fun h0 ↦ hzAu (h0 ▸ Au.zero_mem)
              have hz_zd : z ∈ Ring.nonZeroZeroDivisors R := by
                rcases hz12 with hz1 | hz2
                · exact mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₁.prop hz0 hz1
                · exact mem_nonZeroZeroDivisors_of_mem_isNPrimeZero hP₂.prop hz0 hz2
              let vz : Ring.nonZeroZeroDivisors R := ⟨z, hz_zd⟩
              have huz : u₀.1 * vz.1 ≠ 0 :=
                fun h0 ↦ hzAu (mem_annihilator_span_singleton_iff.mpr h0)
              have hzy : vz.1 * y.1 ≠ 0 := by
                rw [mul_comm]
                exact fun h0 ↦ hzAy (mem_annihilator_span_singleton_iff.mpr h0)
              exact (compl_zeroDivisorGraph_reachable_of_mul_ne_zero huz).trans
                (compl_zeroDivisorGraph_reachable_of_mul_ne_zero hzy)
            · push Not at hexz
              have hsub1 : (P₁ : Set R) ⊆ (Au : Set R) ∪ (Ay : Set R) := fun z hz ↦ by
                by_cases hAu : z ∈ Au
                · exact Or.inl hAu
                · exact Or.inr (hexz z (Or.inl hz) hAu)
              have hsub2 : (P₂ : Set R) ⊆ (Au : Set R) ∪ (Ay : Set R) := fun z hz ↦ by
                by_cases hAu : z ∈ Au
                · exact Or.inl hAu
                · exact Or.inr (hexz z (Or.inr hz) hAu)
              have hAu_eq_or : ∀ {Q : Ideal R}, Q ∈ ({P₁, P₂} : Set (Ideal R)) →
                  ∀ {A : Ideal R}, IsNIdealZero A → Q ≤ A → A = Q := by
                intro Q hQ A hA hQA
                obtain ⟨M, hAM, hM⟩ := exists_le_maximal_isNIdealZero hA
                have hMM : M ∈ ({P₁, P₂} : Set (Ideal R)) :=
                  hMSet_eq ▸ isMaximalNPrimeZero_iff_maximal_isNIdealZero.mpr hM
                rcases hQ with rfl | rfl <;> rcases hMM with rfl | rfl
                · exact le_antisymm hAM hQA
                · exact (hnle12 (hQA.trans hAM)).elim
                · exact (hnle21 (hQA.trans hAM)).elim
                · exact le_antisymm hAM hQA
              have hu0 : u₀.1 ≠ 0 := (Ring.mem_nonZeroZeroDivisors_iff.mp u₀.2).1
              have hy0 : y.1 ≠ 0 := (Ring.mem_nonZeroZeroDivisors_iff.mp y.2).1
              obtain ⟨w, hw_mem, hw0⟩ : ∃ w ∈ (P₁ ⊓ P₂ : Ideal R), w ≠ 0 :=
                Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
              have hw_not_kill := hno_common_kill w hw0
              have hex_wt : ∃ t : R, (t ∈ P₁ ∨ t ∈ P₂) ∧ w * t ≠ 0 := by
                by_contra hall; push Not at hall
                exact hw_not_kill
                  ⟨fun t ht ↦ mem_annihilator_span_singleton_iff.mpr (hall t (Or.inl ht)),
                   fun t ht ↦ mem_annihilator_span_singleton_iff.mpr (hall t (Or.inr ht))⟩
              obtain ⟨t, ht12, hwt⟩ := hex_wt
              have hex_sep : (∃ t₁ ∈ P₁, t₁ ∉ P₂ ∧ w * t₁ ≠ 0) ∨
                  (∃ t₂ ∈ P₂, t₂ ∉ P₁ ∧ w * t₂ ≠ 0) := by
                rcases ht12 with ht1 | ht2
                · by_cases ht2' : t ∈ P₂
                  · obtain ⟨p, hp1, hp2⟩ := Set.not_subset.mp hnle12
                    by_cases hwp : w * p = 0
                    · refine Or.inl ⟨p + t, P₁.add_mem hp1 ht1,
                        fun hm ↦ hp2 (by simpa using P₂.sub_mem hm ht2'), ?_⟩
                      rw [mul_add, hwp, zero_add]; exact hwt
                    · exact Or.inl ⟨p, hp1, hp2, hwp⟩
                  · exact Or.inl ⟨t, ht1, ht2', hwt⟩
                · by_cases ht1' : t ∈ P₁
                  · obtain ⟨q, hq2, hq1⟩ := Set.not_subset.mp hnle21
                    by_cases hwq : w * q = 0
                    · refine Or.inr ⟨q + t, P₂.add_mem hq2 ht2,
                        fun hm ↦ hq1 (by simpa using P₁.sub_mem hm ht1'), ?_⟩
                      rw [mul_add, hwq, zero_add]; exact hwt
                    · exact Or.inr ⟨q, hq2, hq1, hwq⟩
                  · exact Or.inr ⟨t, ht2, ht1', hwt⟩
              rcases ideal_subset_union_iff.mp hsub1 with h1u | h1y <;>
                rcases ideal_subset_union_iff.mp hsub2 with h2u | h2y
              · exact (hno_common_kill u₀.1 hu0 ⟨h1u, h2u⟩).elim
              · have hAuP₁ : Au = P₁ :=
                  hAu_eq_or (Or.inl rfl) (isNIdealZero_annihilator hu0) h1u
                have hAyP₂ : Ay = P₂ :=
                  hAu_eq_or (Or.inr rfl) (isNIdealZero_annihilator hy0) h2y
                rcases hex_sep with ⟨t₁, ht₁_1, ht₁_2, hwt₁⟩ | ⟨t₂, ht₂_2, ht₂_1, hwt₂⟩
                · exact compl_zeroDivisorGraph_reachable_of_ann_eq
                    hP₁.prop hP₂.prop hnle21 hAuP₁ hAyP₂ hw_mem.1 hw_mem.2 ht₁_1 ht₁_2 hwt₁
                · exact (compl_zeroDivisorGraph_reachable_of_ann_eq
                    hP₂.prop hP₁.prop hnle12 hAyP₂ hAuP₁ hw_mem.2 hw_mem.1 ht₂_2 ht₂_1 hwt₂).symm
              · have hAuP₂ : Au = P₂ :=
                  hAu_eq_or (Or.inr rfl) (isNIdealZero_annihilator hu0) h2u
                have hAyP₁ : Ay = P₁ :=
                  hAu_eq_or (Or.inl rfl) (isNIdealZero_annihilator hy0) h1y
                rcases hex_sep with ⟨t₁, ht₁_1, ht₁_2, hwt₁⟩ | ⟨t₂, ht₂_2, ht₂_1, hwt₂⟩
                · exact (compl_zeroDivisorGraph_reachable_of_ann_eq
                    hP₁.prop hP₂.prop hnle21 hAyP₁ hAuP₂ hw_mem.1 hw_mem.2 ht₁_1 ht₁_2 hwt₁).symm
                · exact compl_zeroDivisorGraph_reachable_of_ann_eq
                    hP₂.prop hP₁.prop hnle12 hAuP₂ hAyP₁ hw_mem.2 hw_mem.1 ht₂_2 ht₂_1 hwt₂
              · exact (hno_common_kill y.1 hy0 ⟨h1y, h2y⟩).elim
          · exact compl_zeroDivisorGraph_reachable_of_mul_ne_zero huy0
        · exact (hnot_iii hiii).elim

/-- Concrete `IsBPrimeZero` witness on `ZMod 6`:
$\mathrm{ann}_{\mathbb{Z}_6}(3) = \langle 2 \rangle$ is a Bourbaki associated prime of $(0)$. -/
theorem isBPrimeZero_annihilator_three_zmod_six :
    IsBPrimeZero (Ideal.span {(3 : ZMod 6)}).annihilator := by
  refine ⟨⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩, 3, by decide, rfl⟩
  · have h1 : (1 : ZMod 6) ∈ (Ideal.span {(3 : ZMod 6)}).annihilator := htop ▸ Submodule.mem_top
    exact absurd (mem_annihilator_span_singleton_iff.mp h1) (by decide)
  · simp only [mem_annihilator_span_singleton_iff] at hxy ⊢
    exact (by decide : ∀ x y : ZMod 6, 3 * (x * y) = 0 → 3 * x = 0 ∨ 3 * y = 0) x y hxy

end VisweswaranTheorem

/-! ### 4. Central-Cover Distance in $\Gamma_s^*(R)$ (Lemma 4.4 and Counterexample) -/

section CentralCoverDistance

section GeneralPQBaer
variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

/-- The central cover $C(a)$ of a vertex $a \in V(\Gamma_s^*(R))$ in a p.q.-Baer $*$-ring $R$,
bundled as a vertex of $\Gamma_s^*(R)$. -/
noncomputable def centralCoverVert (a : strongZeroDivisorSet R) : strongZeroDivisorSet R :=
  ⟨centralCover (a : R), by
    rw [mem_strongZeroDivisorSet_iff_centralCover, centralCover_idem]
    exact mem_strongZeroDivisorSet_iff_centralCover.mp a.2⟩

theorem centralCoverVert_def (a : strongZeroDivisorSet R) :
    (centralCoverVert a : R) = centralCover (a : R) := rfl

@[simp, grind =] theorem coe_centralCoverVert (a : strongZeroDivisorSet R) :
    (centralCoverVert a : R) = centralCover (a : R) := rfl

theorem centralCover_centralCoverVert (a : strongZeroDivisorSet R) :
    centralCover (centralCoverVert a : R) = centralCover (a : R) := centralCover_idem (a : R)

@[simp] theorem centralCoverVert_idem (a : strongZeroDivisorSet R) :
    centralCoverVert (centralCoverVert a) = centralCoverVert a :=
  Subtype.ext (centralCover_idem (a : R))

theorem strongZeroDivisorGraph_adj_centralCoverVert_left {a b : strongZeroDivisorSet R} :
    (strongZeroDivisorGraph R).Adj (centralCoverVert a) b ↔ (strongZeroDivisorGraph R).Adj a b := by
  rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
    strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero, coe_centralCoverVert,
    centralCover_idem]

theorem strongZeroDivisorGraph_adj_centralCoverVert_right {a b : strongZeroDivisorSet R} :
    (strongZeroDivisorGraph R).Adj a (centralCoverVert b) ↔ (strongZeroDivisorGraph R).Adj a b := by
  rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
    strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero, coe_centralCoverVert,
    centralCover_idem]

/-- Graph endomorphism of $\Gamma_s^*(R)$ sending each vertex $a$ to its central cover $C(a)$. -/
noncomputable def centralCoverHom : strongZeroDivisorGraph R →g strongZeroDivisorGraph R where
  toFun := centralCoverVert
  map_rel' hadj := by
    rwa [strongZeroDivisorGraph_adj_centralCoverVert_left,
      strongZeroDivisorGraph_adj_centralCoverVert_right]

private lemma exists_walk_eq_length_of_centralCover_eq_left
    {x x' z : strongZeroDivisorSet R} (hcc : centralCover (x : R) = centralCover (x' : R))
    (p : (strongZeroDivisorGraph R).Walk x z) (hne : x ≠ z) :
    ∃ p' : (strongZeroDivisorGraph R).Walk x' z, p'.length = p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ m _ hadj rest =>
    have hadj' : (strongZeroDivisorGraph R).Adj x' m := by
      rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero, ← hcc]
      exact strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero.mp hadj
    exact ⟨SimpleGraph.Walk.cons hadj' rest, rfl⟩

/-- Sharp central-cover extended-distance theorem: in a p.q.-Baer $*$-ring $R$, whenever
$C(a) \neq C(b)$ or $a = b$, the extended distance between $a$ and $b$ in $\Gamma_s^*(R)$ equals
the extended distance between $C(a)$ and $C(b)$. -/
theorem edist_eq_edist_centralCover {a b : strongZeroDivisorSet R}
    (h : centralCover (a : R) ≠ centralCover (b : R) ∨ a = b) :
    (strongZeroDivisorGraph R).edist a b =
      (strongZeroDivisorGraph R).edist (centralCoverVert a) (centralCoverVert b) := by
  rcases h with hne_cc | rfl
  · refine le_antisymm ?_
      (centralCoverHom.edist_le a b :
        (strongZeroDivisorGraph R).edist (centralCoverVert a) (centralCoverVert b) ≤ _)
    by_cases htop : (strongZeroDivisorGraph R).edist (centralCoverVert a) (centralCoverVert b) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
      have hne_cv : centralCoverVert a ≠ centralCoverVert b :=
        fun heq ↦ hne_cc (congrArg Subtype.val heq)
      obtain ⟨p₁, hp₁⟩ :=
        exists_walk_eq_length_of_centralCover_eq_left (centralCover_idem (a : R)) p hne_cv
      have hne_ab : centralCoverVert b ≠ a := fun heq ↦ hne_cc <| by
        simpa [centralCover_idem] using congrArg (centralCover ∘ Subtype.val) heq.symm
      obtain ⟨p₂, hp₂⟩ :=
        exists_walk_eq_length_of_centralCover_eq_left (centralCover_idem (b : R)) p₁.reverse hne_ab
      calc
        (strongZeroDivisorGraph R).edist a b ≤ p₂.reverse.length := p₂.reverse.edist_le
        _ = p.length := by
          rw [SimpleGraph.Walk.length_reverse, hp₂, SimpleGraph.Walk.length_reverse, hp₁]
        _ = (strongZeroDivisorGraph R).edist (centralCoverVert a) (centralCoverVert b) := hp
  · simp

/-- Sharp central-cover `ℕ`-valued distance theorem: whenever $C(a) \neq C(b)$ or $a = b$,
$d(a, b) = d(C(a), C(b))$ in $\Gamma_s^*(R)$. -/
theorem dist_eq_dist_centralCover {a b : strongZeroDivisorSet R}
    (h : centralCover (a : R) ≠ centralCover (b : R) ∨ a = b) :
    (strongZeroDivisorGraph R).dist a b =
      (strongZeroDivisorGraph R).dist (centralCoverVert a) (centralCoverVert b) :=
  congrArg ENat.toNat (edist_eq_edist_centralCover h)

/-- Biconditional form of central-cover extended distance for any $n \in \mathbb{N}_\infty$ when
$C(a) \neq C(b)$ or $a = b$. -/
theorem edist_eq_iff_edist_centralCover_eq {a b : strongZeroDivisorSet R}
    (h : centralCover (a : R) ≠ centralCover (b : R) ∨ a = b) (n : ℕ∞) :
    (strongZeroDivisorGraph R).edist a b = n ↔
      (strongZeroDivisorGraph R).edist (centralCoverVert a) (centralCoverVert b) = n := by
  rw [edist_eq_edist_centralCover h]

/-- Biconditional form of central-cover `ℕ`-distance for any $n \in \mathbb{N}$ when
$C(a) \neq C(b)$ or $a = b$. -/
theorem dist_eq_iff_dist_centralCover_eq {a b : strongZeroDivisorSet R}
    (h : centralCover (a : R) ≠ centralCover (b : R) ∨ a = b) (n : ℕ) :
    (strongZeroDivisorGraph R).dist a b = n ↔
      (strongZeroDivisorGraph R).dist (centralCoverVert a) (centralCoverVert b) = n := by
  rw [dist_eq_dist_centralCover h]

/-- Distinct vertices $a \neq b$ in $\Gamma_s^*(R)$ sharing the same central cover $C(a) = C(b)$
have extended distance $2$ (via $1 - C(a)$). -/
theorem edist_eq_two_of_ne_of_centralCover_eq {a b : strongZeroDivisorSet R}
    (hab : a ≠ b) (hcc : centralCover (a : R) = centralCover (b : R)) :
    (strongZeroDivisorGraph R).edist a b = 2 := by
  obtain ⟨hc0, hc1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  have hcp_compl : IsCentralProjection (1 - centralCover (a : R)) :=
    (isCentralProjection_centralCover (a : R)).one_sub
  let w : strongZeroDivisorSet R := ⟨1 - centralCover (a : R),
    hcp_compl.mem_strongZeroDivisorSet (sub_ne_zero.mpr hc1.symm)
      (fun h1 ↦ hc0 (sub_eq_self.mp h1))⟩
  rw [SimpleGraph.edist_eq_two_iff]
  refine ⟨hab, ?_, ⟨w, ?_⟩⟩
  · rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero, ← hcc,
      (isCentralProjection_centralCover (a : R)).mul_self]
    exact hc0
  · rw [SimpleGraph.mem_commonNeighbors,
      strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      show centralCover (w : R) = 1 - centralCover (a : R) from
        centralCover_of_isCentralProjection hcp_compl, ← hcc]
    exact ⟨(isCentralProjection_centralCover (a : R)).1.mul_one_sub_self,
      (isCentralProjection_centralCover (a : R)).1.mul_one_sub_self⟩

end GeneralPQBaer

/-- Counterexample on `ZMod 6` showing that $d(a, b) = d(C(a), C(b))$ fails when $a \neq b$ share
the same central cover: $a = 2$ and $b = 4$ satisfy $d(2, 4) = 2$ while $C(2) = C(4) = 4$, so
$d(C(2), C(4)) = 0$. -/
theorem counterexample_lem4_4_zmod_six :
    ∃ a b : strongZeroDivisorSet (ZMod 6),
      (strongZeroDivisorGraph (ZMod 6)).edist a b = 2 ∧
      (strongZeroDivisorGraph (ZMod 6)).dist a b = 2 ∧
      centralCover (a : ZMod 6) = centralCover (b : ZMod 6) ∧
      (strongZeroDivisorGraph (ZMod 6)).edist (centralCoverVert a) (centralCoverVert b) = 0 ∧
      (strongZeroDivisorGraph (ZMod 6)).dist (centralCoverVert a) (centralCoverVert b) = 0 := by
  have h2 : (2 : ZMod 6) ∈ strongZeroDivisorSet (ZMod 6) := by
    rw [strongZeroDivisorSet_zmod_six]; simp
  have h4 : (4 : ZMod 6) ∈ strongZeroDivisorSet (ZMod 6) := by
    rw [strongZeroDivisorSet_zmod_six]; simp
  have hcp4 : IsCentralProjection (4 : ZMod 6) := by
    rw [isCentralProjection_iff]
    exact ⟨⟨show (4 : ZMod 6) * 4 = 4 by decide, star_trivial _⟩,
      Subring.mem_center_iff.mpr fun r ↦ mul_comm r 4⟩
  have hcc2 : centralCover (2 : ZMod 6) = 4 := by
    symm; apply HasCentralCover.eq_centralCover; rw [hasCentralCover_iff]
    refine ⟨hcp4, by decide, fun g hg hg2 ↦ ?_⟩
    exact (by decide : ∀ g : ZMod 6, g * g = g → g * 2 = 2 → (4 : ZMod 6) * g = 4) g hg.mul_self hg2
  have hcc4 : centralCover (4 : ZMod 6) = 4 := centralCover_of_isCentralProjection hcp4
  let va : strongZeroDivisorSet (ZMod 6) := ⟨2, h2⟩
  let vb : strongZeroDivisorSet (ZMod 6) := ⟨4, h4⟩
  have hab_ne : va ≠ vb := fun h ↦ (by decide : (2 : ZMod 6) ≠ 4) (congrArg Subtype.val h)
  have hcc_eq : centralCover (va : ZMod 6) = centralCover (vb : ZMod 6) := hcc2.trans hcc4.symm
  have hedist2 : (strongZeroDivisorGraph (ZMod 6)).edist va vb = 2 :=
    edist_eq_two_of_ne_of_centralCover_eq hab_ne hcc_eq
  have hcv_eq : centralCoverVert va = centralCoverVert vb := Subtype.ext hcc_eq
  refine ⟨va, vb, hedist2, ?_, hcc_eq, by simp [hcv_eq], by simp [hcv_eq]⟩
  change ((strongZeroDivisorGraph (ZMod 6)).edist va vb).toNat = 2
  rw [hedist2]; rfl

end CentralCoverDistance

/-! ### 5. Complete Bipartite Structure when $|CP(R)| = 4$ (Proposition 4.5) -/

section CardCentralProjectionsFour
variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

omit [IsPQBaerStarRing R] in
private lemma nontrivial_of_four_le_card_centralProjections
    (h : 4 ≤ ENat.card (centralProjections R)) : Nontrivial R := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hle1 : ENat.card (centralProjections R) ≤ ENat.card Unit :=
    ENat.card_le_card_of_injective (f := fun _ ↦ ()) fun x y _ ↦ Subsingleton.elim x y
  rw [show ENat.card Unit = 1 by simp] at hle1
  exact absurd (h.trans hle1) (by decide)

/-- In a p.q.-Baer $*$-ring $R$ with $|CP(R)| = 4$, there exists a nontrivial central projection
$e$ such that $CP(R) = \{0, 1, e, 1 - e\}$. -/
theorem exists_centralProjections_eq_four_of_card_eq_four
    (hcard : ENat.card (centralProjections R) = 4) :
    ∃ e : R, IsCentralProjection e ∧ e ≠ 0 ∧ e ≠ 1 ∧
      centralProjections R = {0, 1, e, 1 - e} := by
  have _ : Nontrivial R := nontrivial_of_four_le_card_centralProjections (by rw [hcard])
  obtain ⟨a⟩ :=
    nonempty_strongZeroDivisorSet_iff_four_le_card_centralProjections.mpr (by rw [hcard])
  let e : R := centralCover (a : R)
  have he : IsCentralProjection e := isCentralProjection_centralCover (a : R)
  obtain ⟨he0, he1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  refine ⟨e, he, he0, he1, ?_⟩
  classical
  have hfin : Finite (centralProjections R) := ENat.card_lt_top.mp (by rw [hcard]; decide)
  let _ := Fintype.ofFinite (centralProjections R)
  have hcard_fin : Fintype.card (centralProjections R) = 4 :=
    Nat.cast_injective (ENat.card_eq_coe_fintype_card.symm.trans hcard)
  let pe : centralProjections R := ⟨e, he⟩
  let pec : centralProjections R := ⟨1 - e, he.one_sub⟩
  have h0_not : (⊥ : centralProjections R) ∉ ({⊤, pe, pec} : Finset (centralProjections R)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      centralProjections_coe_bot, centralProjections_coe_top, not_or]
    exact ⟨zero_ne_one, he0.symm, fun h ↦ he1 (sub_eq_zero.mp h.symm).symm⟩
  have h1_not : (⊤ : centralProjections R) ∉ ({pe, pec} : Finset (centralProjections R)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      centralProjections_coe_top, not_or]
    exact ⟨he1.symm, fun h ↦ he0 (sub_eq_self.mp h.symm)⟩
  have he_not : pe ∉ ({pec} : Finset (centralProjections R)) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff]
    exact (centralProjection_one_sub_ne_self he).symm
  have h4 : ({⊥, ⊤, pe, pec} : Finset (centralProjections R)).card = 4 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h1_not,
      Finset.card_insert_of_notMem he_not, Finset.card_singleton]
  have huniv : ({⊥, ⊤, pe, pec} : Finset (centralProjections R)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, hcard_fin, h4])
  ext x
  simp only [mem_centralProjections, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hmem : (⟨x, hx⟩ : centralProjections R) ∈
        ({⊥, ⊤, pe, pec} : Finset (centralProjections R)) := by
      rw [huniv]; exact Finset.mem_univ _
    simpa [Subtype.ext_iff] using hmem
  · rintro (rfl | rfl | rfl | rfl)
    exacts [.zero, .one, he, he.one_sub]

/-- Every element of $C_e$ for a nontrivial central projection $e$ belongs to
$V(\Gamma_s^*(R))$. -/
theorem centralCoverClass_subset_strongZeroDivisorSet {e : R} (he0 : e ≠ 0) (he1 : e ≠ 1) :
    centralCoverClass e ⊆ strongZeroDivisorSet R := fun _ ha ↦ by
  rw [mem_strongZeroDivisorSet_iff_centralCover, mem_centralCoverClass.mp ha]
  exact ⟨he0, he1⟩

/-- When $CP(R) = \{0, 1, e, 1 - e\}$ for a nontrivial central projection $e$, the vertex set
$V(\Gamma_s^*(R))$ is the disjoint union $C_e \cup C_{1 - e}$ of two nonempty classes. -/
theorem strongZeroDivisorSet_eq_union_centralCoverClass {e : R}
    (he : IsCentralProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hcp : centralProjections R = {0, 1, e, 1 - e}) :
    strongZeroDivisorSet R = centralCoverClass e ∪ centralCoverClass (1 - e) ∧
      Disjoint (centralCoverClass e) (centralCoverClass (1 - e)) ∧
      (centralCoverClass e).Nonempty ∧ (centralCoverClass (1 - e)).Nonempty := by
  have _ : Nontrivial R := ⟨⟨e, 0, he0⟩⟩
  refine ⟨Set.Subset.antisymm (fun a ha ↦ ?_) ?_,
    Set.disjoint_left.mpr fun a ha1 ha2 ↦ centralProjection_one_sub_ne_self he
      ((mem_centralCoverClass.mp ha2).symm.trans (mem_centralCoverClass.mp ha1)),
    ⟨e, self_mem_centralCoverClass he⟩, ⟨1 - e, self_mem_centralCoverClass he.one_sub⟩⟩
  · obtain ⟨hc0, hc1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp ha
    rcases (hcp ▸ centralCover_mem_centralProjections a :
        centralCover a ∈ ({0, 1, e, 1 - e} : Set R)) with h0 | h1 | he' | hec
    exacts [(hc0 h0).elim, (hc1 h1).elim, Or.inl he', Or.inr hec]
  · exact Set.union_subset (centralCoverClass_subset_strongZeroDivisorSet he0 he1)
      (centralCoverClass_subset_strongZeroDivisorSet
        (sub_ne_zero.mpr he1.symm) (fun h1 ↦ he0 (sub_eq_self.mp h1)))

/-- Explicit graph isomorphism $\Gamma_s^*(R) \simeq_g K_{|C_e|, |C_{1-e}|}$ when
$CP(R) = \{0, 1, e, 1 - e\}$ for a nontrivial central projection $e$. -/
noncomputable def completeBipartiteIsoOfCentralProjectionsEqFour {e : R}
    (he : IsCentralProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hcp : centralProjections R = {0, 1, e, 1 - e}) :
    strongZeroDivisorGraph R ≃g
      completeBipartiteGraph (centralCoverClass e) (centralCoverClass (1 - e)) := by
  classical
  have _ : Nontrivial R := ⟨⟨e, 0, he0⟩⟩
  have hpart := strongZeroDivisorSet_eq_union_centralCoverClass he he0 he1 hcp
  have h1e_ne0 : 1 - e ≠ 0 := sub_ne_zero.mpr he1.symm
  have h1e_ne_e : 1 - e ≠ e := centralProjection_one_sub_ne_self he
  refine SimpleGraph.Iso.symm
    { toFun := fun
        | .inl x => ⟨x.1, centralCoverClass_subset_strongZeroDivisorSet he0 he1 x.2⟩
        | .inr y => ⟨y.1, hpart.1.symm ▸ Or.inr y.2⟩
      invFun := fun v ↦
        if hv : centralCover (v : R) = e then .inl ⟨v.1, hv⟩
        else .inr ⟨v.1, ((Set.ext_iff.mp hpart.1 v.1).mp v.2).resolve_left hv⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · rw [mem_centralCoverClass] at hx; simp [hx]
        · rw [mem_centralCoverClass] at hy; simp [hy, h1e_ne_e]
      right_inv := fun v ↦ by by_cases hv : centralCover (v : R) = e <;> simp [hv]
      map_rel_iff' := @fun u v ↦ by
        cases u <;> cases v
        · rename_i x y
          rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
          simp [mem_centralCoverClass.mp x.2, mem_centralCoverClass.mp y.2, he.mul_self, he0]
        · rename_i x y
          rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
          simp [mem_centralCoverClass.mp x.2, mem_centralCoverClass.mp y.2,
            he.1.mul_one_sub_self]
        · rename_i x y
          rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
          have hmul : (1 - e) * e = 0 := by rw [he.comm (1 - e)]; exact he.1.mul_one_sub_self
          simp [mem_centralCoverClass.mp x.2, mem_centralCoverClass.mp y.2, hmul]
        · rename_i x y
          rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero]
          simp [mem_centralCoverClass.mp x.2, mem_centralCoverClass.mp y.2,
            he.one_sub.mul_self, h1e_ne0] }

/-- Explicit complete bipartite isomorphism $\Gamma_s^*(R) \simeq_g K_{|C_e|, |C_{1-e}|}$ attached
to $|CP(R)| = 4$, where $e$ is the chosen nontrivial central projection of
`exists_centralProjections_eq_four_of_card_eq_four`. -/
noncomputable def completeBipartiteIsoOfCardCentralProjectionsEqFour
    (hcard : ENat.card (centralProjections R) = 4) :
    strongZeroDivisorGraph R ≃g
      completeBipartiteGraph
        (centralCoverClass (exists_centralProjections_eq_four_of_card_eq_four hcard).choose)
        (centralCoverClass
          (1 - (exists_centralProjections_eq_four_of_card_eq_four hcard).choose)) :=
  let h := (exists_centralProjections_eq_four_of_card_eq_four hcard).choose_spec
  completeBipartiteIsoOfCentralProjectionsEqFour h.1 h.2.1 h.2.2.1 h.2.2.2

/-- If $|CP(R)| = 4$ in a p.q.-Baer $*$-ring $R$, then $\Gamma_s^*(R)$ is complete bipartite and
its complement $\Gamma_s^*(R)^c$ is disconnected. -/
theorem not_connected_compl_strongZeroDivisorGraph_of_card_eq_four
    (hcard : ENat.card (centralProjections R) = 4) :
    ¬ (strongZeroDivisorGraph R)ᶜ.Connected := by
  obtain ⟨e, he, he0, he1, hcp⟩ := exists_centralProjections_eq_four_of_card_eq_four hcard
  have _ : Nonempty (centralCoverClass e) := ⟨⟨e, self_mem_centralCoverClass he⟩⟩
  have _ : Nonempty (centralCoverClass (1 - e)) :=
    ⟨⟨1 - e, self_mem_centralCoverClass he.one_sub⟩⟩
  exact not_connected_compl_of_iso_completeBipartiteGraph
    ⟨completeBipartiteIsoOfCentralProjectionsEqFour he he0 he1 hcp⟩

end CardCentralProjectionsFour

/-! ### 6. Distance Three Between Orthogonal Central Projections (Lemma 4.6) -/

section DistanceThreeOrthogonal
variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

/-- In a p.q.-Baer $*$-ring $R$, if $e$ and $f$ are nontrivial central projections satisfying
$e + f \neq 1$ and $e f = 0$, then $d(1 - e, 1 - f) = 3$ in extended graph distance on
$\Gamma_s^*(R)$. -/
theorem edist_one_sub_eq_three_of_mul_eq_zero {e f : R}
    (he : IsCentralProjection e) (hf : IsCentralProjection f)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (hsum : e + f ≠ 1) (hmul : e * f = 0) :
    (strongZeroDivisorGraph R).edist
      ⟨1 - e, he.one_sub.mem_strongZeroDivisorSet
        (sub_ne_zero.mpr he1.symm) (fun h ↦ he0 (sub_eq_self.mp h))⟩
      ⟨1 - f, hf.one_sub.mem_strongZeroDivisorSet
        (sub_ne_zero.mpr hf1.symm) (fun h ↦ hf0 (sub_eq_self.mp h))⟩ = 3 := by
  let v1e : strongZeroDivisorSet R :=
    ⟨1 - e, he.one_sub.mem_strongZeroDivisorSet
      (sub_ne_zero.mpr he1.symm) (fun h ↦ he0 (sub_eq_self.mp h))⟩
  let v1f : strongZeroDivisorSet R :=
    ⟨1 - f, hf.one_sub.mem_strongZeroDivisorSet
      (sub_ne_zero.mpr hf1.symm) (fun h ↦ hf0 (sub_eq_self.mp h))⟩
  let ve : strongZeroDivisorSet R := ⟨e, he.mem_strongZeroDivisorSet he0 he1⟩
  let vf : strongZeroDivisorSet R := ⟨f, hf.mem_strongZeroDivisorSet hf0 hf1⟩
  have hadj1 : (strongZeroDivisorGraph R).Adj v1e ve := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      centralCover_of_isCentralProjection he.one_sub, centralCover_of_isCentralProjection he,
      he.comm (1 - e)]
    exact he.1.mul_one_sub_self
  have hadj2 : (strongZeroDivisorGraph R).Adj ve vf := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      centralCover_of_isCentralProjection he, centralCover_of_isCentralProjection hf]
    exact hmul
  have hadj3 : (strongZeroDivisorGraph R).Adj vf v1f := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      centralCover_of_isCentralProjection hf, centralCover_of_isCentralProjection hf.one_sub]
    exact hf.1.mul_one_sub_self
  have hle3 : (strongZeroDivisorGraph R).edist v1e v1f ≤ 3 :=
    (SimpleGraph.Walk.cons hadj1 (.cons hadj2 (.cons hadj3 .nil))).edist_le
  have hgt2 : 2 < (strongZeroDivisorGraph R).edist v1e v1f := by
    rw [SimpleGraph.two_lt_edist_iff]
    refine ⟨fun h ↦ ?_, ?_, Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    · have hef : e = f := by
        have hval : 1 - e = 1 - f := congrArg Subtype.val h
        calc
          e = 1 - (1 - e) := (sub_sub_cancel 1 e).symm
          _ = 1 - (1 - f) := by rw [hval]
          _ = f := sub_sub_cancel 1 f
      exact he0 (he.mul_self.symm.trans (hef ▸ hmul))
    · rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
        centralCover_of_isCentralProjection he.one_sub,
        centralCover_of_isCentralProjection hf.one_sub]
      intro hprod
      have hcalc : (1 - e) * (1 - f) = 1 - (e + f) + e * f := by
        rw [sub_mul, one_mul, mul_sub, mul_one]; abel
      rw [hcalc, hmul, add_zero, sub_eq_zero] at hprod
      exact hsum hprod.symm
    · rw [SimpleGraph.mem_commonNeighbors,
        strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
        strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
        centralCover_of_isCentralProjection he.one_sub,
        centralCover_of_isCentralProjection hf.one_sub] at hw
      obtain ⟨hwe, hwf⟩ := hw
      have hce : centralCover (w : R) = e * centralCover (w : R) := by
        rw [sub_mul, one_mul, sub_eq_zero] at hwe; exact hwe
      have hcf : centralCover (w : R) = f * centralCover (w : R) := by
        rw [sub_mul, one_mul, sub_eq_zero] at hwf; exact hwf
      have hc0 : centralCover (w : R) = 0 := by
        calc
          centralCover (w : R) = e * centralCover (w : R) := hce
          _ = e * (f * centralCover (w : R)) := by nth_rw 1 [hcf]
          _ = (e * f) * centralCover (w : R) := (mul_assoc e f _).symm
          _ = 0 := by rw [hmul, zero_mul]
      exact (mem_strongZeroDivisorSet_iff_centralCover.mp w.2).1 hc0
  exact le_antisymm hle3 (Order.add_one_le_of_lt hgt2)

/-- `ℕ`-valued graph distance version: $d(1 - e, 1 - f) = 3$ for orthogonal nontrivial central
projections $e, f$ with $e + f \neq 1$. -/
theorem dist_one_sub_eq_three_of_mul_eq_zero {e f : R}
    (he : IsCentralProjection e) (hf : IsCentralProjection f)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hf0 : f ≠ 0) (hf1 : f ≠ 1)
    (hsum : e + f ≠ 1) (hmul : e * f = 0) :
    (strongZeroDivisorGraph R).dist
      ⟨1 - e, he.one_sub.mem_strongZeroDivisorSet
        (sub_ne_zero.mpr he1.symm) (fun h ↦ he0 (sub_eq_self.mp h))⟩
      ⟨1 - f, hf.one_sub.mem_strongZeroDivisorSet
        (sub_ne_zero.mpr hf1.symm) (fun h ↦ hf0 (sub_eq_self.mp h))⟩ = 3 := by
  change ((strongZeroDivisorGraph R).edist _ _).toNat = 3
  rw [edist_one_sub_eq_three_of_mul_eq_zero he hf he0 he1 hf0 hf1 hsum hmul]
  rfl

end DistanceThreeOrthogonal

/-! ### 7. Six-Projection Characterization of Connectedness of $\Gamma_s^*(R)^c$ (Theorem 4.7) -/

section MainComplementConnectedTheorem
variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

private lemma three_le_ediam_of_six_le_card_centralProjections
    (h6 : 6 ≤ ENat.card (centralProjections R)) :
    3 ≤ (strongZeroDivisorGraph R).ediam := by
  have _ : Nontrivial R :=
    nontrivial_of_four_le_card_centralProjections (le_trans (by decide) h6)
  obtain ⟨⟨e, f, he, hf, he0, he1, hf0, hf1, hmul, hsum⟩, -⟩ :=
    exists_orthogonal_nontrivial_centralProjections_of_four_lt_card
      (lt_of_lt_of_le (by decide) h6)
  exact edist_one_sub_eq_three_of_mul_eq_zero he hf he0 he1 hf0 hf1 hsum hmul ▸
    SimpleGraph.edist_le_ediam

/-- For any p.q.-Baer $*$-ring $R$, the complement $\Gamma_s^*(R)^c$ of the strong zero-divisor
graph is connected if and only if $R$ has at least six central projections ($6 \le |CP(R)|$). -/
theorem compl_strongZeroDivisorGraph_connected_iff :
    (strongZeroDivisorGraph R)ᶜ.Connected ↔ 6 ≤ ENat.card (centralProjections R) := by
  constructor
  · intro hconn
    obtain ⟨a⟩ := hconn.nonempty
    have _ : Nontrivial R := ⟨⟨a.1, 0, (mem_strongZeroDivisorSet.mp a.2).1⟩⟩
    have h4 : 4 ≤ ENat.card (centralProjections R) :=
      nonempty_strongZeroDivisorSet_iff_four_le_card_centralProjections.mp ⟨a⟩
    by_contra hlt6; push Not at hlt6
    rcases card_centralProjections_eq_two_or_four_of_lt_six hlt6 with h2 | h4eq
    · rw [h2] at h4; exact absurd h4 (by decide)
    · exact not_connected_compl_strongZeroDivisorGraph_of_card_eq_four h4eq hconn
  · exact fun h6 ↦
      compl_connected_of_three_le_ediam _ (three_le_ediam_of_six_le_card_centralProjections h6)

/-- For any p.q.-Baer $*$-ring $R$, $\Gamma_s^*(R)^c$ is connected if and only if
$3 \le \mathrm{ediam}(\Gamma_s^*(R))$. -/
theorem compl_strongZeroDivisorGraph_connected_iff_ediam :
    (strongZeroDivisorGraph R)ᶜ.Connected ↔ 3 ≤ (strongZeroDivisorGraph R).ediam :=
  ⟨fun h ↦ three_le_ediam_of_six_le_card_centralProjections
      (compl_strongZeroDivisorGraph_connected_iff.mp h),
    compl_connected_of_three_le_ediam _⟩

/-- Finite-projection specialization: when $CP(R)$ is finite, $\Gamma_s^*(R)^c$ is connected if and
only if $6 \le \mathrm{Nat.card}(CP(R))$. -/
theorem compl_strongZeroDivisorGraph_connected_iff_natCard [Finite (centralProjections R)] :
    (strongZeroDivisorGraph R)ᶜ.Connected ↔ 6 ≤ Nat.card (centralProjections R) := by
  rw [compl_strongZeroDivisorGraph_connected_iff, ENat.card_eq_coe_natCard]; norm_cast

end MainComplementConnectedTheorem

/-! ### 8. Universal Vertex Implies $|CP(R)| = 4$ (Corollary 4.8) -/

section UniversalVertexCorollary
variable {R : Type*} [Ring R] [StarRing R] [IsPQBaerStarRing R]

/-- If $\Gamma_s^*(R)$ of a p.q.-Baer $*$-ring $R$ contains a vertex adjacent to all other
vertices, then $|CP(R)| = 4$. -/
theorem card_centralProjections_eq_four_of_exists_universal_vert
    (h : ∃ a : strongZeroDivisorSet R, ∀ b : strongZeroDivisorSet R,
      b ≠ a → (strongZeroDivisorGraph R).Adj a b) :
    ENat.card (centralProjections R) = 4 ∧ Nat.card (centralProjections R) = 4 := by
  obtain ⟨a, ha⟩ := h
  have _ : Nontrivial R := ⟨⟨a.1, 0, (mem_strongZeroDivisorSet.mp a.2).1⟩⟩
  have h4 : 4 ≤ ENat.card (centralProjections R) :=
    nonempty_strongZeroDivisorSet_iff_four_le_card_centralProjections.mp ⟨a⟩
  obtain ⟨hc0, hc1⟩ := mem_strongZeroDivisorSet_iff_centralCover.mp a.2
  have hcp_b : IsCentralProjection (1 - centralCover (a : R)) :=
    (isCentralProjection_centralCover (a : R)).one_sub
  let b : strongZeroDivisorSet R :=
    ⟨1 - centralCover (a : R), hcp_b.mem_strongZeroDivisorSet
      (sub_ne_zero.mpr hc1.symm) (fun h1 ↦ hc0 (sub_eq_self.mp h1))⟩
  have hadj_ab : (strongZeroDivisorGraph R).Adj a b := by
    rw [strongZeroDivisorGraph_adj_iff_centralCover_mul_eq_zero,
      centralCover_of_isCentralProjection hcp_b]
    exact (isCentralProjection_centralCover (a : R)).1.mul_one_sub_self
  obtain ⟨b', hb'a, -⟩ : ∃ b' : strongZeroDivisorSet R, b' ≠ a ∧ b' = b :=
    ⟨b, hadj_ab.ne.symm, rfl⟩
  have hnconn : ¬ (strongZeroDivisorGraph R)ᶜ.Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn a b'
    cases p with
    | nil => exact hb'a rfl
    | @cons _ w _ hadj _ =>
      rcases (SimpleGraph.compl_adj _ _ _).mp hadj with ⟨hne, hnadj⟩
      exact hnadj (ha w hne.symm)
  have hlt6 : ENat.card (centralProjections R) < 6 := by
    by_contra hge6; push Not at hge6
    exact hnconn (compl_strongZeroDivisorGraph_connected_iff.mpr hge6)
  have heq4 : ENat.card (centralProjections R) = 4 := by
    rcases card_centralProjections_eq_two_or_four_of_lt_six hlt6 with h2 | h4eq
    · rw [h2] at h4; exact absurd h4 (by decide)
    · exact h4eq
  have _ : Finite (centralProjections R) := ENat.card_lt_top.mp (by rw [heq4]; decide)
  refine ⟨heq4, Nat.cast_injective (R := ℕ∞) ?_⟩
  rw [← ENat.card_eq_coe_natCard, heq4]; rfl

end UniversalVertexCorollary

end Papers.arxiv_2408_05949

