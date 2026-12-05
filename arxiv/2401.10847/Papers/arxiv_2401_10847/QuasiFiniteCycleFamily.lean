module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2401_10847.QuasiFiniteBlueprints
public import Papers.arxiv_2401_10847.QuasiFiniteTrees

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.ZMod.Basic

/-!
# Cycle-Tree Realization Family for Prescribed Modular Residue Classes

Given a family `S : ∀ r : ℕ, Set (ZMod r)` of residue classes modulo `r`, this module defines
under standard Lean axioms:
1. The effective residue subsets `effectiveResidues S r` consisting of classes `C ∈ S r` containing
   at least one integer `n : ℕ` avoiding `S q` for every `1 ≤ q < r`, together with first-hit
   equivalence lemmas.
2. Pairwise distinct cycle lengths `qfCycleLen r C ≥ 3` congruent to `C` modulo `r` for every
   `r ≥ 1` and `C : ZMod r`.
3. Structural properties of `SimpleGraph.cycleGraph k` (`k ≥ 3`), cycle rigidity under copies and
   bridge extensions, the pendant-cycle graph `cyclePendant k`, the four-type cell families
   `qfCycleCell S r C`, and their union `qfConstructedFamily S`.
4. Quasi-finiteness, conditional finiteness, and saturation of
   `cycleGraph (qfCycleLen r C) ⊕g replicateGraph m (qfTree r)` with respect to
   `qfConstructedFamily S`.

## Main declarations

- `Papers.arxiv_2401_10847.effectiveResidues`,
  `Papers.arxiv_2401_10847.effectiveResidues_def`,
  `Papers.arxiv_2401_10847.mem_effectiveResidues_iff`,
  `Papers.arxiv_2401_10847.firstHit_iff_of_effectiveResidues_eq`,
  `Papers.arxiv_2401_10847.forall_notMem_iff_of_effectiveResidues_eq`
- `Papers.arxiv_2401_10847.qfCycleLen`,
  `Papers.arxiv_2401_10847.three_le_qfCycleLen`,
  `Papers.arxiv_2401_10847.natCast_qfCycleLen`,
  `Papers.arxiv_2401_10847.qfCycleLen_inj`
- `Papers.arxiv_2401_10847.cyclePendant`,
  `Papers.arxiv_2401_10847.qfCycleCell`,
  `Papers.arxiv_2401_10847.qfConstructedFamily`
- `Papers.arxiv_2401_10847.ne_bot_of_mem_qfConstructedFamily`,
  `Papers.arxiv_2401_10847.isQuasiFiniteFamily_qfConstructedFamily`,
  `Papers.arxiv_2401_10847.finite_qfConstructedFamily`
- `Papers.arxiv_2401_10847.isFamilySaturated_cycleGraph_sum_replicate_qfTree`,
  `Papers.arxiv_2401_10847.isFamilySaturatedBlueprint_cycleGraph_qfTree`,
  `Papers.arxiv_2401_10847.mem_blueprintResidues_qfConstructedFamily`

## Source correspondence

- `main.tex` (`arXiv:2401.10847`), Theorem `\label{quasfinfam}`
  part 2 construction and Claim 6:
  - Effective residue classes $S_r'$, cycle lengths $k_C \ge 3$, four-type cells $\mathcal{F}_C$,
    and family $\mathcal{F} = \bigcup_{r \ge 1, C \in S_r'} \mathcal{F}_C$ (lines 1274–1358):
    `effectiveResidues`, `qfCycleLen`, `cyclePendant`, `qfCycleCell`, `qfConstructedFamily`,
    `isQuasiFiniteFamily_qfConstructedFamily`, `finite_qfConstructedFamily`.
  - Claim 6 (lines 1360–1364): `isFamilySaturated_cycleGraph_sum_replicate_qfTree`,
    `isFamilySaturatedBlueprint_cycleGraph_qfTree`, `mem_blueprintResidues_qfConstructedFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Effective Residue Classes and First-Hit Equivalence -/

section EffectiveResidues

/-- Given residue sets `S : ∀ r : ℕ, Set (ZMod r)`, `effectiveResidues S r` consists of those
classes `C ∈ S r` containing at least one natural number `n` that avoids `S q` for every
`1 ≤ q < r`. -/
@[expose] def effectiveResidues (S : ∀ r : ℕ, Set (ZMod r)) (r : ℕ) : Set (ZMod r) :=
  {C ∈ S r | ∃ n : ℕ, (n : ZMod r) = C ∧ ∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q}

/-- Definitional unfolding of `effectiveResidues`. -/
theorem effectiveResidues_def (S : ∀ r : ℕ, Set (ZMod r)) (r : ℕ) :
    effectiveResidues S r =
      {C ∈ S r | ∃ n : ℕ, (n : ZMod r) = C ∧ ∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q} :=
  rfl

/-- Membership characterization for `effectiveResidues`. -/
@[simp, grind =]
theorem mem_effectiveResidues_iff {S : ∀ r : ℕ, Set (ZMod r)} {r : ℕ} {C : ZMod r} :
    C ∈ effectiveResidues S r ↔
      C ∈ S r ∧ ∃ n : ℕ, (n : ZMod r) = C ∧ ∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q :=
  Iff.rfl

/-- Every effective residue class in `effectiveResidues S r` belongs to `S r`. -/
theorem effectiveResidues_subset (S : ∀ r : ℕ, Set (ZMod r)) (r : ℕ) :
    effectiveResidues S r ⊆ S r :=
  fun _ h ↦ h.1

/-- Nonemptiness of `effectiveResidues S r` is equivalent to the existence of `n : ℕ` hitting
`S r` while avoiding `S q` for all `1 ≤ q < r`. -/
theorem nonempty_effectiveResidues_iff {S : ∀ r : ℕ, Set (ZMod r)} {r : ℕ} :
    (effectiveResidues S r).Nonempty ↔
      ∃ n : ℕ, (n : ZMod r) ∈ S r ∧ ∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S q := by
  constructor
  · rintro ⟨C, hCS, n, rfl, hnav⟩
    exact ⟨n, hCS, hnav⟩
  · rintro ⟨n, hnS, hnav⟩
    exact ⟨(n : ZMod r), hnS, n, rfl, hnav⟩

/-- Least-modulus witness: if `n` hits `S q` for some `1 ≤ q < r`, then `n` hits
`effectiveResidues S q₀` at the least such modulus `q₀`. -/
private lemma exists_lt_mem_effectiveResidues_of_exists_lt {S : ∀ r : ℕ, Set (ZMod r)}
    {r n : ℕ} (hex : ∃ q : ℕ, 1 ≤ q ∧ q < r ∧ (n : ZMod q) ∈ S q) :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ q₀ < r ∧ (n : ZMod q₀) ∈ effectiveResidues S q₀ := by
  classical
  let q₀ := Nat.find hex
  obtain ⟨hq1, hqr, hqS⟩ := Nat.find_spec hex
  refine ⟨q₀, hq1, hqr, hqS, n, rfl, fun q h1 hlt hmem ↦ ?_⟩
  exact Nat.find_min hex hlt ⟨h1, hlt.trans hqr, hmem⟩

/-- If two residue-set sequences agree on `effectiveResidues` for all `1 ≤ q < r`, then avoiding
all moduli `1 ≤ q < r` is equivalent for the two sequences. -/
theorem forall_notMem_lt_iff_of_effectiveResidues_eq
    {S₁ S₂ : ∀ r : ℕ, Set (ZMod r)} {r : ℕ}
    (heq : ∀ q : ℕ, 1 ≤ q → q < r → effectiveResidues S₁ q = effectiveResidues S₂ q)
    (n : ℕ) :
    (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S₁ q) ↔
      (∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S₂ q) := by
  constructor
  · intro h1 q hq1 hqr hmem2
    obtain ⟨q₀, hq01, hq0r, hq0eff⟩ :=
      exists_lt_mem_effectiveResidues_of_exists_lt ⟨q, hq1, hqr, hmem2⟩
    rw [← heq q₀ hq01 hq0r] at hq0eff
    exact h1 q₀ hq01 hq0r hq0eff.1
  · intro h2 q hq1 hqr hmem1
    obtain ⟨q₀, hq01, hq0r, hq0eff⟩ :=
      exists_lt_mem_effectiveResidues_of_exists_lt ⟨q, hq1, hqr, hmem1⟩
    rw [heq q₀ hq01 hq0r] at hq0eff
    exact h2 q₀ hq01 hq0r hq0eff.1

/-- If two residue-set sequences have identical `effectiveResidues` for all `1 ≤ q ≤ r`, then
their first-hit sets at modulus `r` coincide. -/
theorem firstHit_iff_of_effectiveResidues_eq
    {S₁ S₂ : ∀ r : ℕ, Set (ZMod r)} {r : ℕ} (hr : 1 ≤ r)
    (heq : ∀ q : ℕ, 1 ≤ q → q ≤ r → effectiveResidues S₁ q = effectiveResidues S₂ q)
    (n : ℕ) :
    ((n : ZMod r) ∈ S₁ r ∧ ∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S₁ q) ↔
      ((n : ZMod r) ∈ S₂ r ∧ ∀ q : ℕ, 1 ≤ q → q < r → (n : ZMod q) ∉ S₂ q) := by
  have hav := forall_notMem_lt_iff_of_effectiveResidues_eq
    (fun q hq1 hqr ↦ heq q hq1 hqr.le) n
  constructor
  · rintro ⟨hn1, hav1⟩
    have heff1 : (n : ZMod r) ∈ effectiveResidues S₁ r := ⟨hn1, n, rfl, hav1⟩
    rw [heq r hr le_rfl] at heff1
    exact ⟨heff1.1, hav.mp hav1⟩
  · rintro ⟨hn2, hav2⟩
    have heff2 : (n : ZMod r) ∈ effectiveResidues S₂ r := ⟨hn2, n, rfl, hav2⟩
    rw [← heq r hr le_rfl] at heff2
    exact ⟨heff2.1, hav.mpr hav2⟩

/-- If two residue-set sequences have identical `effectiveResidues` for all `r ≥ 1`, then avoiding
all moduli `r ≥ 1` is equivalent for the two sequences. -/
theorem forall_notMem_iff_of_effectiveResidues_eq
    {S₁ S₂ : ∀ r : ℕ, Set (ZMod r)}
    (heq : ∀ r : ℕ, 1 ≤ r → effectiveResidues S₁ r = effectiveResidues S₂ r)
    (n : ℕ) :
    (∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ S₁ r) ↔
      (∀ r : ℕ, 1 ≤ r → (n : ZMod r) ∉ S₂ r) := by
  constructor
  · intro h1 r hr hmem2
    have hav := (forall_notMem_lt_iff_of_effectiveResidues_eq (S₁ := S₁) (S₂ := S₂)
      (r := r + 1) (fun q hq1 _ ↦ heq q hq1) n).mp (fun q hq1 _ ↦ h1 q hq1)
    exact hav r hr (Nat.lt_succ_self r) hmem2
  · intro h2 r hr hmem1
    have hav := (forall_notMem_lt_iff_of_effectiveResidues_eq (S₁ := S₁) (S₂ := S₂)
      (r := r + 1) (fun q hq1 _ ↦ heq q hq1) n).mpr (fun q hq1 _ ↦ h2 q hq1)
    exact hav r hr (Nat.lt_succ_self r) hmem1

end EffectiveResidues

/-! ### Pairwise Distinct Cycle Lengths `qfCycleLen` -/

section CycleLengths

/-- Strictly increasing auxiliary sequence choosing, at index `idx`, a natural number `≥ 3`
congruent to `(Nat.unpair idx).2` modulo `max 1 (Nat.unpair idx).1`. -/
private def seqCycleLen : ℕ → ℕ
  | 0 => 3 * max 1 (Nat.unpair 0).1 + (Nat.unpair 0).2
  | idx + 1 => (seqCycleLen idx + 3) * max 1 (Nat.unpair (idx + 1)).1 + (Nat.unpair (idx + 1)).2

private lemma three_le_seqCycleLen : ∀ idx : ℕ, 3 ≤ seqCycleLen idx
  | 0 => by
    dsimp [seqCycleLen]
    have h1 : 1 ≤ max 1 (Nat.unpair 0).1 := le_max_left _ _
    omega
  | idx + 1 => by
    dsimp [seqCycleLen]
    have h1 : 1 ≤ max 1 (Nat.unpair (idx + 1)).1 := le_max_left _ _
    nlinarith

private lemma strictMono_seqCycleLen : StrictMono seqCycleLen :=
  strictMono_nat_of_lt_succ fun idx ↦ by
    dsimp [seqCycleLen]
    have h1 : 1 ≤ max 1 (Nat.unpair (idx + 1)).1 := le_max_left _ _
    nlinarith

/-- Canonical cycle length `k_{r, C} ≥ 3` assigned to modulus `r` and residue class `C : ZMod r`.
For `r ≥ 1`, `qfCycleLen r C` lies in residue class `C` modulo `r` and uniquely determines
`(r, C)`. -/
def qfCycleLen (r : ℕ) (C : ZMod r) : ℕ :=
  seqCycleLen (Nat.pair r (ZMod.val C))

/-- Every `qfCycleLen r C` is at least `3`. -/
theorem three_le_qfCycleLen (r : ℕ) (C : ZMod r) : 3 ≤ qfCycleLen r C :=
  three_le_seqCycleLen _

/-- For `1 ≤ r`, `qfCycleLen r C` reduces to `C` in `ZMod r`. -/
@[simp, grind =]
theorem natCast_qfCycleLen {r : ℕ} (hr : 1 ≤ r) (C : ZMod r) :
    (qfCycleLen r C : ZMod r) = C := by
  have : NeZero r := ⟨by omega⟩
  have hmod : ∃ M : ℕ, qfCycleLen r C = M * r + ZMod.val C := by
    unfold qfCycleLen
    rcases hidx : Nat.pair r (ZMod.val C) with _ | idx
    · refine ⟨3, ?_⟩
      have hunp : Nat.unpair 0 = (r, ZMod.val C) := by
        rw [← hidx, Nat.unpair_pair]
      simp [seqCycleLen, hunp, Nat.max_eq_right hr]
    · refine ⟨seqCycleLen idx + 3, ?_⟩
      have hunp : Nat.unpair (idx + 1) = (r, ZMod.val C) := by
        rw [← hidx, Nat.unpair_pair]
      simp [seqCycleLen, hunp, Nat.max_eq_right hr]
  obtain ⟨M, hM⟩ := hmod
  rw [hM, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]

/-- Injectivity of `qfCycleLen` across all pairs `(r, C)` with `1 ≤ r`. -/
theorem qfCycleLen_inj {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    {C₁ : ZMod r₁} {C₂ : ZMod r₂}
    (heq : qfCycleLen r₁ C₁ = qfCycleLen r₂ C₂) :
    (⟨r₁, C₁⟩ : Σ r : ℕ, ZMod r) = ⟨r₂, C₂⟩ := by
  have hpair : Nat.pair r₁ (ZMod.val C₁) = Nat.pair r₂ (ZMod.val C₂) :=
    strictMono_seqCycleLen.injective heq
  obtain ⟨hr_eq, hval_eq⟩ := Nat.pair_eq_pair.mp hpair
  subst hr_eq
  have : NeZero r₁ := ⟨by omega⟩
  exact congrArg (Sigma.mk r₁) (ZMod.val_injective r₁ hval_eq)

end CycleLengths

/-! ### Cycle Rigidity, Bridge Copies, and Pendant-Cycle Helpers -/

section CycleHelpers

/-- For `k ≥ 1`, `cycleGraph k` is connected. -/
theorem connected_cycleGraph {k : ℕ} (hk : 1 ≤ k) : (cycleGraph k).Connected := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  exact connected_cycleGraph_add_one

/-- For `k ≥ 3`, `cycleGraph k` has at least one edge. -/
theorem ne_bot_cycleGraph {k : ℕ} (hk : 3 ≤ k) : cycleGraph k ≠ ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  let u0 : Fin (m + 3) := 0
  let u1 : Fin (m + 3) := u0 + 1
  have hadj : (cycleGraph (m + 3)).Adj u0 u1 := by
    rw [← mem_neighborSet, cycleGraph_neighborSet]
    exact Or.inr rfl
  intro hbot
  rw [hbot] at hadj
  exact hadj

/-- For `k ≥ 3`, `cycleGraph k` is not acyclic. -/
theorem not_isAcyclic_cycleGraph {k : ℕ} (hk : 3 ≤ k) : ¬ (cycleGraph k).IsAcyclic := by
  rw [isAcyclic_iff_free_cycleGraph]
  intro hall
  exact hall k hk (IsContained.refl _)

/-- For `k ≥ 3`, `cycleGraph k` has exactly `k` edges. -/
private lemma card_edgeFinset_cycleGraph {n : ℕ} :
    (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
  have hdeg : ∑ v : Fin (n + 3), (cycleGraph (n + 3)).degree v =
      2 * (cycleGraph (n + 3)).edgeFinset.card :=
    sum_degrees_eq_twice_card_edges (cycleGraph (n + 3))
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hdeg
  omega

/-- Every edge of `cycleGraph (n + 3)` appears in the Hamiltonian cycle `cycleGraph.cycle n`. -/
private lemma mem_edges_cycleGraph_cycle {n : ℕ} {a b : Fin (n + 3)}
    (hadj : (cycleGraph (n + 3)).Adj a b) :
    s(a, b) ∈ (cycleGraph.cycle n).edges := by
  classical
  let c := cycleGraph.cycle n
  have hsub : c.edges.toFinset ⊆ (cycleGraph (n + 3)).edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hcard : c.edges.toFinset.card = (cycleGraph (n + 3)).edgeFinset.card := by
    rw [List.toFinset_card_of_nodup cycleGraph.isCycle_cycle.edges_nodup, Walk.length_edges,
      cycleGraph.length_cycle, card_edgeFinset_cycleGraph]
  have heq : c.edges.toFinset = (cycleGraph (n + 3)).edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hmem : s(a, b) ∈ (cycleGraph (n + 3)).edgeFinset := mem_edgeFinset.mpr hadj
  exact List.mem_toFinset.mp (heq ▸ hmem)

/-- Adding an edge between two vertices in distinct connected components of `G` creates a bridge,
so every copy of `cycleGraph k` (`k ≥ 3`) in `G ⊔ SimpleGraph.edge u w` already lies in `G` with
the exact same vertex map. -/
theorem copy_cycleGraph_of_sup_edge_not_reachable {V : Type*} {G : SimpleGraph V}
    {u w : V} (hnr : ¬ G.Reachable u w) {k : ℕ} (hk : 3 ≤ k)
    (f : (cycleGraph k).Copy (G ⊔ SimpleGraph.edge u w)) :
    ∀ a b : Fin k, (cycleGraph k).Adj a b → G.Adj (f a) (f b) := by
  have huw_ne : u ≠ w := fun h ↦ hnr (h ▸ Reachable.refl u)
  have hbridge : (G ⊔ SimpleGraph.edge u w).IsBridge s(u, w) := by
    rw [isBridge_iff]
    intro hr_del
    have hle : (G ⊔ SimpleGraph.edge u w).deleteEdges {s(u, w)} ≤ G := by
      intro x y hxy
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
      rcases hxy with ⟨hsup | hedge, hne_e⟩
      · exact hsup
      · rw [edge_adj] at hedge
        exfalso
        apply hne_e
        rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    exact hnr (hr_del.mono hle)
  have he_mem : s(u, w) ∈ (G ⊔ SimpleGraph.edge u w).edgeSet := by
    change (G ⊔ SimpleGraph.edge u w).Adj u w
    exact Or.inr ((edge_adj u w u w).mpr ⟨Or.inl ⟨rfl, rfl⟩, huw_ne⟩)
  have hnot_in_cycle := (isBridge_iff_forall_cycle_notMem he_mem).mp hbridge
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 3 := ⟨k - 3, by omega⟩
  let p := (cycleGraph.cycle n).map f.toHom
  have hp_cyc : p.IsCycle := cycleGraph.isCycle_cycle.map f.injective
  have hnot_edges : s(u, w) ∉ p.edges := hnot_in_cycle p hp_cyc
  intro a b hab
  have hadj_sup : (G ⊔ SimpleGraph.edge u w).Adj (f a) (f b) := f.toHom.map_rel hab
  rcases hadj_sup with hadjG | hedge
  · exact hadjG
  · exfalso
    rw [edge_adj] at hedge
    have hsym_eq : s(f a, f b) = s(u, w) := by
      rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    have hin : s(f a, f b) ∈ p.edges := by
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨s(a, b), mem_edges_cycleGraph_cycle hab, rfl⟩
    exact hnot_edges (hsym_eq ▸ hin)

/-- Lift a copy of `cycleGraph k` (`k ≥ 3`) in `G ⊔ SimpleGraph.edge u w` (`¬ G.Reachable u w`)
to a copy in `G` with the identical underlying map. -/
@[expose] def copyCycleGraphOfSupEdgeNotReachable {V : Type*} {G : SimpleGraph V}
    {u w : V} (hnr : ¬ G.Reachable u w) {k : ℕ} (hk : 3 ≤ k)
    (f : (cycleGraph k).Copy (G ⊔ SimpleGraph.edge u w)) :
    (cycleGraph k).Copy G :=
  ⟨⟨f, fun hab ↦ copy_cycleGraph_of_sup_edge_not_reachable hnr hk f _ _ hab⟩, f.injective⟩

@[simp, grind =]
theorem copyCycleGraphOfSupEdgeNotReachable_apply {V : Type*} {G : SimpleGraph V}
    {u w : V} (hnr : ¬ G.Reachable u w) {k : ℕ} (hk : 3 ≤ k)
    (f : (cycleGraph k).Copy (G ⊔ SimpleGraph.edge u w)) (a : Fin k) :
    copyCycleGraphOfSupEdgeNotReachable hnr hk f a = f a := by
  unfold copyCycleGraphOfSupEdgeNotReachable
  rfl

/-- Any copy `f : (cycleGraph k').Copy (cycleGraph k)` with `3 ≤ k'` and `3 ≤ k` is surjective,
forces `k' = k`, and reflects adjacency
(`(cycleGraph k).Adj (f a) (f b) → (cycleGraph k').Adj a b`). -/
theorem copy_cycleGraph_surjective_and_induced {k' k : ℕ} (hk' : 3 ≤ k') (hk : 3 ≤ k)
    (f : (cycleGraph k').Copy (cycleGraph k)) :
    Function.Surjective f ∧ k' = k ∧
      (∀ a b : Fin k', (cycleGraph k).Adj (f a) (f b) → (cycleGraph k').Adj a b) := by
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, k' = m' + 3 := ⟨k' - 3, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  -- For every `a : Fin (m' + 3)`, `f (a - 1)` and `f (a + 1)` are two distinct neighbors of `f a`
  -- in `cycleGraph (m + 3)`, hence exhaust `{f a - 1, f a + 1}`.
  have hnbrs_exhaust : ∀ (a : Fin (m' + 3)) (z : Fin (m + 3)),
      (cycleGraph (m + 3)).Adj (f a) z → z = f (a - 1) ∨ z = f (a + 1) := by
    intro a z hfz
    have hadj_prev : (cycleGraph (m' + 3)).Adj a (a - 1) := by
      rw [← mem_neighborSet, cycleGraph_neighborSet]
      exact Or.inl rfl
    have hadj_next : (cycleGraph (m' + 3)).Adj a (a + 1) := by
      rw [← mem_neighborSet, cycleGraph_neighborSet]
      exact Or.inr rfl
    have hne_pn : (a - 1 : Fin (m' + 3)) ≠ a + 1 := by
      simp only [ne_eq, sub_eq_iff_eq_add, add_assoc a, left_eq_add]
      exact ne_of_beq_false rfl
    have hf_ne : f (a - 1) ≠ f (a + 1) := fun h ↦ hne_pn (f.injective h)
    have hp_mem : f (a - 1) ∈ ({f a - 1, f a + 1} : Set (Fin (m + 3))) := by
      rw [← cycleGraph_neighborSet]; exact f.toHom.map_rel hadj_prev
    have hn_mem : f (a + 1) ∈ ({f a - 1, f a + 1} : Set (Fin (m + 3))) := by
      rw [← cycleGraph_neighborSet]; exact f.toHom.map_rel hadj_next
    have hz_mem : z ∈ ({f a - 1, f a + 1} : Set (Fin (m + 3))) := by
      rw [← cycleGraph_neighborSet]; exact hfz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_mem hn_mem hz_mem
    rcases hp_mem with hp | hp <;> rcases hn_mem with hn | hn
    · exact absurd (hp.trans hn.symm) hf_ne
    · rcases hz_mem with rfl | rfl
      · exact Or.inl hp.symm
      · exact Or.inr hn.symm
    · rcases hz_mem with rfl | rfl
      · exact Or.inr hn.symm
      · exact Or.inl hp.symm
    · exact absurd (hp.trans hn.symm) hf_ne
  have hclosed : ∀ ⦃x y : Fin (m + 3)⦄, x ∈ Set.range f → (cycleGraph (m + 3)).Adj x y →
      y ∈ Set.range f := by
    rintro _ y ⟨a, rfl⟩ hxy
    rcases hnbrs_exhaust a y hxy with rfl | rfl <;> exact ⟨_, rfl⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨p⟩ := connected_cycleGraph (by omega : 1 ≤ m + 3) (f 0) y
    have hwalk : ∀ {u v : Fin (m + 3)} (q : (cycleGraph (m + 3)).Walk u v),
        u ∈ Set.range f → v ∈ Set.range f := by
      intro u v q
      induction q with
      | nil => exact id
      | cons hadj _ ih => exact fun hu ↦ ih (hclosed hu hadj)
    exact hwalk p ⟨0, rfl⟩
  have hbij : Function.Bijective f := ⟨f.injective, hsurj⟩
  have hcard : m' + 3 = m + 3 := by
    simpa only [Fintype.card_fin] using Fintype.card_of_bijective hbij
  refine ⟨hsurj, hcard, fun a b hab ↦ ?_⟩
  rcases hnbrs_exhaust a (f b) hab with hfb | hfb
  · rw [f.injective hfb]
    rw [← mem_neighborSet, cycleGraph_neighborSet]
    exact Or.inl rfl
  · rw [f.injective hfb]
    rw [← mem_neighborSet, cycleGraph_neighborSet]
    exact Or.inr rfl

/-- Rotational shift `v ↦ v + u` is an automorphism of `cycleGraph k` (`1 ≤ k`). -/
def cycleGraphShiftIso {k : ℕ} (hk : 1 ≤ k) (u : Fin k) : cycleGraph k ≃g cycleGraph k :=
  have : NeZero k := ⟨by omega⟩
  { toEquiv := Equiv.addRight u
    map_rel_iff' := by
      intro a b
      simp [cycleGraph_adj'] }

@[simp]
theorem cycleGraphShiftIso_apply {k : ℕ} (hk : 1 ≤ k) (u a : Fin k) :
    have : NeZero k := ⟨by omega⟩
    cycleGraphShiftIso hk u a = a + u := by
  unfold cycleGraphShiftIso
  rfl

/-- The unmapped pendant-cycle graph on `Fin k ⊕ Fin 1` joining cycle vertex `0` (when `1 ≤ k`)
to the pendant vertex `Sum.inr 0`. -/
@[expose] def cyclePendantSum (k : ℕ) : SimpleGraph (Fin k ⊕ Fin 1) :=
  if hk : 1 ≤ k then
    (cycleGraph k ⊕g (⊥ : SimpleGraph (Fin 1))) ⊔
      SimpleGraph.edge (Sum.inl ⟨0, hk⟩) (Sum.inr 0)
  else
    cycleGraph k ⊕g (⊥ : SimpleGraph (Fin 1))

/-- The graph on `Fin (k + 1)` obtained from `cycleGraph k` by adding one pendant vertex joined to
a vertex of `cycleGraph k`. -/
@[expose] def cyclePendant (k : ℕ) : SimpleGraph (Fin (k + 1)) :=
  (cyclePendantSum k).map finSumFinEquiv.toEmbedding

/-- For `1 ≤ k`, `cyclePendant k` is connected. -/
theorem connected_cyclePendant {k : ℕ} (hk : 1 ≤ k) : (cyclePendant k).Connected := by
  unfold cyclePendant cyclePendantSum
  simp only [hk, ↓reduceDIte]
  have hbot : (⊥ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a⟩
  exact (Iso.map finSumFinEquiv _).connected_iff.mp ((connected_cycleGraph hk).sum_sup_edge hbot)

/-- Unfolding helper for `cyclePendantSum` when `1 ≤ k`. -/
theorem cyclePendantSum_eq_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    cyclePendantSum k =
      (cycleGraph k ⊕g (⊥ : SimpleGraph (Fin 1))) ⊔
        SimpleGraph.edge (Sum.inl ⟨0, hk⟩) (Sum.inr 0) := by
  simp [cyclePendantSum, hk]

/-- `cycleGraph k` is contained in `cyclePendant k`. -/
theorem cycleGraph_isContained_cyclePendant (k : ℕ) :
    cycleGraph k ⊑ cyclePendant k := by
  unfold cyclePendant
  refine ⟨⟨⟨fun a ↦ finSumFinEquiv (Sum.inl a), fun {a b} hab ↦ ?_⟩, fun a b h ↦ ?_⟩⟩
  · rw [map_adj]
    refine ⟨Sum.inl a, Sum.inl b, ?_, rfl, rfl⟩
    unfold cyclePendantSum
    split_ifs
    · exact Or.inl (sum_adj_inl.mpr hab)
    · exact sum_adj_inl.mpr hab
  · exact Sum.inl.inj (finSumFinEquiv.injective h)

/-- If `f : (cycleGraph k).Copy G` (`1 ≤ k`) has a vertex `f u` adjacent in `G` to
`y ∉ Set.range f`, then `cyclePendant k ⊑ G`. -/
theorem cyclePendant_isContained_of_adj_notMem {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (f : (cycleGraph k).Copy G) {u : Fin k} {y : V}
    (hy_not : y ∉ Set.range f) (hadj : G.Adj (f u) y) :
    cyclePendant k ⊑ G := by
  have : NeZero k := ⟨by omega⟩
  let f' : (cycleGraph k).Copy G := f.comp (cycleGraphShiftIso hk u).toCopy
  have hf'_app : ∀ a : Fin k, f' a = f (a + u) := fun a ↦ by
    change f (cycleGraphShiftIso hk u a) = f (a + u)
    rw [cycleGraphShiftIso_apply]
  have hf'0 : f' 0 = f u := by
    rw [hf'_app, zero_add]
  have hy_not' : y ∉ Set.range f' := by
    rintro ⟨a, rfl⟩
    rw [hf'_app] at *
    exact hy_not ⟨a + u, rfl⟩
  let gSum : Fin k ⊕ Fin 1 → V
    | Sum.inl a => f' a
    | Sum.inr _ => y
  have hg_inj : Function.Injective gSum := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (f'.injective h)
    · exact absurd h (fun h' ↦ hy_not' ⟨a, h'⟩)
    · exact absurd h.symm (fun h' ↦ hy_not' ⟨b, h'⟩)
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  have hg_hom : ∀ {x z : Fin k ⊕ Fin 1},
      (cyclePendantSum k).Adj x z → G.Adj (gSum x) (gSum z) := by
    intro x z hxz
    rw [cyclePendantSum_eq_of_one_le hk] at hxz
    rcases hxz with hsum | hedge
    · rcases x with a | a <;> rcases z with b | b
      · exact f'.toHom.map_rel (sum_adj_inl.mp hsum)
      · exact absurd hsum (by simp)
      · exact absurd hsum (by simp)
      · exact absurd (sum_adj_inr.mp hsum) id
    · rw [edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [gSum, hf'0] using hadj
      · simpa [gSum, hf'0] using hadj.symm
  have hcopySum : cyclePendantSum k ⊑ G := ⟨⟨⟨gSum, hg_hom⟩, hg_inj⟩⟩
  exact (Iso.map finSumFinEquiv (cyclePendantSum k)).symm.isContained.trans hcopySum

/-- If `f : (cycleGraph k).Copy G` has a chord `G.Adj (f u) (f v)` with `¬ (cycleGraph k).Adj u v`,
then `u ≠ v` and `cycleGraph k ⊔ SimpleGraph.edge u v ⊑ G` via `f`. -/
theorem chorded_cycleGraph_isContained_of_not_induced {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (f : (cycleGraph k).Copy G) {u v : Fin k}
    (hadjG : G.Adj (f u) (f v)) :
    u ≠ v ∧ cycleGraph k ⊔ SimpleGraph.edge u v ⊑ G := by
  have huv_ne : u ≠ v := fun h ↦ G.ne_of_adj hadjG (congrArg f h)
  refine ⟨huv_ne, ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, f.injective⟩⟩⟩
  rcases hab with hcyc | hedge
  · exact f.toHom.map_rel hcyc
  · rw [edge_adj] at hedge
    rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadjG
    · exact hadjG.symm

/-- Every connected graph `H` mapped into a disjoint sum `A ⊕g B` lands entirely in `Sum.inl` or
entirely in `Sum.inr`. -/
theorem copy_connected_sum_inl_or_inr {U V W : Type*} {H : SimpleGraph U}
    {A : SimpleGraph V} {B : SimpleGraph W} (hconn : H.Connected) (f : H.Copy (A ⊕g B)) :
    (∃ g : H.Copy A, ∀ u : U, f u = Sum.inl (g u)) ∨
      (∃ g : H.Copy B, ∀ u : U, f u = Sum.inr (g u)) := by
  obtain ⟨u₀⟩ := hconn.nonempty
  have hsame : ∀ {x y : U}, H.Reachable x y →
      ((∃ v, f x = Sum.inl v) → ∃ v, f y = Sum.inl v) ∧
      ((∃ w, f x = Sum.inr w) → ∃ w, f y = Sum.inr w) := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons a b c hadj _ ih =>
      have hfab : (A ⊕g B).Adj (f a) (f b) := f.toHom.map_rel hadj
      refine ⟨fun ⟨va, hfa⟩ ↦ ih.1 ?_, fun ⟨wa, hfa⟩ ↦ ih.2 ?_⟩
      · cases hfb : f b with
        | inl vb => exact ⟨vb, rfl⟩
        | inr wb => rw [hfa, hfb] at hfab; exact absurd hfab (by simp)
      · cases hfb : f b with
        | inl vb => rw [hfa, hfb] at hfab; exact absurd hfab (by simp)
        | inr wb => exact ⟨wb, rfl⟩
  cases h0 : f u₀ with
  | inl v₀ =>
    left
    have hall : ∀ u : U, ∃ v : V, f u = Sum.inl v :=
      fun u ↦ (hsame (hconn u₀ u)).1 ⟨v₀, h0⟩
    choose g hg using hall
    refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, fun a b (heq : g a = g b) ↦
      f.injective (show f a = f b by rw [hg a, hg b, heq])⟩, hg⟩
    have hfab : (A ⊕g B).Adj (f a) (f b) := f.toHom.map_rel hab
    rwa [hg a, hg b, sum_adj_inl] at hfab
  | inr w₀ =>
    right
    have hall : ∀ u : U, ∃ w : W, f u = Sum.inr w :=
      fun u ↦ (hsame (hconn u₀ u)).2 ⟨w₀, h0⟩
    choose g hg using hall
    refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, fun a b (heq : g a = g b) ↦
      f.injective (show f a = f b by rw [hg a, hg b, heq])⟩, hg⟩
    have hfab : (A ⊕g B).Adj (f a) (f b) := f.toHom.map_rel hab
    rwa [hg a, hg b, sum_adj_inr] at hfab

/-- Any connected graph `H` mapped into `replicateGraph m T` embeds into `T`. -/
theorem isContained_of_connected_copy_replicateGraph {U W : Type*} {H : SimpleGraph U}
    {m : ℕ} {T : SimpleGraph W} (hconn : H.Connected)
    (f : H.Copy (replicateGraph m T)) : H ⊑ T := by
  obtain ⟨u₀⟩ := hconn.nonempty
  have hfst : ∀ u : U, (f u).1 = (f u₀).1 := by
    intro u
    obtain ⟨p⟩ := hconn u₀ u
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have hab : (f a).1 = (f b).1 := (replicateGraph_adj.mp (f.toHom.map_rel hadj)).1
      exact ih.trans hab.symm
  refine ⟨⟨⟨fun u ↦ (f u).2, fun {a b} hab ↦ (replicateGraph_adj.mp (f.toHom.map_rel hab)).2⟩,
    fun a b heq ↦ f.injective (Prod.ext ((hfst a).trans (hfst b).symm) heq)⟩⟩

end CycleHelpers

/-! ### Four-Type Cells `qfCycleCell` and Constructed Family `qfConstructedFamily` -/

section ConstructedFamily

/-- The cell family `ℱ_C` associated with `S : ∀ r : ℕ, Set (ZMod r)`, modulus `r : ℕ`, and
residue class `C : ZMod r`, consisting of:
1. `cycleGraph k_C ⊕g H` for every `H ∈ qfFamily r`,
2. `cycleGraph k_C ⊔ SimpleGraph.edge u v` for non-adjacent `u ≠ v` in `Fin k_C`,
3. `cyclePendant k_C` (`cycleGraph k_C` plus one pendant leaf), and
4. `cycleGraph k_C ⊕g cycleGraph k_{C'}` for every `r' ≥ 1` and `C' ∈ effectiveResidues S r'`. -/
def qfCycleCell (S : ∀ r : ℕ, Set (ZMod r)) (r : ℕ) (C : ZMod r) :
    Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
  let k := qfCycleLen r C
  {F |
    (∃ H ∈ qfFamily r,
      F = ⟨k + H.1, (cycleGraph k ⊕g H.2).map finSumFinEquiv.toEmbedding⟩) ∨
    (∃ u v : Fin k, u ≠ v ∧ ¬ (cycleGraph k).Adj u v ∧
      F = ⟨k, cycleGraph k ⊔ SimpleGraph.edge u v⟩) ∨
    F = ⟨k + 1, cyclePendant k⟩ ∨
    (∃ (r' : ℕ) (_ : 1 ≤ r') (C' : ZMod r'), C' ∈ effectiveResidues S r' ∧
      F = ⟨k + qfCycleLen r' C',
        (cycleGraph k ⊕g cycleGraph (qfCycleLen r' C')).map finSumFinEquiv.toEmbedding⟩)}

/-- Membership characterization for `qfCycleCell`. -/
@[simp]
theorem mem_qfCycleCell_iff {S : ∀ r : ℕ, Set (ZMod r)} {r : ℕ} {C : ZMod r}
    {F : Σ m : ℕ, SimpleGraph (Fin m)} :
    F ∈ qfCycleCell S r C ↔
      (∃ H ∈ qfFamily r,
        F = ⟨qfCycleLen r C + H.1,
          (cycleGraph (qfCycleLen r C) ⊕g H.2).map finSumFinEquiv.toEmbedding⟩) ∨
      (∃ u v : Fin (qfCycleLen r C), u ≠ v ∧ ¬ (cycleGraph (qfCycleLen r C)).Adj u v ∧
        F = ⟨qfCycleLen r C, cycleGraph (qfCycleLen r C) ⊔ SimpleGraph.edge u v⟩) ∨
      F = ⟨qfCycleLen r C + 1, cyclePendant (qfCycleLen r C)⟩ ∨
      (∃ (r' : ℕ) (_ : 1 ≤ r') (C' : ZMod r'), C' ∈ effectiveResidues S r' ∧
        F = ⟨qfCycleLen r C + qfCycleLen r' C',
          (cycleGraph (qfCycleLen r C) ⊕g cycleGraph (qfCycleLen r' C')).map
            finSumFinEquiv.toEmbedding⟩) :=
  Iff.rfl

/-- The quasi-finite family `ℱ = ⋃_{r ≥ 1, C ∈ S'_r} ℱ_C` realizing the modular saturation
profile specified by `S`. -/
def qfConstructedFamily (S : ∀ r : ℕ, Set (ZMod r)) : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
  ⋃ (r : ℕ) (_ : 1 ≤ r) (C ∈ effectiveResidues S r), qfCycleCell S r C

/-- Membership characterization for `qfConstructedFamily`. -/
theorem mem_qfConstructedFamily_iff {S : ∀ r : ℕ, Set (ZMod r)}
    {F : Σ m : ℕ, SimpleGraph (Fin m)} :
    F ∈ qfConstructedFamily S ↔
      ∃ (r : ℕ) (_ : 1 ≤ r) (C : ZMod r), C ∈ effectiveResidues S r ∧ F ∈ qfCycleCell S r C := by
  simp only [qfConstructedFamily, Set.mem_iUnion, exists_prop]

/-- Every graph in `qfCycleCell S r C` contains `cycleGraph (qfCycleLen r C)`. -/
theorem cycleGraph_isContained_of_mem_qfCycleCell {S : ∀ r : ℕ, Set (ZMod r)}
    {r : ℕ} {C : ZMod r} {F : Σ m : ℕ, SimpleGraph (Fin m)}
    (hF : F ∈ qfCycleCell S r C) :
    cycleGraph (qfCycleLen r C) ⊑ F.2 := by
  rw [mem_qfCycleCell_iff] at hF
  rcases hF with ⟨H, _, rfl⟩ | ⟨u, v, _, _, rfl⟩ | rfl | ⟨r', _, C', _, rfl⟩
  · exact Embedding.sumInl.isContained.trans (Iso.map finSumFinEquiv _).isContained
  · exact ⟨⟨⟨id, fun h ↦ Or.inl h⟩, Function.injective_id⟩⟩
  · exact cycleGraph_isContained_cyclePendant _
  · exact Embedding.sumInl.isContained.trans (Iso.map finSumFinEquiv _).isContained

/-- Every graph in `qfConstructedFamily S` has at least one edge. -/
theorem ne_bot_of_mem_qfConstructedFamily {S : ∀ r : ℕ, Set (ZMod r)}
    {F : Σ m : ℕ, SimpleGraph (Fin m)} (hF : F ∈ qfConstructedFamily S) : F.2 ≠ ⊥ := by
  rw [mem_qfConstructedFamily_iff] at hF
  obtain ⟨r, _, C, _, hcell⟩ := hF
  obtain ⟨f⟩ := cycleGraph_isContained_of_mem_qfCycleCell hcell
  have hk : 3 ≤ qfCycleLen r C := three_le_qfCycleLen r C
  intro hbot
  apply ne_bot_cycleGraph hk
  ext a b
  simp only [bot_adj, iff_false]
  intro hab
  have hadj : F.snd.Adj (f.toHom a) (f.toHom b) := f.toHom.map_rel hab
  have hbot_adj : (⊥ : SimpleGraph _).Adj (f.toHom a) (f.toHom b) := by
    rw [← hbot]
    exact hadj
  exact hbot_adj

/-- Every connected graph `G` has `Nat.card G.ConnectedComponent = 1`. -/
private lemma card_connectedComponent_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) : Nat.card G.ConnectedComponent = 1 := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have : Unique G.ConnectedComponent :=
    { default := G.connectedComponentMk v₀
      uniq := fun K ↦ by
        induction K using ConnectedComponent.ind with | h v =>
        exact ConnectedComponent.eq.mpr (hconn v v₀) }
  exact Nat.card_unique

/-- The disjoint sum of two connected graphs has `2` connected components. -/
private lemma card_connectedComponent_sum_le_two {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    Nat.card (G₁ ⊕g G₂).ConnectedComponent ≤ 2 := by
  obtain ⟨v₀⟩ := h₁.nonempty
  obtain ⟨w₀⟩ := h₂.nonempty
  let f : Fin 2 → (G₁ ⊕g G₂).ConnectedComponent
    | 0 => (G₁ ⊕g G₂).connectedComponentMk (Sum.inl v₀)
    | 1 => (G₁ ⊕g G₂).connectedComponentMk (Sum.inr w₀)
  have hsurj : Function.Surjective f := by
    intro K
    induction K using ConnectedComponent.ind with | h x =>
    rcases x with v | w
    · refine ⟨0, ConnectedComponent.eq.mpr ?_⟩
      exact (h₁ v₀ v).map (Embedding.sumInl (G := G₁) (H := G₂)).toHom
    · refine ⟨1, ConnectedComponent.eq.mpr ?_⟩
      exact (h₂ w₀ w).map (Embedding.sumInr (G := G₁) (H := G₂)).toHom
  calc
    Nat.card (G₁ ⊕g G₂).ConnectedComponent ≤ Nat.card (Fin 2) :=
      Nat.card_le_card_of_surjective f hsurj
    _ = 2 := Nat.card_fin 2

/-- Isomorphic graphs have the same number of connected components. -/
private lemma card_connectedComponent_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent := by
  let eqv : G.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun K ↦ by
        induction K using ConnectedComponent.ind with | h v =>
        change G.connectedComponentMk (e.symm (e v)) = G.connectedComponentMk v
        rw [e.symm_apply_apply]
      right_inv := fun K ↦ by
        induction K using ConnectedComponent.ind with | h w =>
        change H.connectedComponentMk (e (e.symm w)) = H.connectedComponentMk w
        rw [e.apply_symm_apply] }
  exact Nat.card_congr eqv

/-- Every graph in `qfCycleCell S r C` (`1 ≤ r`) has at most `2` connected components. -/
theorem card_connectedComponent_le_two_of_mem_qfCycleCell {S : ∀ r : ℕ, Set (ZMod r)}
    {r : ℕ} (hr : 1 ≤ r) {C : ZMod r} {F : Σ m : ℕ, SimpleGraph (Fin m)}
    (hF : F ∈ qfCycleCell S r C) :
    Nat.card F.2.ConnectedComponent ≤ 2 := by
  have hk1 : 1 ≤ qfCycleLen r C := le_trans (by decide : 1 ≤ 3) (three_le_qfCycleLen r C)
  have hcyc : (cycleGraph (qfCycleLen r C)).Connected := connected_cycleGraph hk1
  rw [mem_qfCycleCell_iff] at hF
  rcases hF with ⟨H, hH, rfl⟩ | ⟨u, v, _, _, rfl⟩ | rfl | ⟨r', _, C', _, rfl⟩
  · exact (card_connectedComponent_congr (Iso.map finSumFinEquiv _)).symm.trans_le
      (card_connectedComponent_sum_le_two hcyc (connected_of_mem_qfFamily hr hH))
  · dsimp only
    rw [card_connectedComponent_of_connected (hcyc.mono le_sup_left)]
    omega
  · dsimp only
    rw [card_connectedComponent_of_connected (connected_cyclePendant hk1)]
    omega
  · have hk'1 : 1 ≤ qfCycleLen r' C' := le_trans (by decide : 1 ≤ 3) (three_le_qfCycleLen r' C')
    exact (card_connectedComponent_congr (Iso.map finSumFinEquiv _)).symm.trans_le
      (card_connectedComponent_sum_le_two hcyc (connected_cycleGraph hk'1))

/-- For every `S : ∀ r : ℕ, Set (ZMod r)`, `qfConstructedFamily S` is quasi-finite. -/
theorem isQuasiFiniteFamily_qfConstructedFamily (S : ∀ r : ℕ, Set (ZMod r)) :
    IsQuasiFiniteFamily (qfConstructedFamily S) := by
  refine IsQuasiFiniteFamily.of_card_connectedComponent_le (M := 2) fun F hF ↦ ?_
  rw [mem_qfConstructedFamily_iff] at hF
  obtain ⟨r, hr, C, _, hcell⟩ := hF
  exact card_connectedComponent_le_two_of_mem_qfCycleCell hr hcell

/-- If `{r : ℕ | 1 ≤ r ∧ (effectiveResidues S r).Nonempty}` is finite, then `qfConstructedFamily S`
is finite. -/
theorem finite_qfConstructedFamily {S : ∀ r : ℕ, Set (ZMod r)}
    (hfin : {r : ℕ | 1 ≤ r ∧ (effectiveResidues S r).Nonempty}.Finite) :
    (qfConstructedFamily S).Finite := by
  classical
  -- First show the active index set `I := {(r, C) | 1 ≤ r ∧ C ∈ effectiveResidues S r}` is finite.
  let R := {r : ℕ | 1 ≤ r ∧ (effectiveResidues S r).Nonempty}
  have hI_fin : {p : Σ r : ℕ, ZMod r | 1 ≤ p.1 ∧ p.2 ∈ effectiveResidues S p.1}.Finite := by
    have hsub : {p : Σ r : ℕ, ZMod r | 1 ≤ p.1 ∧ p.2 ∈ effectiveResidues S p.1} ⊆
        ⋃ r ∈ R, (if hr : 1 ≤ r then
          have : NeZero r := ⟨by omega⟩
          Set.range (fun c : ZMod r ↦ (⟨r, c⟩ : Σ q : ℕ, ZMod q))
        else ∅) := by
      rintro ⟨r, C⟩ ⟨hr, hC⟩
      refine Set.mem_iUnion₂.mpr ⟨r, ⟨hr, ⟨C, hC⟩⟩, ?_⟩
      simp only [hr, ↓reduceDIte, Set.mem_range]
      exact ⟨C, rfl⟩
    refine (hfin.biUnion fun r hrR ↦ ?_).subset hsub
    have hr1 : 1 ≤ r := hrR.1
    simp only [hr1, ↓reduceDIte]
    have : NeZero r := ⟨by omega⟩
    exact Set.finite_range _
  -- Next show each `qfCycleCell S r C` is finite when `I` is finite.
  have hcell_fin : ∀ p ∈ {p : Σ r : ℕ, ZMod r | 1 ≤ p.1 ∧ p.2 ∈ effectiveResidues S p.1},
      (qfCycleCell S p.1 p.2).Finite := by
    rintro ⟨r, C⟩ _
    let k := qfCycleLen r C
    have h1 : ((qfFamily r).image fun H : Σ m : ℕ, SimpleGraph (Fin m) ↦
        (⟨k + H.1, (cycleGraph k ⊕g H.2).map finSumFinEquiv.toEmbedding⟩ :
          Σ m : ℕ, SimpleGraph (Fin m))).Finite :=
      (finite_qfFamily r).image _
    have h2 : (Set.range fun uv : Fin k × Fin k ↦
        (⟨k, cycleGraph k ⊔ SimpleGraph.edge uv.1 uv.2⟩ :
          Σ m : ℕ, SimpleGraph (Fin m))).Finite :=
      Set.finite_range _
    have h3 : ({(⟨k + 1, cyclePendant k⟩ : Σ m : ℕ, SimpleGraph (Fin m))} : Set _).Finite :=
      Set.finite_singleton _
    have h4 : (({p : Σ r' : ℕ, ZMod r' | 1 ≤ p.1 ∧ p.2 ∈ effectiveResidues S p.1}).image
        fun p ↦ (⟨k + qfCycleLen p.1 p.2,
          (cycleGraph k ⊕g cycleGraph (qfCycleLen p.1 p.2)).map finSumFinEquiv.toEmbedding⟩ :
            Σ m : ℕ, SimpleGraph (Fin m))).Finite :=
      hI_fin.image _
    refine (((h1.union h2).union h3).union h4).subset ?_
    intro F hF
    rw [mem_qfCycleCell_iff] at hF
    rcases hF with ⟨H, hH, rfl⟩ | ⟨u, v, _, _, rfl⟩ | rfl | ⟨r', hr', C', hC', rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨H, hH, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(u, v), rfl⟩))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨⟨r', C'⟩, ⟨hr', hC'⟩, rfl⟩
  have heq : qfConstructedFamily S =
      ⋃ p ∈ {p : Σ r : ℕ, ZMod r | 1 ≤ p.1 ∧ p.2 ∈ effectiveResidues S p.1},
        qfCycleCell S p.1 p.2 := by
    ext F
    simp only [mem_qfConstructedFamily_iff, Set.mem_iUnion, Sigma.exists, Set.mem_ofPred]
    exact ⟨fun ⟨r, hr, C, hC, hF⟩ ↦ ⟨r, C, ⟨hr, hC⟩, hF⟩,
      fun ⟨r, C, ⟨hr, hC⟩, hF⟩ ↦ ⟨r, hr, C, hC, hF⟩⟩
  rw [heq]
  exact hI_fin.biUnion hcell_fin

end ConstructedFamily

/-! ### Saturation of `cycleGraph k_C ⊕g replicateGraph m (qfTree r)` -/

section SaturationOfCycleBlueprint

/-- Every graph `cycleGraph (qfCycleLen r C) ⊕g replicateGraph m (qfTree r)` with `1 ≤ r` is
`(qfConstructedFamily S)`-free. -/
theorem familyFree_qfConstructedFamily_cycleGraph_sum_replicate_qfTree
    {S : ∀ r : ℕ, Set (ZMod r)} {r : ℕ} (hr : 1 ≤ r) (C : ZMod r) (m : ℕ) :
    FamilyFree (qfConstructedFamily S)
      (cycleGraph (qfCycleLen r C) ⊕g replicateGraph m (qfTree r)) := by
  let k := qfCycleLen r C
  have hk : 3 ≤ k := three_le_qfCycleLen r C
  let G := cycleGraph k ⊕g replicateGraph m (qfTree r)
  have hrep_acyc : (replicateGraph m (qfTree r)).IsAcyclic :=
    isAcyclic_replicateGraph (isTree_qfTree hr).isAcyclic
  -- Helper: any copy `f : (cycleGraph k').Copy G` (`3 ≤ k'`) lands in `Sum.inl`, has `k' = k`,
  -- and surjects onto `Sum.inl`.
  have hcyc_copy : ∀ {k' : ℕ} (hk' : 3 ≤ k') (f : (cycleGraph k').Copy G),
      k' = k ∧ (∀ a : Fin k', ∃ u : Fin k, f a = Sum.inl u) ∧
      (∀ u : Fin k, ∃ a : Fin k', f a = Sum.inl u) := by
    intro k' hk' f
    rcases copy_connected_sum_inl_or_inr (connected_cycleGraph (by omega)) f with
      ⟨fA, hfA⟩ | ⟨fB, _⟩
    · obtain ⟨hsurjA, hk'k, _⟩ := copy_cycleGraph_surjective_and_induced hk' hk fA
      refine ⟨hk'k, fun a ↦ ⟨fA a, hfA a⟩, fun u ↦ ?_⟩
      obtain ⟨a, rfl⟩ := hsurjA u
      exact ⟨a, hfA a⟩
    · exfalso
      exact (isAcyclic_iff_free_cycleGraph.mp hrep_acyc) k' hk' ⟨fB⟩
  rw [familyFree_iff]
  intro F hF ⟨g⟩
  rw [mem_qfConstructedFamily_iff] at hF
  obtain ⟨r', hr', C', _, hcell⟩ := hF
  -- First force `(r', C') = (r, C)`.
  obtain ⟨f₀⟩ := cycleGraph_isContained_of_mem_qfCycleCell hcell
  have hk' : 3 ≤ qfCycleLen r' C' := three_le_qfCycleLen r' C'
  obtain ⟨hk_eq, _, _⟩ := hcyc_copy hk' (g.comp f₀)
  have hpair_eq := qfCycleLen_inj hr' hk_eq
  have hr_eq : r' = r := congrArg Sigma.fst hpair_eq
  subst r'
  have hC_eq : C' = C := eq_of_heq (Sigma.mk.inj hpair_eq).2
  subst C'
  -- Now inspect the 4 graph types in `qfCycleCell S r C`.
  rw [mem_qfCycleCell_iff] at hcell
  rcases hcell with ⟨H, hH, rfl⟩ | ⟨u, v, huv_ne, hnot_adj, rfl⟩ | rfl | ⟨r'', _, C'', _, rfl⟩
  · -- Type 1: `cycleGraph k ⊕g H.2` embeds into `G`.
    let gSum : (cycleGraph k ⊕g H.2).Copy G :=
      g.comp (Iso.map finSumFinEquiv (cycleGraph k ⊕g H.2)).toCopy
    let gL : (cycleGraph k).Copy G := gSum.comp Embedding.sumInl.toCopy
    obtain ⟨_, _, hsurjL⟩ := hcyc_copy hk gL
    -- Every `Sum.inr y` (`y : Fin H.1`) must map to `Sum.inr _` by injectivity of `gSum`.
    have hinrH : ∀ y : Fin H.1, ∃ w : Fin m × Fin r, gSum (Sum.inr y) = Sum.inr w := by
      intro y
      cases hy : gSum (Sum.inr y) with
      | inl u =>
        obtain ⟨a, ha⟩ := hsurjL u
        have heq : gSum (Sum.inl a) = gSum (Sum.inr y) := ha.trans hy.symm
        exact absurd (gSum.injective heq) Sum.inl_ne_inr
      | inr w => exact ⟨w, rfl⟩
    choose h hh using hinrH
    let hCopy : H.2.Copy (replicateGraph m (qfTree r)) :=
      ⟨⟨h, fun {a b} hab ↦ by
        have h1 : (cycleGraph k ⊕g H.2).Adj (Sum.inr a) (Sum.inr b) := sum_adj_inr.mpr hab
        have h2 : G.Adj (gSum (Sum.inr a)) (gSum (Sum.inr b)) := gSum.toHom.map_rel h1
        rwa [hh a, hh b, sum_adj_inr] at h2⟩,
       fun a b (heq : h a = h b) ↦
        Sum.inr.inj (gSum.injective (show gSum (Sum.inr a) = gSum (Sum.inr b) by
          rw [hh a, hh b, heq]))⟩
    have hHsub : H.2 ⊑ qfTree r :=
      isContained_of_connected_copy_replicateGraph (connected_of_mem_qfFamily hr hH) hCopy
    exact (familyFree_iff.mp (familyFree_qfFamily_qfTree hr)) H hH hHsub
  · -- Type 2: `cycleGraph k ⊔ edge u v` embeds into `G`.
    let gCyc : (cycleGraph k).Copy G :=
      ⟨⟨g, fun hab ↦ g.toHom.map_rel (Or.inl hab)⟩, g.injective⟩
    rcases copy_connected_sum_inl_or_inr (connected_cycleGraph (by omega)) gCyc with
      ⟨fA, hfA⟩ | ⟨fB, _⟩
    · obtain ⟨_, _, hindA⟩ := copy_cycleGraph_surjective_and_induced hk hk fA
      have hguv : G.Adj (gCyc u) (gCyc v) :=
        g.toHom.map_rel (Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv_ne⟩))
      rw [hfA u, hfA v, sum_adj_inl] at hguv
      exact hnot_adj (hindA u v hguv)
    · exact (isAcyclic_iff_free_cycleGraph.mp hrep_acyc) k hk ⟨fB⟩
  · -- Type 3: `cyclePendant k` embeds into `G`.
    let gSum : (cyclePendantSum k).Copy G :=
      g.comp (Iso.map finSumFinEquiv (cyclePendantSum k)).toCopy
    have hk1 : 1 ≤ k := by omega
    let gL : (cycleGraph k).Copy G :=
      ⟨⟨fun a ↦ gSum (Sum.inl a), fun {a b} hab ↦ gSum.toHom.map_rel (by
        rw [cyclePendantSum_eq_of_one_le hk1]
        exact Or.inl (sum_adj_inl.mpr hab))⟩,
       fun a b h ↦ Sum.inl.inj (gSum.injective h)⟩
    obtain ⟨_, hinlL, hsurjL⟩ := hcyc_copy hk gL
    obtain ⟨u0, hu0⟩ := hinlL ⟨0, hk1⟩
    have hp_inr : ∃ w, gSum (Sum.inr 0) = Sum.inr w := by
      cases hp : gSum (Sum.inr 0) with
      | inl u =>
        obtain ⟨a, ha⟩ := hsurjL u
        exact absurd (gSum.injective (ha.trans hp.symm)) Sum.inl_ne_inr
      | inr w => exact ⟨w, rfl⟩
    obtain ⟨w0, hw0⟩ := hp_inr
    have hadj_pend : (cyclePendantSum k).Adj (Sum.inl ⟨0, hk1⟩) (Sum.inr 0) := by
      rw [cyclePendantSum_eq_of_one_le hk1]
      exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inl_ne_inr⟩)
    have hGadj : G.Adj (gL ⟨0, hk1⟩) (gSum (Sum.inr 0)) := gSum.toHom.map_rel hadj_pend
    rw [hu0, hw0] at hGadj
    exact absurd hGadj (by simp [G])
  · -- Type 4: `cycleGraph k ⊕g cycleGraph k''` embeds into `G`.
    let k'' := qfCycleLen r'' C''
    have hk'' : 3 ≤ k'' := three_le_qfCycleLen r'' C''
    let gSum : (cycleGraph k ⊕g cycleGraph k'').Copy G :=
      g.comp (Iso.map finSumFinEquiv (cycleGraph k ⊕g cycleGraph k'')).toCopy
    let gL : (cycleGraph k).Copy G := gSum.comp Embedding.sumInl.toCopy
    obtain ⟨_, _, hsurjL⟩ := hcyc_copy hk gL
    have hinrR : ∀ b : Fin k'', ∃ w : Fin m × Fin r, gSum (Sum.inr b) = Sum.inr w := by
      intro b
      cases hb : gSum (Sum.inr b) with
      | inl u =>
        obtain ⟨a, ha⟩ := hsurjL u
        exact absurd (gSum.injective (ha.trans hb.symm)) Sum.inl_ne_inr
      | inr w => exact ⟨w, rfl⟩
    choose h hh using hinrR
    let hCopy : (cycleGraph k'').Copy (replicateGraph m (qfTree r)) :=
      ⟨⟨h, fun {a b} hab ↦ by
        have h2 : G.Adj (gSum (Sum.inr a)) (gSum (Sum.inr b)) :=
          gSum.toHom.map_rel (sum_adj_inr.mpr hab)
        rwa [hh a, hh b, sum_adj_inr] at h2⟩,
       fun a b (heq : h a = h b) ↦
        Sum.inr.inj (gSum.injective (show gSum (Sum.inr a) = gSum (Sum.inr b) by
          rw [hh a, hh b, heq]))⟩
    exact (isAcyclic_iff_free_cycleGraph.mp hrep_acyc) k'' hk'' ⟨hCopy⟩

/-- For every `1 ≤ r`, `C ∈ effectiveResidues S r`, and `m : ℕ`,
`cycleGraph (qfCycleLen r C) ⊕g replicateGraph m (qfTree r)` is
`(qfConstructedFamily S)`-saturated. -/
theorem isFamilySaturated_cycleGraph_sum_replicate_qfTree
    {S : ∀ r : ℕ, Set (ZMod r)} {r : ℕ} (hr : 1 ≤ r) {C : ZMod r}
    (hC : C ∈ effectiveResidues S r) (m : ℕ) :
    IsFamilySaturated (qfConstructedFamily S)
      (cycleGraph (qfCycleLen r C) ⊕g replicateGraph m (qfTree r)) := by
  let k := qfCycleLen r C
  have hk : 3 ≤ k := three_le_qfCycleLen r C
  let G := cycleGraph k ⊕g replicateGraph m (qfTree r)
  refine ⟨familyFree_qfConstructedFamily_cycleGraph_sum_replicate_qfTree hr C m, ?_⟩
  intro x y hxy_ne hnot_adj
  rw [familyFree_iff]
  push Not
  -- Helper for cross-component edges `Sum.inl u` -- `Sum.inr w`:
  have hcross : ∀ (u : Fin k) (w : Fin m × Fin r),
      ∃ F ∈ qfConstructedFamily S, F.2 ⊑ G ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr w) := by
    intro u w
    let fInl : (cycleGraph k).Copy (G ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr w)) :=
      ⟨⟨Sum.inl, fun hab ↦ Or.inl (sum_adj_inl.mpr hab)⟩, Sum.inl_injective⟩
    have hnot_mem : (Sum.inr w : Fin k ⊕ (Fin m × Fin r)) ∉ Set.range fInl := by
      rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha
    have hadj_uw : (G ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr w)).Adj (fInl u) (Sum.inr w) :=
      Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inl_ne_inr⟩)
    have hsub := cyclePendant_isContained_of_adj_notMem (by omega : 1 ≤ k) fInl hnot_mem hadj_uw
    refine ⟨⟨k + 1, cyclePendant k⟩, ?_, hsub⟩
    exact mem_qfConstructedFamily_iff.mpr
      ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  rcases x with u | ⟨i, u⟩ <;> rcases y with v | ⟨j, v⟩
  · -- Case 1: both endpoints in `cycleGraph k` (`Sum.inl u`, `Sum.inl v`).
    have huv_ne : u ≠ v := fun h ↦ hxy_ne (congrArg Sum.inl h)
    have huv_nadj : ¬ (cycleGraph k).Adj u v := fun h ↦ hnot_adj (sum_adj_inl.mpr h)
    refine ⟨⟨k, cycleGraph k ⊔ SimpleGraph.edge u v⟩, ?_, ?_⟩
    · exact mem_qfConstructedFamily_iff.mpr
        ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inr (Or.inl ⟨u, v, huv_ne, huv_nadj, rfl⟩))⟩
    · refine ⟨⟨⟨Sum.inl, fun {a b} hab ↦ ?_⟩, Sum.inl_injective⟩⟩
      rcases hab with hcyc | hedge
      · exact Or.inl (sum_adj_inl.mpr hcyc)
      · rw [edge_adj] at hedge
        refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, Sum.inl_injective.ne hedge.2⟩)
        rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩
        · exact Or.inr ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩
  · -- Case 2a: `Sum.inl u` and `Sum.inr (j, v)`.
    exact hcross u (j, v)
  · -- Case 2b: `Sum.inr (i, u)` and `Sum.inl v`.
    have hswap : SimpleGraph.edge (Sum.inl v) (Sum.inr (i, u) : Fin k ⊕ (Fin m × Fin r)) =
        SimpleGraph.edge (Sum.inr (i, u)) (Sum.inl v) := by
      ext a b
      simp only [edge_adj]
      tauto
    obtain ⟨F, hF, hsub⟩ := hcross v (i, u)
    exact ⟨F, hF, hswap ▸ hsub⟩
  · -- Case 3: both endpoints in `replicateGraph m (qfTree r)`.
    by_cases hij : i = j
    · -- Same copy `i = j` of `qfTree r`.
      subst hij
      have huv_ne : u ≠ v := fun h ↦ hxy_ne (congrArg (fun z ↦ Sum.inr (i, z)) h)
      have huv_nadj : ¬ (qfTree r).Adj u v := fun h ↦
        hnot_adj (sum_adj_inr.mpr ⟨rfl, h⟩)
      have hnf := not_familyFree_qfFamily_qfTree_sup_edge hr huv_ne huv_nadj
      rw [familyFree_iff] at hnf
      push Not at hnf
      obtain ⟨H, hH, ⟨fH⟩⟩ := hnf
      let embSum : Fin k ⊕ Fin H.1 → Fin k ⊕ (Fin m × Fin r)
        | Sum.inl a => Sum.inl a
        | Sum.inr b => Sum.inr (i, fH b)
      have hemb_inj : Function.Injective embSum := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · exact absurd h Sum.inl_ne_inr
        · exact absurd h Sum.inr_ne_inl
        · exact congrArg Sum.inr (fH.injective (Prod.mk.inj (Sum.inr.inj h)).2)
      have hemb_hom : ∀ {p q : Fin k ⊕ Fin H.1}, (cycleGraph k ⊕g H.2).Adj p q →
          (G ⊔ SimpleGraph.edge (Sum.inr (i, u)) (Sum.inr (i, v))).Adj (embSum p) (embSum q) := by
        rintro (a | a) (b | b) hpq
        · exact Or.inl (sum_adj_inl.mpr (sum_adj_inl.mp hpq))
        · exact absurd hpq (by simp)
        · exact absurd hpq (by simp)
        · have hrel : (qfTree r ⊔ SimpleGraph.edge u v).Adj (fH a) (fH b) :=
            fH.toHom.map_rel (sum_adj_inr.mp hpq)
          rcases hrel with htree | hedge
          · exact Or.inl (sum_adj_inr.mpr ⟨rfl, htree⟩)
          · rw [edge_adj] at hedge
            have hab_ne : embSum (Sum.inr a) ≠ embSum (Sum.inr b) :=
              fun h ↦ hedge.2 (congrArg fH (Sum.inr.inj (hemb_inj h)))
            refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, hab_ne⟩)
            rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨by simp [embSum, h1], by simp [embSum, h2]⟩
            · exact Or.inr ⟨by simp [embSum, h1], by simp [embSum, h2]⟩
      refine ⟨⟨k + H.1, (cycleGraph k ⊕g H.2).map finSumFinEquiv.toEmbedding⟩, ?_, ?_⟩
      · exact mem_qfConstructedFamily_iff.mpr
          ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inl ⟨H, hH, rfl⟩)⟩
      · exact (Iso.map finSumFinEquiv (cycleGraph k ⊕g H.2)).symm.isContained.trans
          ⟨⟨⟨embSum, hemb_hom⟩, hemb_inj⟩⟩
    · -- Distinct copies `i ≠ j` of `qfTree r`.
      have hnf := not_familyFree_qfFamily_two_qfTree_sup_edge hr u v
      rw [familyFree_iff] at hnf
      push Not at hnf
      obtain ⟨H, hH, ⟨fH⟩⟩ := hnf
      let mapTwo : Fin r ⊕ Fin r → Fin m × Fin r
        | Sum.inl z => (i, z)
        | Sum.inr z => (j, z)
      have hmapTwo_inj : Function.Injective mapTwo := by
        rintro (z₁ | z₁) (z₂ | z₂) h
        · exact congrArg Sum.inl (Prod.mk.inj h).2
        · exact absurd (Prod.mk.inj h).1 hij
        · exact absurd (Prod.mk.inj h).1.symm hij
        · exact congrArg Sum.inr (Prod.mk.inj h).2
      let embSum : Fin k ⊕ Fin H.1 → Fin k ⊕ (Fin m × Fin r)
        | Sum.inl a => Sum.inl a
        | Sum.inr b => Sum.inr (mapTwo (fH b))
      have hemb_inj : Function.Injective embSum := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · exact absurd h Sum.inl_ne_inr
        · exact absurd h Sum.inr_ne_inl
        · exact congrArg Sum.inr (fH.injective (hmapTwo_inj (Sum.inr.inj h)))
      have hemb_hom : ∀ {p q : Fin k ⊕ Fin H.1}, (cycleGraph k ⊕g H.2).Adj p q →
          (G ⊔ SimpleGraph.edge (Sum.inr (i, u)) (Sum.inr (j, v))).Adj (embSum p) (embSum q) := by
        rintro (a | a) (b | b) hpq
        · exact Or.inl (sum_adj_inl.mpr (sum_adj_inl.mp hpq))
        · exact absurd hpq (by simp)
        · exact absurd hpq (by simp)
        · have hrel :
              ((qfTree r ⊕g qfTree r) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)).Adj
                (fH a) (fH b) := fH.toHom.map_rel (sum_adj_inr.mp hpq)
          rcases hrel with hsum | hedge
          · cases hfa : fH a with
            | inl za =>
              cases hfb : fH b with
              | inl zb =>
                rw [hfa, hfb, sum_adj_inl] at hsum
                exact Or.inl (sum_adj_inr.mpr (by simp [hfa, hfb, mapTwo, hsum]))
              | inr zb => rw [hfa, hfb] at hsum; exact absurd hsum (by simp)
            | inr za =>
              cases hfb : fH b with
              | inl zb => rw [hfa, hfb] at hsum; exact absurd hsum (by simp)
              | inr zb =>
                rw [hfa, hfb, sum_adj_inr] at hsum
                exact Or.inl (sum_adj_inr.mpr (by simp [hfa, hfb, mapTwo, hsum]))
          · rw [edge_adj] at hedge
            have hab_ne : embSum (Sum.inr a) ≠ embSum (Sum.inr b) :=
              fun h ↦ hedge.2 (congrArg fH (Sum.inr.inj (hemb_inj h)))
            refine Or.inr ((edge_adj _ _ _ _).mpr ⟨?_, hab_ne⟩)
            rcases hedge.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨by simp [embSum, h1, mapTwo], by simp [embSum, h2, mapTwo]⟩
            · exact Or.inr ⟨by simp [embSum, h1, mapTwo], by simp [embSum, h2, mapTwo]⟩
      refine ⟨⟨k + H.1, (cycleGraph k ⊕g H.2).map finSumFinEquiv.toEmbedding⟩, ?_, ?_⟩
      · exact mem_qfConstructedFamily_iff.mpr
          ⟨r, hr, C, hC, mem_qfCycleCell_iff.mpr (Or.inl ⟨H, hH, rfl⟩)⟩
      · exact (Iso.map finSumFinEquiv (cycleGraph k ⊕g H.2)).symm.isContained.trans
          ⟨⟨⟨embSum, hemb_hom⟩, hemb_inj⟩⟩

/-- For every `1 ≤ r` and `C ∈ effectiveResidues S r`, `(cycleGraph (qfCycleLen r C), qfTree r)`
is a `(qfConstructedFamily S)`-saturated blueprint. -/
theorem isFamilySaturatedBlueprint_cycleGraph_qfTree
    {S : ∀ r : ℕ, Set (ZMod r)} {r : ℕ} (hr : 1 ≤ r) {C : ZMod r}
    (hC : C ∈ effectiveResidues S r) :
    IsFamilySaturatedBlueprint (qfConstructedFamily S) (cycleGraph (qfCycleLen r C)) (qfTree r) :=
  ⟨isTree_qfTree hr, 0, fun m _ ↦ isFamilySaturated_cycleGraph_sum_replicate_qfTree hr hC m⟩

/-- Every effective residue class `C ∈ effectiveResidues S r` (`1 ≤ r`) belongs to
`blueprintResidues (qfConstructedFamily S) r`. -/
theorem mem_blueprintResidues_qfConstructedFamily
    {S : ∀ r : ℕ, Set (ZMod r)} {r : ℕ} (hr : 1 ≤ r) {C : ZMod r}
    (hC : C ∈ effectiveResidues S r) :
    C ∈ blueprintResidues (qfConstructedFamily S) r :=
  ⟨qfCycleLen r C, cycleGraph (qfCycleLen r C), qfTree r,
    isFamilySaturatedBlueprint_cycleGraph_qfTree hr hC, natCast_qfCycleLen hr C⟩

end SaturationOfCycleBlueprint

end Papers.arxiv_2401_10847
