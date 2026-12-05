module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.Basic
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Induced Even Cycle Supersaturation and Tightness Witnesses

This module formalizes the concluding open supersaturation problem and the clique-cluster tightness
construction from Ding, Gao, Liu, Luan, and Sun, *"Induced even cycles in locally sparse graphs"*
(`arXiv:2411.12659v1`), using only standard Lean axioms (`Papers.arxiv_2411_12659.NonVacuity`
establishes intended-domain joint non-vacuity of the main theorem's hypotheses):

1. **Unlabeled induced cycle counts and Problem 6.1**:
   `Papers.arxiv_2411_12659.inducedCycleFinsets` counts `k`-vertex subsets inducing a copy of
   `cycleGraph k`, bridged to `SimpleGraph.HasInducedCycle` via
   `Papers.arxiv_2411_12659.inducedCycleFinsets_nonempty_iff_hasInducedCycle`. Problem 6.1 is
   formalized as `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt` and
   `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationProblem`, together with
   `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt.exists_hasInducedCycle` recovering
   the existence of an induced `2 * ℓ`-cycle.
2. **Clique-cluster tightness witness (Section 1, line 137)**:
   `Papers.arxiv_2411_12659.card_edgeFinset_cliqueClusterGraph`,
   `Papers.arxiv_2411_12659.cliqueClusterGraph_tightness_general`, and
   `Papers.arxiv_2411_12659.cliqueClusterGraph_tightness_witness` verify that disjoint unions of
   cliques of size `(1 - c) * t` are `(c, t)`-locally sparse, forbid all induced even cycles
   `C_{2 * ℓ}` (`ℓ ≥ 2`), and attain `Ω(t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ))` edges in the
   linear-threshold regime `t = Θ(n)`, showing that the exponent `1 - 1 / ℓ` of `t` and the
   large-constant requirement `C > 1` cannot be dropped.

## Main declarations

* `Papers.arxiv_2411_12659.inducedCycleFinsets`,
  `Papers.arxiv_2411_12659.inducedCycleFinsets_def`,
  `Papers.arxiv_2411_12659.mem_inducedCycleFinsets`,
  `Papers.arxiv_2411_12659.inducedCycleFinsets_nonempty_iff_hasInducedCycle`.
* `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt`,
  `Papers.arxiv_2411_12659.inducedEvenCycleSupersaturationAt_def`,
  `Papers.arxiv_2411_12659.inducedEvenCycleSupersaturationAt_iff`,
  `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationProblem`,
  `Papers.arxiv_2411_12659.inducedEvenCycleSupersaturationProblem_def`,
  `Papers.arxiv_2411_12659.inducedEvenCycleSupersaturationProblem_iff`,
  `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt.exists_hasInducedCycle`.
* `Papers.arxiv_2411_12659.card_edgeFinset_cliqueClusterGraph`,
  `Papers.arxiv_2411_12659.cliqueClusterGraph_tightness_general`,
  `Papers.arxiv_2411_12659.cliqueClusterGraph_tightness_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`):
* Section 6, Problem 6.1 (, lines 635–637):
  `Papers.arxiv_2411_12659.inducedCycleFinsets`,
  `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt`,
  `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationProblem`,
  `Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt.exists_hasInducedCycle`.
* Section 1, tightness remark after  (line 137):
  `Papers.arxiv_2411_12659.card_edgeFinset_cliqueClusterGraph`,
  `Papers.arxiv_2411_12659.cliqueClusterGraph_tightness_general`,
  `Papers.arxiv_2411_12659.cliqueClusterGraph_tightness_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

/-! ### 1. Unlabeled Induced Cycle Finsets and Supersaturation -/

section SupersaturationProblem

/-- The finset of `k`-element vertex subsets of a finite graph `G` whose induced subgraph is
isomorphic to `cycleGraph k`. -/
noncomputable def inducedCycleFinsets {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset V) := by
  classical exact (Finset.univ.powersetCard k).filter fun S ↦
    Nonempty (cycleGraph k ≃g G.induce (S : Set V))

/-- Definitional expansion of `Papers.arxiv_2411_12659.inducedCycleFinsets`. -/
theorem inducedCycleFinsets_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    inducedCycleFinsets G k = by
      classical exact (Finset.univ.powersetCard k).filter fun S ↦
        Nonempty (cycleGraph k ≃g G.induce (S : Set V)) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2411_12659.inducedCycleFinsets`. -/
@[simp, grind =]
theorem mem_inducedCycleFinsets {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} :
    S ∈ inducedCycleFinsets G k ↔
      #S = k ∧ Nonempty (cycleGraph k ≃g G.induce (S : Set V)) := by
  classical
  rw [inducedCycleFinsets_def, mem_filter, mem_powersetCard]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨subset_univ S, h.1⟩, h.2⟩⟩

/-- A finite graph `G` has a nonempty finset of induced `k`-cycles if and only if
`G.HasInducedCycle k`. -/
theorem inducedCycleFinsets_nonempty_iff_hasInducedCycle {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    (inducedCycleFinsets G k).Nonempty ↔ G.HasInducedCycle k := by
  rw [hasInducedCycle_iff]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨_, ⟨iso⟩⟩ := mem_inducedCycleFinsets.mp hS
    exact ⟨(Embedding.induce (S : Set V)).comp iso.toEmbedding⟩
  · rintro ⟨f⟩
    let S : Finset V := Finset.univ.map f.toEmbedding
    have hS_card : #S = k := by simp [S]
    let iso : cycleGraph k ≃g G.induce (S : Set V) :=
      { toEquiv := Equiv.ofBijective
          (fun i ↦ ⟨f i, mem_map_of_mem f.toEmbedding (mem_univ i)⟩)
          ⟨fun _ _ h ↦ f.injective (Subtype.mk.inj h),
            fun ⟨_, hy⟩ ↦ by
              obtain ⟨i, _, rfl⟩ := mem_map.mp hy
              exact ⟨i, rfl⟩⟩
        map_rel_iff' := f.map_rel_iff }
    exact ⟨S, mem_inducedCycleFinsets.mpr ⟨hS_card, ⟨iso⟩⟩⟩

/-- Induced even-cycle supersaturation at fixed parameters `c : ℝ` and `ℓ : ℕ`: there exist
constants `C > 1` and `C' > 0` such that every nonempty finite `(c, t)`-locally sparse graph `G`
(`0 < t`) on `n` vertices with at least `C * t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ)` edges contains at
least `C' * t ^ (2 * ℓ - 2) * n ^ 2` unlabeled induced copies of `C_{2 * ℓ}`. -/
def InducedEvenCycleSupersaturationAt.{u} (c : ℝ) (ℓ : ℕ) : Prop :=
  ∃ C C' : ℝ, 1 < C ∧ 0 < C' ∧
    ∀ {V : Type u} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
      0 < t → G.IsLocallySparse c t →
      C * t ^ (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
        (#G.edgeFinset : ℝ) →
      C' * t ^ (2 * ℓ - 2) * (Fintype.card V : ℝ) ^ 2 ≤
        (#(inducedCycleFinsets G (2 * ℓ)) : ℝ)

/-- Definitional expansion of
`Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt`. -/
theorem inducedEvenCycleSupersaturationAt_def.{u} (c : ℝ) (ℓ : ℕ) :
    InducedEvenCycleSupersaturationAt.{u} c ℓ =
      (∃ C C' : ℝ, 1 < C ∧ 0 < C' ∧
        ∀ {V : Type u} [Fintype V] [Nonempty V]
          (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
          0 < t → G.IsLocallySparse c t →
          C * t ^ (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
            (#G.edgeFinset : ℝ) →
          C' * t ^ (2 * ℓ - 2) * (Fintype.card V : ℝ) ^ 2 ≤
            (#(inducedCycleFinsets G (2 * ℓ)) : ℝ)) := by
  rfl

/-- Logical characterization of
`Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationAt`. -/
@[simp, grind =]
theorem inducedEvenCycleSupersaturationAt_iff.{u} {c : ℝ} {ℓ : ℕ} :
    InducedEvenCycleSupersaturationAt.{u} c ℓ ↔
      ∃ C C' : ℝ, 1 < C ∧ 0 < C' ∧
        ∀ {V : Type u} [Fintype V] [Nonempty V]
          (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
          0 < t → G.IsLocallySparse c t →
          C * t ^ (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
            (#G.edgeFinset : ℝ) →
          C' * t ^ (2 * ℓ - 2) * (Fintype.card V : ℝ) ^ 2 ≤
            (#(inducedCycleFinsets G (2 * ℓ)) : ℝ) := by
  rw [inducedEvenCycleSupersaturationAt_def.{u}]

/-- The induced even-cycle supersaturation problem: whether
`InducedEvenCycleSupersaturationAt.{u} c ℓ` holds for every real `c > 0` and integer `ℓ ≥ 2`. -/
def InducedEvenCycleSupersaturationProblem.{u} : Prop :=
  ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ → InducedEvenCycleSupersaturationAt.{u} c ℓ

/-- Definitional expansion of
`Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationProblem`. -/
theorem inducedEvenCycleSupersaturationProblem_def.{u} :
    InducedEvenCycleSupersaturationProblem.{u} =
      (∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ →
        InducedEvenCycleSupersaturationAt.{u} c ℓ) := by
  rfl

/-- Logical characterization of
`Papers.arxiv_2411_12659.InducedEvenCycleSupersaturationProblem`. -/
@[simp, grind =]
theorem inducedEvenCycleSupersaturationProblem_iff.{u} :
    InducedEvenCycleSupersaturationProblem.{u} ↔
      ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ →
        InducedEvenCycleSupersaturationAt.{u} c ℓ := by
  rw [inducedEvenCycleSupersaturationProblem_def.{u}]

/-- Supersaturation at `(c, ℓ)` implies the corresponding extremal existence threshold for an
induced `2 * ℓ`-cycle. -/
theorem InducedEvenCycleSupersaturationAt.exists_hasInducedCycle.{u} {c : ℝ} {ℓ : ℕ}
    (h : InducedEvenCycleSupersaturationAt.{u} c ℓ) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ},
        0 < t → G.IsLocallySparse c t →
        C * t ^ (1 - 1 / (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
          (#G.edgeFinset : ℝ) →
        G.HasInducedCycle (2 * ℓ) := by
  obtain ⟨C, C', hC1, hC'pos, hsup⟩ := inducedEvenCycleSupersaturationAt_iff.{u}.mp h
  refine ⟨C, hC1, fun {V} _ _ G _ {t} ht hsparse hedge ↦ ?_⟩
  have hcard := hsup G ht hsparse hedge
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < C' * t ^ (2 * ℓ - 2) * (Fintype.card V : ℝ) ^ 2 := by positivity
  have hne : (inducedCycleFinsets G (2 * ℓ)).Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (hpos.trans_le hcard))
  exact (inducedCycleFinsets_nonempty_iff_hasInducedCycle G (2 * ℓ)).mp hne

end SupersaturationProblem

/-! ### 2. Clique-Cluster Tightness Construction -/

section TightnessWitness

/-- The disjoint union `cliqueClusterGraph r s` of `r` cliques of order `s` has exactly
`r * s.choose 2` edges. -/
theorem card_edgeFinset_cliqueClusterGraph (r s : ℕ) :
    #(cliqueClusterGraph r s).edgeFinset = r * s.choose 2 := by
  have hdeg : ∀ p : Fin r × Fin s, (cliqueClusterGraph r s).degree p = s - 1 := by
    intro p
    rw [← card_neighborFinset_eq_degree]
    let emb : Fin s ↪ Fin r × Fin s := ⟨fun j ↦ (p.1, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hset : (cliqueClusterGraph r s).neighborFinset p = (univ.erase p.2).map emb := by
      ext q
      simp only [mem_neighborFinset, cliqueClusterGraph_adj, mem_map, mem_erase, mem_univ,
        and_true, emb]
      constructor
      · rintro ⟨hq1, hq2⟩
        exact ⟨q.2, hq2.symm, Prod.ext hq1 rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨rfl, hj.symm⟩
    rw [hset, card_map, card_erase_of_mem (mem_univ p.2), card_univ, Fintype.card_fin]
  have htwice := (cliqueClusterGraph r s).sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at htwice
  have hchoose : 2 * s.choose 2 = s * (s - 1) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    · have h1 := Nat.add_one_mul_choose_eq (s - 1) 1
      have hs1 : s - 1 + 1 = s := by omega
      rw [hs1, Nat.choose_one_right] at h1
      change s * (s - 1) = s.choose 2 * 2 at h1
      omega
  have hr_choose : 2 * (r * s.choose 2) = r * s * (s - 1) := by
    calc
      2 * (r * s.choose 2) = r * (2 * s.choose 2) := by ring
      _ = r * (s * (s - 1)) := by rw [hchoose]
      _ = r * s * (s - 1) := by ring
  omega

/-- General clique-cluster tightness family: whenever `0 < t`, `2 ≤ ℓ`, and
`(s : ℝ) ≤ (1 - c) * t`, `cliqueClusterGraph r s` is `(c, t)`-locally sparse, contains no induced
cycle of length `2 * ℓ`, and has `r * s.choose 2` edges. -/
theorem cliqueClusterGraph_tightness_general {c t : ℝ} (ht : 0 < t) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (r s : ℕ) (hs : (s : ℝ) ≤ (1 - c) * t) :
    (cliqueClusterGraph r s).IsLocallySparse c t ∧
      ¬ (cliqueClusterGraph r s).HasInducedCycle (2 * ℓ) ∧
      #(cliqueClusterGraph r s).edgeFinset = r * s.choose 2 := by
  refine ⟨isLocallySparse_cliqueClusterGraph ht hs, ?_,
    card_edgeFinset_cliqueClusterGraph r s⟩
  rw [hasInducedCycle_iff_isIndContained]
  exact not_isIndContained_cycleGraph_cliqueClusterGraph (by omega)

/-- Quantitative clique-cluster tightness witness in the `t = Θ(n)` regime: for every `0 < c < 1`,
`2 ≤ ℓ`, and `2 ≤ s`, setting `t = s / (1 - c)` on `G = cliqueClusterGraph 2 s` (`n = 2 * s`)
yields `s < t`, `G.IsLocallySparse c t`, `¬ G.HasInducedCycle (2 * ℓ)`,
`#G.edgeFinset = 2 * s.choose 2`, and
`((1 - c) ^ (1 - 1 / ℓ) / 8) * t ^ (1 - 1 / ℓ) * n ^ (1 + 1 / ℓ) ≤ #G.edgeFinset`, witnessing
both that the exponent `1 - 1 / ℓ` of `t` cannot be improved and that `C > 1` cannot be replaced
by an arbitrarily small positive constant. -/
theorem cliqueClusterGraph_tightness_witness {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (hs : 2 ≤ s) :
    let t : ℝ := (s : ℝ) / (1 - c)
    let G := cliqueClusterGraph 2 s
    (s : ℝ) < t ∧
      G.IsLocallySparse c t ∧
      ¬ G.HasInducedCycle (2 * ℓ) ∧
      #G.edgeFinset = 2 * s.choose 2 ∧
      ((1 - c) ^ (1 - 1 / (ℓ : ℝ)) / 8) * t ^ (1 - 1 / (ℓ : ℝ)) *
          (Fintype.card (Fin 2 × Fin s) : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤
        (#G.edgeFinset : ℝ) := by
  intro t G
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := div_pos hs_pos h1c_pos
  have hst : (s : ℝ) < t := by
    dsimp only [t]
    rw [lt_div_iff₀ h1c_pos]
    nlinarith
  have hs_le : (s : ℝ) ≤ (1 - c) * t := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ h1c_pos.ne']
  obtain ⟨hsparse, hno_cyc, hedge_eq⟩ := cliqueClusterGraph_tightness_general ht_pos hℓ 2 s hs_le
  refine ⟨hst, hsparse, hno_cyc, hedge_eq, ?_⟩
  have hedge_real : ((s : ℝ) ^ 2) / 2 ≤ (#G.edgeFinset : ℝ) := by
    have h2 : 2 * s.choose 2 = s * (s - 1) := by
      have h1 := Nat.add_one_mul_choose_eq (s - 1) 1
      have hs1 : s - 1 + 1 = s := by omega
      rw [hs1, Nat.choose_one_right] at h1
      change s * (s - 1) = s.choose 2 * 2 at h1
      omega
    have hnat : s ^ 2 ≤ 2 * (2 * s.choose 2) := by
      rw [h2]
      have hsub : s ≤ 2 * (s - 1) := by omega
      calc
        s ^ 2 = s * s := sq s
        _ ≤ s * (2 * (s - 1)) := Nat.mul_le_mul_left s hsub
        _ = 2 * (s * (s - 1)) := by ring
    have hreal : (s : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by
      rw [hedge_eq]
      exact_mod_cast hnat
    linarith
  have hprod_t : (1 - c) ^ (1 - 1 / (ℓ : ℝ)) * t ^ (1 - 1 / (ℓ : ℝ)) =
      (s : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := by
    rw [← Real.mul_rpow h1c_pos.le ht_pos.le]
    dsimp only [t]
    rw [mul_div_cancel₀ _ h1c_pos.ne']
  have hcard_prod : (Fintype.card (Fin 2 × Fin s) : ℝ) = 2 * (s : ℝ) := by
    simp [Fintype.card_prod]
  have hprod_n : (2 * (s : ℝ)) ^ (1 + 1 / (ℓ : ℝ)) ≤ 4 * (s : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
    rw [Real.mul_rpow zero_le_two hs_pos.le]
    have hexp_le : 1 + 1 / (ℓ : ℝ) ≤ 2 := by
      have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr hℓ
      have hdiv : 1 / (ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hℓ2
      linarith
    have h2pow : (2 : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤ 4 := by
      calc
        (2 : ℝ) ^ (1 + 1 / (ℓ : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
        _ = 4 := by norm_num
    exact mul_le_mul_of_nonneg_right h2pow (by positivity)
  have hs_rpow : (s : ℝ) ^ (1 - 1 / (ℓ : ℝ)) * (s : ℝ) ^ (1 + 1 / (ℓ : ℝ)) = (s : ℝ) ^ 2 := by
    rw [← Real.rpow_add hs_pos]
    have hexp : (1 - 1 / (ℓ : ℝ)) + (1 + 1 / (ℓ : ℝ)) = (2 : ℕ) := by ring
    rw [hexp, Real.rpow_natCast]
  calc
    ((1 - c) ^ (1 - 1 / (ℓ : ℝ)) / 8) * t ^ (1 - 1 / (ℓ : ℝ)) *
        (Fintype.card (Fin 2 × Fin s) : ℝ) ^ (1 + 1 / (ℓ : ℝ))
      = ((1 - c) ^ (1 - 1 / (ℓ : ℝ)) * t ^ (1 - 1 / (ℓ : ℝ))) *
          (2 * (s : ℝ)) ^ (1 + 1 / (ℓ : ℝ)) / 8 := by rw [hcard_prod]; ring
    _ = (s : ℝ) ^ (1 - 1 / (ℓ : ℝ)) * (2 * (s : ℝ)) ^ (1 + 1 / (ℓ : ℝ)) / 8 := by rw [hprod_t]
    _ ≤ (s : ℝ) ^ (1 - 1 / (ℓ : ℝ)) * (4 * (s : ℝ) ^ (1 + 1 / (ℓ : ℝ))) / 8 := by gcongr
    _ = ((s : ℝ) ^ (1 - 1 / (ℓ : ℝ)) * (s : ℝ) ^ (1 + 1 / (ℓ : ℝ))) / 2 := by ring
    _ = (s : ℝ) ^ 2 / 2 := by rw [hs_rpow]
    _ ≤ (#G.edgeFinset : ℝ) := hedge_real

end TightnessWitness

end Papers.arxiv_2411_12659
