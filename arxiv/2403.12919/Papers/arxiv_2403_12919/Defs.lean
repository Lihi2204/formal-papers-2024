/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Foundational Definitions for Generalized Ramsey–Turán Density for Cliques

Core definitions for Gao–Jiang–Liu–Sankar, *Generalized Ramsey–Turán density for cliques*:
generalized Ramsey–Turán numbers and densities, finite weighted graphs and their densities,
the forbidden weighted clique family $\mathcal{K}_t$ and $\pi_s(\mathcal{K}_t)$, $(b,a)$-partitions
for weighted graphs and graph sequences, and the Balogh–Liu–Sharifzadeh conjectures.

## Main declarations

- **Clique counts and densities**: `RamseyTuran.labelledCliqueCount`,
  `RamseyTuran.labelledCliqueCount_eq_factorial_mul_card_cliqueFinset`,
  `RamseyTuran.graphCliqueDensity`, `RamseyTuran.chooseCliqueDensity`,
  `RamseyTuran.chooseCliqueDensity_eq_pow_div_descFactorial_mul_graphCliqueDensity`,
  `RamseyTuran.graphCliqueDensity_le_chooseCliqueDensity`,
  `RamseyTuran.tendsto_pow_div_descFactorial`.
- **Ramsey–Turán numbers and density**: `RamseyTuran.ramseyTuranNumber`,
  `RamseyTuran.ramseyTuranNumberReal`, `RamseyTuran.ramseyTuranNumberReal_eq_ramseyTuranNumber`,
  `RamseyTuran.ramseyTuranLimsup`, `RamseyTuran.ramseyTuranDensity`,
  `RamseyTuran.ramseyTuranDensity_eq_of_bounds`.
- **Weighted graphs and $\mathcal{K}_t$-freeness**: `RamseyTuran.WeightedGraph`,
  `RamseyTuran.WeightedGraph.reindex`, `RamseyTuran.WeightedGraph.thresholdGraph`,
  `RamseyTuran.WeightedGraph.homDensity`, `RamseyTuran.WeightedGraph.cliqueDensity`,
  `RamseyTuran.WeightedGraph.homDensity_top_eq_cliqueDensity`,
  `RamseyTuran.WeightedGraph.IsWeightedClique`, `RamseyTuran.WeightedGraph.IsWeightedCliqueFree`,
  `RamseyTuran.WeightedGraph.roundHalf`, `RamseyTuran.weightedTuranDensity`,
  `RamseyTuran.completeBalancedWeightedGraph`.
- **$(b,a)$-partitions and BLS conjectures**: `RamseyTuran.WeightedGraph.SatisfiesA1`,
  `RamseyTuran.WeightedGraph.HasBlockPartition`, `RamseyTuran.WeightedGraph.SatisfiesA3`,
  `RamseyTuran.WeightedGraph.SatisfiesA4`, `RamseyTuran.WeightedGraph.SatisfiesA5`,
  `RamseyTuran.WeightedGraph.AdmitsWeightedPartition`, `RamseyTuran.IsExtremalFamily`,
  `RamseyTuran.AdmitsGraphPartition`, `RamseyTuran.BLSConjecture`,
  `RamseyTuran.blsConjecture_iff_cases`, `RamseyTuran.BLSWeightedConjecture`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 138–145): $\mathrm{RT}(n, K_s, K_t, \ell)$, $\varrho_s(K_t)$, extremal graphs.
- Definition `\ref{def:type}` (lines 156–162): `RamseyTuran.AdmitsGraphPartition`.
- Conjecture `\ref{conj}` (lines 632–638): `RamseyTuran.BLSConjecture`.
- Section 2 (lines 668–693, 795): `RamseyTuran.WeightedGraph`, `homDensity`, `cliqueDensity`,
  `IsWeightedClique`, `IsWeightedCliqueFree`, `weightedTuranDensity`, `graphCliqueDensity`.
- Theorem `\ref{thm:weight:main}` (lines 912–924): properties `(A1)`–`(A5)`.
- Section 4 (lines 1310–1318), Conjecture `\ref{conj-wg}`: `AdmitsWeightedPartition`,
  `BLSWeightedConjecture`, `completeBalancedWeightedGraph`.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Generalized Ramsey–Turán Numbers and Density -/

section CliqueDensity

variable {V : Type*} [Fintype V]

/-- The number of labelled copies of $K_s$ in a finite simple graph $G$, i.e., tuples
$f : \mathrm{Fin}\,s \to V$ whose coordinates are pairwise adjacent in $G$. -/
def labelledCliqueCount (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin s → V ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))).card

lemma labelledCliqueCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    labelledCliqueCount G s =
      (Finset.univ.filter (fun f : Fin s → V ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))).card := rfl

/-- Every labelled $K_s$ in $G$ corresponds to one of $s!$ orderings of an unordered $s$-clique. -/
theorem labelledCliqueCount_eq_factorial_mul_card_cliqueFinset [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    labelledCliqueCount G s = s.factorial * (G.cliqueFinset s).card := by
  rw [labelledCliqueCount_def]
  set S : Finset (Fin s → V) :=
    Finset.univ.filter (fun f : Fin s → V ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j))
  have hinj : ∀ {f : Fin s → V}, f ∈ S → Function.Injective f := fun hf i j hij ↦ by
    by_contra hne; exact ((Finset.mem_filter.mp hf).2 i j hne).ne hij
  have hmaps : ∀ f ∈ S, Finset.univ.image f ∈ G.cliqueFinset s := fun f hf ↦ by
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    refine ⟨fun u hu v hv huv ↦ ?_,
      by rw [Finset.card_image_of_injective _ (hinj hf), Finset.card_univ, Fintype.card_fin]⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, _, rfl⟩
    exact (Finset.mem_filter.mp hf).2 i j (fun h ↦ huv (congrArg f h))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ C ∈ G.cliqueFinset s,
      (S.filter (fun f ↦ Finset.univ.image f = C)).card = s.factorial := fun C hC ↦ by
    rw [SimpleGraph.mem_cliqueFinset_iff] at hC
    have hbij : (S.filter (fun f ↦ Finset.univ.image f = C)).card = Fintype.card (Fin s ↪ C) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun f hf ↦ ⟨fun i ↦ ⟨f i, (Finset.mem_filter.mp hf).2 ▸
          Finset.mem_image_of_mem f (Finset.mem_univ i)⟩,
          fun i j h ↦ hinj (Finset.mem_filter.mp hf).1 (congrArg Subtype.val h)⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ funext fun i ↦ congrArg Subtype.val (DFunLike.congr_fun heq i))
        (fun e _ ↦ ⟨fun i ↦ (e i).val, ?_, by ext i; rfl⟩)
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i j hij ↦
        hC.isClique (e i).property (e j).property (fun h ↦ hij (e.injective (Subtype.ext h)))⟩, ?_⟩
      refine Finset.eq_of_subset_of_card_le (fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (e i).property) ?_
      have hinj' : Function.Injective (fun i : Fin s ↦ (e i).val) :=
        Subtype.val_injective.comp e.injective
      rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin, hC.card_eq]
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, hC.card_eq, Fintype.card_fin,
      Nat.descFactorial_self]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The labelled $K_s$-density $d_{K_s}(G) = \frac{\#\{\text{labelled } K_s\}}{|V|^s}$ of a
finite simple graph $G$. -/
noncomputable def graphCliqueDensity (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) : ℝ :=
  (labelledCliqueCount G s : ℝ) / (Fintype.card V : ℝ) ^ s

lemma graphCliqueDensity_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    graphCliqueDensity G s = (labelledCliqueCount G s : ℝ) / (Fintype.card V : ℝ) ^ s := rfl

/-- The normalized $K_s$-density $N(K_s, G) / \binom{|V|}{s}$ of a finite simple graph $G$. -/
noncomputable def chooseCliqueDensity [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) : ℝ :=
  ((G.cliqueFinset s).card : ℝ) / (Nat.choose (Fintype.card V) s : ℝ)

lemma chooseCliqueDensity_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    chooseCliqueDensity G s =
      ((G.cliqueFinset s).card : ℝ) / (Nat.choose (Fintype.card V) s : ℝ) := rfl

lemma graphCliqueDensity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    0 ≤ graphCliqueDensity G s := by rw [graphCliqueDensity_def]; positivity

lemma graphCliqueDensity_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    graphCliqueDensity G s ≤ 1 := by
  rw [graphCliqueDensity_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have hle : labelledCliqueCount G s ≤ Fintype.card V ^ s :=
    (Finset.card_filter_le _ _).trans_eq (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin])
  exact_mod_cast hle

lemma chooseCliqueDensity_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) : 0 ≤ chooseCliqueDensity G s := by rw [chooseCliqueDensity_def]; positivity

lemma chooseCliqueDensity_le_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) : chooseCliqueDensity G s ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast G.card_cliqueFinset_le (n := s)) (by positivity)

/-- Exact proportionality between `chooseCliqueDensity` and `graphCliqueDensity` when
$s \le |V|$. -/
theorem chooseCliqueDensity_eq_pow_div_descFactorial_mul_graphCliqueDensity [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : s ≤ Fintype.card V) :
    chooseCliqueDensity G s =
      ((Fintype.card V : ℝ) ^ s / (Nat.descFactorial (Fintype.card V) s : ℝ)) *
        graphCliqueDensity G s := by
  rw [chooseCliqueDensity_def, graphCliqueDensity_def,
    labelledCliqueCount_eq_factorial_mul_card_cliqueFinset, Nat.cast_mul]
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial (Fintype.card V) s : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hs
  have hchoose_pos : (0 : ℝ) < (Nat.choose (Fintype.card V) s : ℝ) := by
    exact_mod_cast Nat.choose_pos hs
  have hpow_ne : (Fintype.card V : ℝ) ^ s ≠ 0 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs'
    · simp
    · exact pow_ne_zero s (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le hs' hs)))
  have hdesc_eq : (Nat.descFactorial (Fintype.card V) s : ℝ) =
      (s.factorial : ℝ) * (Nat.choose (Fintype.card V) s : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (Fintype.card V) s
  field_simp [hdesc_pos.ne', hchoose_pos.ne', hpow_ne]; rw [hdesc_eq]; ring

/-- The labelled $K_s$-density never exceeds the normalized $K_s$-density when $s \le |V|$. -/
theorem graphCliqueDensity_le_chooseCliqueDensity [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ} (hs : s ≤ Fintype.card V) :
    graphCliqueDensity G s ≤ chooseCliqueDensity G s := by
  rw [chooseCliqueDensity_eq_pow_div_descFactorial_mul_graphCliqueDensity G hs]
  have hge : 1 ≤ (Fintype.card V : ℝ) ^ s / (Nat.descFactorial (Fintype.card V) s : ℝ) :=
    (one_le_div (by exact_mod_cast Nat.descFactorial_pos.mpr hs)).mpr
      (by exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) s)
  simpa using mul_le_mul_of_nonneg_right hge (graphCliqueDensity_nonneg G s)

/-- As $n \to \infty$, the ratio $n^s / (n)_s$ converges to $1$. -/
theorem tendsto_pow_div_descFactorial (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s / (Nat.descFactorial n s : ℝ)) atTop (𝓝 1) := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hstep : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - (k : ℝ))) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
      have hinv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (k : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using hsub.inv₀ one_ne_zero
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := by
        have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
        linarith
      field_simp [hn0, hnk]
    have hmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - (k : ℝ))) *
        ((n : ℝ) ^ k / (Nat.descFactorial n k : ℝ))) atTop (𝓝 1) := by
      simpa using hstep.mul ih
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n), pow_succ',
      div_mul_div_comm]

end CliqueDensity

section RamseyTuranNumber

/-- The generalized Ramsey–Turán number $\mathrm{RT}(n, K_s, K_t, \ell)$: the maximum number of
$s$-cliques in an $n$-vertex $K_t$-free graph with independence number strictly less than $\ell$. -/
noncomputable def ramseyTuranNumber (n s t ℓ : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.CliqueFree t ∧ G.indepNum < ℓ ∧ (G.cliqueFinset s).card = m}

lemma ramseyTuranNumber_def (n s t ℓ : ℕ) :
    ramseyTuranNumber n s t ℓ =
      sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.CliqueFree t ∧ G.indepNum < ℓ ∧ (G.cliqueFinset s).card = m} := rfl

/-- The generalized Ramsey–Turán number with real independence threshold $\delta n$: the maximum
number of $s$-cliques in an $n$-vertex $K_t$-free graph with $\alpha(G) < \delta n$. -/
noncomputable def ramseyTuranNumberReal (n s t : ℕ) (δ : ℝ) : ℕ :=
  sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.CliqueFree t ∧ (G.indepNum : ℝ) < δ * (n : ℝ) ∧ (G.cliqueFinset s).card = m}

lemma ramseyTuranNumberReal_def (n s t : ℕ) (δ : ℝ) :
    ramseyTuranNumberReal n s t δ =
      sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.CliqueFree t ∧ (G.indepNum : ℝ) < δ * (n : ℝ) ∧ (G.cliqueFinset s).card = m} := rfl

/-- Bridging lemma: the real threshold $\alpha(G) < \delta n$ coincides with the integer threshold
$\alpha(G) < \lceil \delta n \rceil_+$. -/
theorem ramseyTuranNumberReal_eq_ramseyTuranNumber (n s t : ℕ) (δ : ℝ) :
    ramseyTuranNumberReal n s t δ = ramseyTuranNumber n s t ⌈δ * (n : ℝ)⌉₊ := by
  rw [ramseyTuranNumberReal_def, ramseyTuranNumber_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, Nat.lt_ceil]

private lemma bddAbove_ramseyTuranSet (n s t ℓ : ℕ) :
    BddAbove {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.CliqueFree t ∧ G.indepNum < ℓ ∧ (G.cliqueFinset s).card = m} := by
  refine ⟨Nat.choose n s, ?_⟩
  rintro m ⟨G, _, _, _, rfl⟩; simpa using G.card_cliqueFinset_le (n := s)

lemma ramseyTuranNumber_le_choose (n s t ℓ : ℕ) :
    ramseyTuranNumber n s t ℓ ≤ Nat.choose n s := by
  rw [ramseyTuranNumber_def]; refine csSup_le' ?_
  rintro m ⟨G, _, _, _, rfl⟩; simpa using G.card_cliqueFinset_le (n := s)

lemma ramseyTuranNumberReal_le_choose (n s t : ℕ) (δ : ℝ) :
    ramseyTuranNumberReal n s t δ ≤ Nat.choose n s :=
  ramseyTuranNumberReal_eq_ramseyTuranNumber n s t δ ▸
    ramseyTuranNumber_le_choose n s t ⌈δ * (n : ℝ)⌉₊

lemma card_cliqueFinset_le_ramseyTuranNumber {n s t ℓ : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree t) (hind : G.indepNum < ℓ) :
    (G.cliqueFinset s).card ≤ ramseyTuranNumber n s t ℓ :=
  le_csSup (bddAbove_ramseyTuranSet n s t ℓ) ⟨G, inferInstance, hcf, hind, rfl⟩

lemma card_cliqueFinset_le_ramseyTuranNumberReal {n s t : ℕ} {δ : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree t) (hind : (G.indepNum : ℝ) < δ * (n : ℝ)) :
    (G.cliqueFinset s).card ≤ ramseyTuranNumberReal n s t δ := by
  rw [ramseyTuranNumberReal_eq_ramseyTuranNumber]
  exact card_cliqueFinset_le_ramseyTuranNumber G hcf (Nat.lt_ceil.mpr hind)

lemma ramseyTuranNumberReal_mono_delta {n s t : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    ramseyTuranNumberReal n s t δ₁ ≤ ramseyTuranNumberReal n s t δ₂ := by
  rw [ramseyTuranNumberReal_def]; refine csSup_le' ?_
  rintro m ⟨G, inst, hcf, hind, rfl⟩
  exact @card_cliqueFinset_le_ramseyTuranNumberReal n s t δ₂ G inst hcf
    (lt_of_lt_of_le hind (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)))

/-- When at least one admissible graph exists, the supremum defining `ramseyTuranNumberReal` is
attained by some $n$-vertex graph. -/
theorem exists_graph_eq_ramseyTuranNumberReal {n s t : ℕ} {δ : ℝ}
    (hne : ∃ G : SimpleGraph (Fin n), G.CliqueFree t ∧ (G.indepNum : ℝ) < δ * (n : ℝ)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.CliqueFree t ∧ (G.indepNum : ℝ) < δ * (n : ℝ) ∧
        (G.cliqueFinset s).card = ramseyTuranNumberReal n s t δ := by
  classical
  rcases hne with ⟨G₀, hcf₀, hind₀⟩
  have hmem := Nat.sSup_mem
    (s := {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.CliqueFree t ∧ G.indepNum < ⌈δ * (n : ℝ)⌉₊ ∧ (G.cliqueFinset s).card = m})
    ⟨(G₀.cliqueFinset s).card, G₀, inferInstance, hcf₀, Nat.lt_ceil.mpr hind₀, rfl⟩
    (bddAbove_ramseyTuranSet n s t ⌈δ * (n : ℝ)⌉₊)
  rcases hmem with ⟨G, inst, hcf, hind, hcard⟩
  exact ⟨G, inst, hcf, Nat.lt_ceil.mp hind,
    hcard.trans (ramseyTuranNumberReal_eq_ramseyTuranNumber n s t δ).symm⟩

/-- The asymptotic upper density $\limsup_{n \to \infty} \mathrm{RT}(n, K_s, K_t, \delta n) /
\binom{n}{s}$ at independence threshold $\delta$. -/
noncomputable def ramseyTuranLimsup (s t : ℕ) (δ : ℝ) : ℝ :=
  limsup (fun n : ℕ ↦ ((ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ))) atTop

lemma ramseyTuranLimsup_def (s t : ℕ) (δ : ℝ) :
    ramseyTuranLimsup s t δ =
      limsup (fun n : ℕ ↦ ((ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ))) atTop :=
  rfl

/-- The Ramsey–Turán density $\varrho_s(K_t) = \inf_{\delta > 0} \limsup_{n \to \infty}
\mathrm{RT}(n, K_s, K_t, \delta n) / \binom{n}{s}$. -/
noncomputable def ramseyTuranDensity (s t : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ δ : ℝ, 0 < δ ∧ x = ramseyTuranLimsup s t δ}

lemma ramseyTuranDensity_def (s t : ℕ) :
    ramseyTuranDensity s t =
      sInf {x : ℝ | ∃ δ : ℝ, 0 < δ ∧ x = ramseyTuranLimsup s t δ} := rfl

private lemma ramseyTuranRatio_nonneg (n s t : ℕ) (δ : ℝ) :
    0 ≤ (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ) := by positivity

private lemma ramseyTuranRatio_le_one (n s t : ℕ) (δ : ℝ) :
    (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast ramseyTuranNumberReal_le_choose n s t δ) (by positivity)

private lemma isBoundedUnder_le_ramseyTuranRatio (s t : ℕ) (δ : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ)) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ ramseyTuranRatio_le_one n s t δ)⟩

private lemma isBoundedUnder_ge_ramseyTuranRatio (s t : ℕ) (δ : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ)) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ ramseyTuranRatio_nonneg n s t δ)⟩

lemma ramseyTuranLimsup_nonneg (s t : ℕ) (δ : ℝ) : 0 ≤ ramseyTuranLimsup s t δ :=
  le_limsup_of_le (isBoundedUnder_le_ramseyTuranRatio s t δ) fun _ hb ↦ by
    rcases (hb.and (Eventually.of_forall fun n ↦ ramseyTuranRatio_nonneg n s t δ)).exists with
      ⟨_, hnb, h0n⟩
    exact h0n.trans hnb

lemma ramseyTuranLimsup_le_one (s t : ℕ) (δ : ℝ) : ramseyTuranLimsup s t δ ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun n ↦ ramseyTuranRatio_nonneg n s t δ))
    (Eventually.of_forall fun n ↦ ramseyTuranRatio_le_one n s t δ)

lemma ramseyTuranLimsup_mono {s t : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    ramseyTuranLimsup s t δ₁ ≤ ramseyTuranLimsup s t δ₂ :=
  limsup_le_limsup
    (Eventually.of_forall fun _ ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (ramseyTuranNumberReal_mono_delta hδ)) (Nat.cast_nonneg _))
    (isCoboundedUnder_le_of_le atTop (fun n ↦ ramseyTuranRatio_nonneg n s t δ₁))
    (isBoundedUnder_le_ramseyTuranRatio s t δ₂)

lemma ramseyTuranDensity_nonneg (s t : ℕ) : 0 ≤ ramseyTuranDensity s t :=
  Real.sInf_nonneg fun _ ⟨δ, _, h⟩ ↦ h ▸ ramseyTuranLimsup_nonneg s t δ

lemma ramseyTuranDensity_le_limsup {s t : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ramseyTuranDensity s t ≤ ramseyTuranLimsup s t δ :=
  csInf_le ⟨0, fun _ ⟨δ', _, h⟩ ↦ h ▸ ramseyTuranLimsup_nonneg s t δ'⟩ ⟨δ, hδ, rfl⟩

lemma ramseyTuranDensity_le_one (s t : ℕ) : ramseyTuranDensity s t ≤ 1 :=
  (ramseyTuranDensity_le_limsup (δ := 1) zero_lt_one).trans (ramseyTuranLimsup_le_one s t 1)

/-- Squeeze characterization of `ramseyTuranDensity`: matching asymptotic upper and lower bounds
as $\delta \to 0^+$ identify $\varrho_s(K_t) = L$ and show that both the $\limsup$ and $\liminf$
curves converge to $L$ as $\delta \to 0^+$. -/
theorem ramseyTuranDensity_eq_of_bounds {s t : ℕ} {L : ℝ}
    (hU : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ) ≤ L + ε)
    (hL : ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      L - ε ≤ (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ)) :
    ramseyTuranDensity s t = L ∧
    Tendsto (ramseyTuranLimsup s t) (𝓝[>] 0) (𝓝 L) ∧
    Tendsto
      (fun δ ↦ liminf (fun n : ℕ ↦ (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ))
        atTop)
      (𝓝[>] 0) (𝓝 L) := by
  let g : ℝ → ℝ := fun δ ↦
    liminf (fun n : ℕ ↦ (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ)) atTop
  have hinf_ge : ∀ δ > 0, L ≤ g δ := fun δ hδ ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      have := le_liminf_of_le
        (isCoboundedUnder_ge_of_le atTop (fun n ↦ ramseyTuranRatio_le_one n s t δ)) (hL δ hδ ε hε)
      linarith
  have hinf_le : ∀ δ : ℝ, g δ ≤ ramseyTuranLimsup s t δ := fun δ ↦
    liminf_le_limsup (isBoundedUnder_le_ramseyTuranRatio s t δ)
      (isBoundedUnder_ge_ramseyTuranRatio s t δ)
  have hsup_ge : ∀ δ > 0, L ≤ ramseyTuranLimsup s t δ := fun δ hδ ↦
    (hinf_ge δ hδ).trans (hinf_le δ)
  have hsup_le : ∀ ε > 0, ∃ δ₀ > 0, ramseyTuranLimsup s t δ₀ ≤ L + ε := fun ε hε ↦ by
    rcases hU ε hε with ⟨δ₀, hδ₀, hev⟩
    exact ⟨δ₀, hδ₀, limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (fun n ↦ ramseyTuranRatio_nonneg n s t δ₀)) hev⟩
  have hdens : ramseyTuranDensity s t = L := le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by
      rcases hsup_le ε hε with ⟨δ₀, hδ₀, hle⟩; exact (ramseyTuranDensity_le_limsup hδ₀).trans hle)
    (le_csInf ⟨ramseyTuranLimsup s t 1, 1, zero_lt_one, rfl⟩ fun _ ⟨δ, hδ, h⟩ ↦ h ▸ hsup_ge δ hδ)
  have hsqueeze : ∀ f : ℝ → ℝ, (∀ δ > 0, L ≤ f δ) → (∀ δ > 0, f δ ≤ ramseyTuranLimsup s t δ) →
      Tendsto f (𝓝[>] 0) (𝓝 L) := fun f hlo hhi ↦ by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    rcases hsup_le (ε / 2) (half_pos hε) with ⟨δ₀, hδ₀, hle⟩
    refine ⟨δ₀, hδ₀, fun δ hδpos hdist ↦ ?_⟩
    rw [Set.mem_Ioi] at hδpos; rw [Real.dist_eq, sub_zero, abs_of_pos hδpos] at hdist
    have h1 := hlo δ hδpos
    have h2 := (hhi δ hδpos).trans ((ramseyTuranLimsup_mono hdist.le).trans hle)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  exact ⟨hdens, hsqueeze (ramseyTuranLimsup s t) hsup_ge (fun _ _ ↦ le_rfl),
    hsqueeze g hinf_ge (fun δ _ ↦ hinf_le δ)⟩

end RamseyTuranNumber

/-! ### 2. Weighted Graphs, Subgraph Densities, and $\mathcal{K}_t$-Freeness -/

/-- A finite weighted graph $R = (V, w)$ with probability vertex weights summing to $1$ and
symmetric edge weights in $[0, 1]$ vanishing on the diagonal. -/
@[ext]
structure WeightedGraph (V : Type*) [Fintype V] where
  /-- Vertex weight function. -/
  vWeight : V → ℝ
  /-- Edge weight function. -/
  eWeight : V → V → ℝ
  /-- Vertex weights are nonnegative. -/
  vWeight_nonneg : ∀ v, 0 ≤ vWeight v
  /-- Vertex weights sum to $1$. -/
  sum_vWeight : ∑ v, vWeight v = 1
  /-- Edge weights are nonnegative. -/
  eWeight_nonneg : ∀ u v, 0 ≤ eWeight u v
  /-- Edge weights are at most $1$. -/
  eWeight_le_one : ∀ u v, eWeight u v ≤ 1
  /-- Edge weights are symmetric. -/
  eWeight_symm : ∀ u v, eWeight u v = eWeight v u
  /-- Diagonal edge weights are $0$. -/
  eWeight_self : ∀ v, eWeight v v = 0

namespace WeightedGraph

variable {V W : Type*} [Fintype V] [Fintype W]

lemma vWeight_le_one (R : WeightedGraph V) (v : V) : R.vWeight v ≤ 1 :=
  (Finset.single_le_sum (fun w _ ↦ R.vWeight_nonneg w) (Finset.mem_univ v)).trans_eq R.sum_vWeight

/-- Every weighted graph has a nonempty vertex set, because its vertex weights sum to $1$. -/
lemma nonempty_of_weightedGraph (R : WeightedGraph V) : Nonempty V := by
  by_contra h; rw [not_nonempty_iff] at h; have hsum := R.sum_vWeight; simp at hsum

/-- Relabel the vertex set of a weighted graph along a bijection $e : V \simeq W$. -/
def reindex (e : V ≃ W) (R : WeightedGraph V) : WeightedGraph W where
  vWeight w := R.vWeight (e.symm w)
  eWeight u v := R.eWeight (e.symm u) (e.symm v)
  vWeight_nonneg w := R.vWeight_nonneg (e.symm w)
  sum_vWeight := by rw [Equiv.sum_comp e.symm R.vWeight, R.sum_vWeight]
  eWeight_nonneg _ _ := R.eWeight_nonneg _ _
  eWeight_le_one _ _ := R.eWeight_le_one _ _
  eWeight_symm _ _ := R.eWeight_symm _ _
  eWeight_self _ := R.eWeight_self _

@[simp]
lemma reindex_vWeight (e : V ≃ W) (R : WeightedGraph V) (w : W) :
    (R.reindex e).vWeight w = R.vWeight (e.symm w) := rfl

@[simp]
lemma reindex_eWeight (e : V ≃ W) (R : WeightedGraph V) (u v : W) :
    (R.reindex e).eWeight u v = R.eWeight (e.symm u) (e.symm v) := rfl

/-- The threshold spanning subgraph $R_{>\alpha}$ keeping edges of weight strictly greater than
$\alpha$. -/
def thresholdGraph (R : WeightedGraph V) (α : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ α < R.eWeight u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, R.eWeight_symm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma thresholdGraph_adj (R : WeightedGraph V) (α : ℝ) {u v : V} :
    (R.thresholdGraph α).Adj u v ↔ u ≠ v ∧ α < R.eWeight u v := Iff.rfl

lemma thresholdGraph_adj_of_nonneg (R : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) {u v : V} :
    (R.thresholdGraph α).Adj u v ↔ α < R.eWeight u v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨by rintro rfl; rw [R.eWeight_self] at h; linarith, h⟩⟩

lemma thresholdGraph_anti (R : WeightedGraph V) {α β : ℝ} (h : α ≤ β) :
    R.thresholdGraph β ≤ R.thresholdGraph α :=
  fun _ _ huv ↦ ⟨huv.1, lt_of_le_of_lt h huv.2⟩

lemma thresholdGraph_le_of_le {R₁ R₂ : WeightedGraph V}
    (h : ∀ u v, R₁.eWeight u v ≤ R₂.eWeight u v) (α : ℝ) :
    R₁.thresholdGraph α ≤ R₂.thresholdGraph α :=
  fun u v huv ↦ ⟨huv.1, lt_of_lt_of_le huv.2 (h u v)⟩

lemma thresholdGraph_reindex_adj (e : V ≃ W) (R : WeightedGraph V) (α : ℝ) {u v : W} :
    ((R.reindex e).thresholdGraph α).Adj u v ↔
      (R.thresholdGraph α).Adj (e.symm u) (e.symm v) := by
  simp [e.symm.injective.ne_iff]

/-- The $H$-homomorphism density $d_H(R)$ of a finite simple graph $H$ in a weighted graph $R$. -/
noncomputable def homDensity (R : WeightedGraph V) {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] : ℝ :=
  ∑ σ : U → V,
    (∏ u : U, R.vWeight (σ u)) *
      ∏ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u₁ u₂ ↦ R.eWeight (σ u₁) (σ u₂),
          fun u₁ u₂ ↦ R.eWeight_symm (σ u₁) (σ u₂)⟩ e

lemma homDensity_def (R : WeightedGraph V) {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] :
    R.homDensity H = ∑ σ : U → V, (∏ u : U, R.vWeight (σ u)) *
      ∏ e ∈ H.edgeFinset, Sym2.lift ⟨fun u₁ u₂ ↦ R.eWeight (σ u₁) (σ u₂),
        fun u₁ u₂ ↦ R.eWeight_symm (σ u₁) (σ u₂)⟩ e := rfl

/-- The $K_s$-density $d_{K_s}(R)$ of a weighted graph $R$. -/
noncomputable def cliqueDensity (R : WeightedGraph V) (s : ℕ) : ℝ :=
  ∑ σ : Fin s → V,
    (∏ i : Fin s, R.vWeight (σ i)) *
      ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j)

lemma cliqueDensity_def (R : WeightedGraph V) (s : ℕ) :
    R.cliqueDensity s = ∑ σ : Fin s → V, (∏ i : Fin s, R.vWeight (σ i)) *
      ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j) := rfl

/-- The homomorphism density of the complete graph $K_s$ equals `cliqueDensity`. -/
theorem homDensity_top_eq_cliqueDensity (R : WeightedGraph V) (s : ℕ) :
    R.homDensity (⊤ : SimpleGraph (Fin s)) = R.cliqueDensity s := by
  rw [homDensity_def, cliqueDensity_def]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  rw [Finset.prod_sigma' Finset.univ (fun i : Fin s ↦ Finset.univ.filter (fun j ↦ i < j))
    (fun i j ↦ R.eWeight (σ i) (σ j))]
  symm
  refine Finset.prod_bij (fun q _ ↦ s(q.1, q.2))
    (fun q hq ↦ by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact ne_of_lt (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2)
    (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
      have lt₁ : a₁ < b₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2
      have lt₂ : a₂ < b₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (lt_asymm lt₁ lt₂))
    (fun e he ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
        rcases lt_or_gt_of_ne he with hab | hba
        · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩, rfl⟩
        · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩⟩, Sym2.eq_swap⟩)
    (fun _ _ ↦ rfl)

@[simp]
lemma cliqueDensity_zero (R : WeightedGraph V) : R.cliqueDensity 0 = 1 := by
  rw [cliqueDensity_def]; simp

@[simp]
lemma cliqueDensity_one (R : WeightedGraph V) : R.cliqueDensity 1 = 1 := by
  rw [cliqueDensity_def]
  have h1 : ∀ σ : Fin 1 → V, (∏ i : Fin 1, R.vWeight (σ i)) *
      (∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j)) =
      R.vWeight (σ 0) := fun _ ↦ by simp [Finset.filter_singleton]
  simp_rw [h1]
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) (fun σ ↦ R.vWeight (σ 0))
    R.vWeight (fun _ ↦ rfl)).trans R.sum_vWeight

lemma cliqueDensity_nonneg (R : WeightedGraph V) (s : ℕ) : 0 ≤ R.cliqueDensity s :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ R.vWeight_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ R.eWeight_nonneg _ _)

lemma cliqueDensity_le_one (R : WeightedGraph V) (s : ℕ) : R.cliqueDensity s ≤ 1 := by
  rw [cliqueDensity_def]
  calc
    _ ≤ ∑ σ : Fin s → V, ∏ i : Fin s, R.vWeight (σ i) :=
      Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_right
        (Finset.prod_nonneg fun _ _ ↦ R.vWeight_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ R.eWeight_nonneg _ _)
          fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ R.eWeight_nonneg _ _)
            fun _ _ ↦ R.eWeight_le_one _ _)
    _ = ∏ _i : Fin s, ∑ v : V, R.vWeight v := (Fintype.prod_sum (fun _ v ↦ R.vWeight v)).symm
    _ = 1 := by simp [R.sum_vWeight]

lemma cliqueDensity_reindex (e : V ≃ W) (R : WeightedGraph V) (s : ℕ) :
    (R.reindex e).cliqueDensity s = R.cliqueDensity s := by
  rw [cliqueDensity_def, cliqueDensity_def]
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin s)) e.symm) _ _ fun _ ↦ by
    simp [Equiv.arrowCongr_apply]

/-- Non-injective vertex tuples contribute $0$ to `cliqueDensity` since diagonal edge weights
vanish. -/
theorem cliqueDensity_eq_sum_inj [DecidableEq V] (R : WeightedGraph V) (s : ℕ) :
    R.cliqueDensity s =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin s → V ↦ Function.Injective σ),
        (∏ i : Fin s, R.vWeight (σ i)) *
          ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), R.eWeight (σ i) (σ j) := by
  rw [cliqueDensity_def]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hnot ↦ ?_
  rw [Finset.mem_filter] at hnot; push Not at hnot
  have hni : ¬ Function.Injective σ := hnot (Finset.mem_univ σ)
  simp only [Function.Injective, not_forall] at hni
  rcases hni with ⟨i, j, hσij, hne⟩
  have hzero :
      ∏ a : Fin s, ∏ b ∈ Finset.univ.filter (fun b ↦ a < b), R.eWeight (σ a) (σ b) = 0 := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
          (by rw [hσij, R.eWeight_self]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji⟩)
          (by rw [hσij, R.eWeight_self]))
  rw [hzero, mul_zero]

lemma cliqueDensity_eq_zero_of_card_lt (R : WeightedGraph V) {s : ℕ} (h : Fintype.card V < s) :
    R.cliqueDensity s = 0 := by
  classical
  rw [R.cliqueDensity_eq_sum_inj]
  have hempty : Finset.univ.filter (fun σ : Fin s → V ↦ Function.Injective σ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro σ _ hinj
    have := Fintype.card_le_of_injective σ hinj
    rw [Fintype.card_fin] at this
    omega
  rw [hempty, Finset.sum_empty]

lemma cliqueDensity_mono_eWeight {R₁ R₂ : WeightedGraph V}
    (he : ∀ u v, R₁.eWeight u v ≤ R₂.eWeight u v) (hv : R₁.vWeight = R₂.vWeight) (s : ℕ) :
    R₁.cliqueDensity s ≤ R₂.cliqueDensity s := by
  rw [cliqueDensity_def, cliqueDensity_def, hv]
  refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun _ _ ↦ R₂.vWeight_nonneg _)
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ R₁.eWeight_nonneg _ _)
    fun _ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ R₁.eWeight_nonneg _ _) fun _ _ ↦ he _ _

/-- A weighted $t$-clique $(S_1, S_2) \in \mathcal{K}_t$ in $R$: nonempty sets $S_2 \subseteq S_1$
with $|S_1| + |S_2| = t$ such that $S_1$ is a clique in $R_{>0}$ and $S_2$ is a clique in
$R_{>1/2}$. -/
def IsWeightedClique (R : WeightedGraph V) (t : ℕ) (S₁ S₂ : Finset V) : Prop :=
  S₂ ⊆ S₁ ∧ 1 ≤ S₁.card ∧ 1 ≤ S₂.card ∧ S₁.card + S₂.card = t ∧
    (R.thresholdGraph 0).IsClique (S₁ : Set V) ∧ (R.thresholdGraph (1 / 2)).IsClique (S₂ : Set V)

lemma isWeightedClique_iff (R : WeightedGraph V) (t : ℕ) (S₁ S₂ : Finset V) :
    R.IsWeightedClique t S₁ S₂ ↔ S₂ ⊆ S₁ ∧ 1 ≤ S₁.card ∧ 1 ≤ S₂.card ∧ S₁.card + S₂.card = t ∧
      (R.thresholdGraph 0).IsClique (S₁ : Set V) ∧
      (R.thresholdGraph (1 / 2)).IsClique (S₂ : Set V) := Iff.rfl

/-- A weighted graph $R$ is $\mathcal{K}_t$-free if it contains no weighted $t$-clique. -/
def IsWeightedCliqueFree (R : WeightedGraph V) (t : ℕ) : Prop :=
  ∀ S₁ S₂ : Finset V, ¬ R.IsWeightedClique t S₁ S₂

lemma isWeightedCliqueFree_iff (R : WeightedGraph V) (t : ℕ) :
    R.IsWeightedCliqueFree t ↔ ∀ S₁ S₂ : Finset V, ¬ R.IsWeightedClique t S₁ S₂ := Iff.rfl

private lemma isWeightedCliqueFree_of_reindex {V' W' : Type*} [Fintype V'] [Fintype W']
    (e : V' ≃ W') (R : WeightedGraph V') (t : ℕ)
    (hfree : (R.reindex e).IsWeightedCliqueFree t) : R.IsWeightedCliqueFree t := by
  have hcl : ∀ {α : ℝ} {S : Finset V'}, (R.thresholdGraph α).IsClique (S : Set V') →
      ((R.reindex e).thresholdGraph α).IsClique (S.map e.toEmbedding : Set W') := by
    intro α S hS u hu v hv huv
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, hb, rfl⟩
    rw [thresholdGraph_reindex_adj]
    simpa using hS ha hb (fun h ↦ huv (congrArg e h))
  intro S₁ S₂ hwc
  exact hfree (S₁.map e.toEmbedding) (S₂.map e.toEmbedding)
    ⟨Finset.map_subset_map.mpr hwc.1, by simpa using hwc.2.1, by simpa using hwc.2.2.1,
      by simpa using hwc.2.2.2.1, hcl hwc.2.2.2.2.1, hcl hwc.2.2.2.2.2⟩

lemma isWeightedCliqueFree_reindex (e : V ≃ W) (R : WeightedGraph V) (t : ℕ) :
    (R.reindex e).IsWeightedCliqueFree t ↔ R.IsWeightedCliqueFree t :=
  ⟨isWeightedCliqueFree_of_reindex e R t, fun hR ↦
    isWeightedCliqueFree_of_reindex e.symm (R.reindex e) t
      ((show (R.reindex e).reindex e.symm = R by ext v <;> simp).symm ▸ hR)⟩

/-- For $t \ge 2$, $\mathcal{K}_t$-freeness is equivalent to $|S_1| + |S_2| < t$ for every
nested pair of cliques $S_2 \subseteq S_1$ with $S_2$ nonempty in $(R_{>0}, R_{>1/2})$. -/
theorem isWeightedCliqueFree_iff_card_add_card_lt (R : WeightedGraph V) {t : ℕ} (ht : 2 ≤ t) :
    R.IsWeightedCliqueFree t ↔
      ∀ S₁ S₂ : Finset V, S₂ ⊆ S₁ → 1 ≤ S₂.card →
        (R.thresholdGraph 0).IsClique (S₁ : Set V) →
        (R.thresholdGraph (1 / 2)).IsClique (S₂ : Set V) → S₁.card + S₂.card < t := by
  classical
  refine ⟨fun hfree S₁ S₂ hsub hS₂ hcl₁ hcl₂ ↦ ?_,
    fun hlt S₁ S₂ hwc ↦ (hlt S₁ S₂ hwc.1 hwc.2.2.1 hwc.2.2.2.2.1 hwc.2.2.2.2.2).ne hwc.2.2.2.1⟩
  by_contra hge; push Not at hge
  by_cases hcase : t ≤ S₁.card + 1
  · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hS₂)
    have hv₀₁ : v₀ ∈ S₁ := hsub hv₀
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq
      (show t - 2 ≤ (S₁.erase v₀).card by rw [Finset.card_erase_of_mem hv₀₁]; omega)
    have hv₀A : v₀ ∉ A := fun h ↦ (Finset.notMem_erase v₀ S₁) (hAsub h)
    refine hfree (insert v₀ A) {v₀}
      ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v₀ A),
        by rw [Finset.card_insert_of_notMem hv₀A, hAcard]; omega, by simp,
        by rw [Finset.card_insert_of_notMem hv₀A, hAcard, Finset.card_singleton]; omega,
        hcl₁.subset (Finset.coe_subset.mpr
          (Finset.insert_subset_iff.mpr ⟨hv₀₁, hAsub.trans (Finset.erase_subset v₀ S₁)⟩)), by simp⟩
  · obtain ⟨S₂', hS₂'sub, hS₂'card⟩ :=
      Finset.exists_subset_card_eq (show t - S₁.card ≤ S₂.card by omega)
    refine hfree S₁ S₂' ⟨hS₂'sub.trans hsub, le_trans hS₂ (Finset.card_le_card hsub), by omega,
      by omega, hcl₁, hcl₂.subset (Finset.coe_subset.mpr hS₂'sub)⟩

/-- If $|V| + \omega(R_{>1/2}) < t$, then $R$ is $\mathcal{K}_t$-free. -/
theorem isWeightedCliqueFree_of_card_add_cliqueNum_lt (R : WeightedGraph V) {t : ℕ}
    (h : Fintype.card V + (R.thresholdGraph (1 / 2)).cliqueNum < t) :
    R.IsWeightedCliqueFree t := by
  intro S₁ S₂ hwc
  have h1 := Finset.card_le_univ S₁
  have h2 := hwc.2.2.2.2.2.card_le_cliqueNum
  have hsum := hwc.2.2.2.1
  omega

/-- Round positive edge weights in $(0, 1/2]$ up to $1/2$ and edge weights in $(1/2, 1]$ up to
$1$, keeping vertex weights unchanged. -/
noncomputable def roundHalf (R : WeightedGraph V) : WeightedGraph V where
  vWeight := R.vWeight
  eWeight u v := if R.eWeight u v = 0 then 0 else if R.eWeight u v ≤ 1 / 2 then 1 / 2 else 1
  vWeight_nonneg := R.vWeight_nonneg
  sum_vWeight := R.sum_vWeight
  eWeight_nonneg _ _ := by split_ifs <;> norm_num
  eWeight_le_one _ _ := by split_ifs <;> norm_num
  eWeight_symm u v := by simp [R.eWeight_symm u v]
  eWeight_self v := by simp [R.eWeight_self v]

@[simp]
lemma roundHalf_vWeight (R : WeightedGraph V) (v : V) : (R.roundHalf).vWeight v = R.vWeight v := rfl

lemma roundHalf_eWeight (R : WeightedGraph V) (u v : V) :
    (R.roundHalf).eWeight u v =
      if R.eWeight u v = 0 then 0 else if R.eWeight u v ≤ 1 / 2 then 1 / 2 else 1 := rfl

lemma eWeight_le_roundHalf (R : WeightedGraph V) (u v : V) :
    R.eWeight u v ≤ (R.roundHalf).eWeight u v := by
  rw [roundHalf_eWeight]; split_ifs with h0 h1
  · linarith
  · exact h1
  · exact R.eWeight_le_one u v

lemma thresholdGraph_roundHalf_zero (R : WeightedGraph V) :
    (R.roundHalf).thresholdGraph 0 = R.thresholdGraph 0 := by
  ext u v; simp only [thresholdGraph_adj, roundHalf_eWeight]
  refine and_congr_right fun _ ↦ ?_
  have hnn := R.eWeight_nonneg u v
  split_ifs with h0 h1
  · simp [h0]
  · exact iff_of_true (by norm_num) (lt_of_le_of_ne hnn (Ne.symm h0))
  · exact iff_of_true (by norm_num) (lt_of_le_of_ne hnn (Ne.symm h0))

lemma thresholdGraph_roundHalf_half (R : WeightedGraph V) :
    (R.roundHalf).thresholdGraph (1 / 2) = R.thresholdGraph (1 / 2) := by
  ext u v; simp only [thresholdGraph_adj, roundHalf_eWeight]
  refine and_congr_right fun _ ↦ ?_
  split_ifs with h0 h1
  · simp [h0]
  · exact iff_of_false (by norm_num) (not_lt.mpr h1)
  · exact iff_of_true (by norm_num) (lt_of_not_ge h1)

/-- Rounding positive edge weights up to $\{1/2, 1\}$ preserves $\mathcal{K}_t$-freeness. -/
theorem isWeightedCliqueFree_round_half (R : WeightedGraph V) (t : ℕ) :
    (R.roundHalf).IsWeightedCliqueFree t ↔ R.IsWeightedCliqueFree t := by
  simp only [IsWeightedCliqueFree, IsWeightedClique, thresholdGraph_roundHalf_zero,
    thresholdGraph_roundHalf_half]

lemma cliqueDensity_le_roundHalf (R : WeightedGraph V) (s : ℕ) :
    R.cliqueDensity s ≤ (R.roundHalf).cliqueDensity s :=
  cliqueDensity_mono_eWeight R.eWeight_le_roundHalf rfl s

end WeightedGraph

/-- The weighted Turán density $\pi_s(\mathcal{K}_t) = \sup \{ d_{K_s}(R) : R \text{ is }
\mathcal{K}_t\text{-free} \}$. -/
noncomputable def weightedTuranDensity (s t : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (n : ℕ) (R : WeightedGraph (Fin n)),
    R.IsWeightedCliqueFree t ∧ R.cliqueDensity s = d}

lemma weightedTuranDensity_def (s t : ℕ) :
    weightedTuranDensity s t = sSup {d : ℝ | ∃ (n : ℕ) (R : WeightedGraph (Fin n)),
      R.IsWeightedCliqueFree t ∧ R.cliqueDensity s = d} := rfl

lemma weightedTuranDensity_nonneg (s t : ℕ) : 0 ≤ weightedTuranDensity s t :=
  Real.sSup_nonneg fun _ ⟨_, R, _, h⟩ ↦ h ▸ R.cliqueDensity_nonneg s

lemma weightedTuranDensity_le_one (s t : ℕ) : weightedTuranDensity s t ≤ 1 := by
  rw [weightedTuranDensity_def]
  by_cases hne : ({d : ℝ | ∃ (n : ℕ) (R : WeightedGraph (Fin n)),
      R.IsWeightedCliqueFree t ∧ R.cliqueDensity s = d}).Nonempty
  · exact csSup_le hne fun _ ⟨_, R, _, h⟩ ↦ h ▸ R.cliqueDensity_le_one s
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

/-- Any $\mathcal{K}_t$-free weighted graph on an arbitrary finite vertex type has $K_s$-density
at most $\pi_s(\mathcal{K}_t)$. -/
theorem cliqueDensity_le_weightedTuranDensity {V : Type*} [Fintype V]
    (R : WeightedGraph V) {s t : ℕ} (hR : R.IsWeightedCliqueFree t) :
    R.cliqueDensity s ≤ weightedTuranDensity s t := by
  rw [weightedTuranDensity_def]
  refine le_csSup ⟨1, fun _ ⟨_, R', _, h⟩ ↦ h ▸ R'.cliqueDensity_le_one s⟩ ?_
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact ⟨Fintype.card V, R.reindex e, (R.isWeightedCliqueFree_reindex e t).mpr hR,
    R.cliqueDensity_reindex e s⟩

/-- The complete balanced weighted graph $K_r^w$ on $r > 0$ vertices: uniform vertex weights $1/r$
and edge weight $1$ between all distinct vertices. -/
noncomputable def completeBalancedWeightedGraph (r : ℕ) (hr : 0 < r) :
    WeightedGraph (Fin r) where
  vWeight _ := (1 : ℝ) / (r : ℝ)
  eWeight u v := if u = v then 0 else 1
  vWeight_nonneg _ := by positivity
  sum_vWeight := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    field_simp [hr']
  eWeight_nonneg _ _ := by split_ifs <;> norm_num
  eWeight_le_one _ _ := by split_ifs <;> norm_num
  eWeight_symm u v := by by_cases h : u = v <;> simp [h, Ne.symm]
  eWeight_self _ := by simp

@[simp]
lemma completeBalancedWeightedGraph_vWeight (r : ℕ) (hr : 0 < r) (v : Fin r) :
    (completeBalancedWeightedGraph r hr).vWeight v = 1 / (r : ℝ) := rfl

@[simp]
lemma completeBalancedWeightedGraph_eWeight (r : ℕ) (hr : 0 < r) (u v : Fin r) :
    (completeBalancedWeightedGraph r hr).eWeight u v = if u = v then 0 else 1 := rfl

/-- The $K_s$-density of $K_r^w$ equals $(r)_s / r^s$. -/
theorem cliqueDensity_completeBalancedWeightedGraph (r : ℕ) (hr : 0 < r) (s : ℕ) :
    (completeBalancedWeightedGraph r hr).cliqueDensity s =
      (Nat.descFactorial r s : ℝ) / (r : ℝ) ^ s := by
  rw [(completeBalancedWeightedGraph r hr).cliqueDensity_eq_sum_inj s]
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Fin s → Fin r ↦ Function.Injective σ),
      (∏ i : Fin s, (completeBalancedWeightedGraph r hr).vWeight (σ i)) *
        (∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
          (completeBalancedWeightedGraph r hr).eWeight (σ i) (σ j)) = (1 / (r : ℝ)) ^ s := by
    intro σ hσ
    have hedge : ∏ i : Fin s, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
        (completeBalancedWeightedGraph r hr).eWeight (σ i) (σ j) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
        simp [(Finset.mem_filter.mp hσ).2.ne (ne_of_lt (Finset.mem_filter.mp hj).2)]
    rw [hedge, mul_one]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun σ : Fin s → Fin r ↦ Function.Injective σ)).card =
      Nat.descFactorial r s := by
    have hbij : (Finset.univ.filter (fun σ : Fin s → Fin r ↦ Function.Injective σ)).card =
        Fintype.card (Fin s ↪ Fin r) := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun σ hσ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
        (fun f _ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩, rfl⟩)
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hcard, one_div, inv_pow, div_eq_mul_inv]

/-- $K_r^w$ is $\mathcal{K}_{2r+1}$-free. -/
theorem isWeightedCliqueFree_completeBalancedWeightedGraph (r : ℕ) (hr : 0 < r) :
    (completeBalancedWeightedGraph r hr).IsWeightedCliqueFree (2 * r + 1) := by
  intro S₁ S₂ hwc
  have h1 : S₁.card ≤ r := by simpa using Finset.card_le_univ S₁
  have h2 : S₂.card ≤ r := by simpa using Finset.card_le_univ S₂
  have hsum := hwc.2.2.2.1; omega

/-- $K_r^w$ is not $\mathcal{K}_{2r}$-free for $r > 0$. -/
theorem not_isWeightedCliqueFree_completeBalancedWeightedGraph (r : ℕ) (hr : 0 < r) :
    ¬ (completeBalancedWeightedGraph r hr).IsWeightedCliqueFree (2 * r) := by
  intro hfree
  refine hfree Finset.univ Finset.univ
    ⟨Subset.rfl, by simpa using Nat.succ_le_of_lt hr, by simpa using Nat.succ_le_of_lt hr,
      by simp [two_mul], fun _ _ _ _ huv ↦ by simp [WeightedGraph.thresholdGraph_adj, huv],
      fun _ _ _ _ huv ↦ ?_⟩
  simp only [WeightedGraph.thresholdGraph_adj, completeBalancedWeightedGraph_eWeight, huv,
    ne_eq, not_false_eq_true, true_and, ↓reduceIte]; norm_num

/-! ### 3. $(b,a)$-Partitions and the Balogh–Liu–Sharifzadeh Conjecture -/

namespace WeightedGraph

section PartSizePredicates

variable {V : Type*}

/-- Property (A3): any two parts of the partition differ in cardinality by at most $1$. -/
def SatisfiesA3 {a : ℕ} (B : Fin a → Finset V) : Prop :=
  ∀ i j : Fin a, (B i).card ≤ (B j).card + 1

lemma satisfiesA3_iff {a : ℕ} (B : Fin a → Finset V) :
    SatisfiesA3 B ↔ ∀ i j : Fin a, (B i).card ≤ (B j).card + 1 := Iff.rfl

/-- Property (A5): either $a = 1$ and $|B_1| = s$, or $a \ge 2$ and every part has size at most
$s - 1$. -/
def SatisfiesA5 {a : ℕ} (B : Fin a → Finset V) (s : ℕ) : Prop :=
  (a = 1 ∧ ∀ i : Fin a, (B i).card = s) ∨ (2 ≤ a ∧ ∀ i : Fin a, (B i).card ≤ s - 1)

lemma satisfiesA5_iff {a : ℕ} (B : Fin a → Finset V) (s : ℕ) :
    SatisfiesA5 B s ↔
      (a = 1 ∧ ∀ i : Fin a, (B i).card = s) ∨ (2 ≤ a ∧ ∀ i : Fin a, (B i).card ≤ s - 1) := Iff.rfl

end PartSizePredicates

section BlockPartitions

variable {V : Type*} [Fintype V]

/-- Property (A1): all edges between distinct vertices have weight $1/2$ or $1$. -/
def SatisfiesA1 (R : WeightedGraph V) : Prop :=
  ∀ u v : V, u ≠ v → R.eWeight u v = 1 / 2 ∨ R.eWeight u v = 1

lemma satisfiesA1_iff (R : WeightedGraph V) :
    R.SatisfiesA1 ↔ ∀ u v : V, u ≠ v → R.eWeight u v = 1 / 2 ∨ R.eWeight u v = 1 := Iff.rfl

/-- Block-partition structure of property (A2): $B_1, \dots, B_a$ partition $V$ into nonempty
pairwise-disjoint parts covering $V$ with constant vertex weights within each part, edge weight
$1/2$ inside each part, and edge weight $1$ between distinct parts. -/
def HasBlockPartition (R : WeightedGraph V) (a : ℕ) (B : Fin a → Finset V) : Prop :=
  (∀ i : Fin a, (B i).Nonempty) ∧
  (∀ i j : Fin a, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ v : V, ∃ i : Fin a, v ∈ B i) ∧
  (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, R.vWeight u = R.vWeight v) ∧
  (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, u ≠ v → R.eWeight u v = 1 / 2) ∧
  (∀ i j : Fin a, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, R.eWeight u v = 1)

lemma hasBlockPartition_iff (R : WeightedGraph V) (a : ℕ) (B : Fin a → Finset V) :
    R.HasBlockPartition a B ↔
      (∀ i : Fin a, (B i).Nonempty) ∧ (∀ i j : Fin a, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ v : V, ∃ i : Fin a, v ∈ B i) ∧
      (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, R.vWeight u = R.vWeight v) ∧
      (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, u ≠ v → R.eWeight u v = 1 / 2) ∧
      (∀ i j : Fin a, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, R.eWeight u v = 1) := Iff.rfl

lemma HasBlockPartition.biUnion_eq_univ [DecidableEq V] {R : WeightedGraph V} {a : ℕ}
    {B : Fin a → Finset V} (hB : R.HasBlockPartition a B) :
    Finset.univ.biUnion B = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hB.2.2.1 v

lemma HasBlockPartition.sum_card_eq {R : WeightedGraph V} {a : ℕ} {B : Fin a → Finset V}
    (hB : R.HasBlockPartition a B) : ∑ i : Fin a, (B i).card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hB.2.1 i j hij), hB.biUnion_eq_univ,
    Finset.card_univ]

/-- Property (A4): larger parts carry smaller or equal vertex weights. -/
def SatisfiesA4 (R : WeightedGraph V) {a : ℕ} (B : Fin a → Finset V) : Prop :=
  ∀ i j : Fin a, (B j).card ≤ (B i).card → ∀ u ∈ B i, ∀ v ∈ B j, R.vWeight u ≤ R.vWeight v

lemma satisfiesA4_iff (R : WeightedGraph V) {a : ℕ} (B : Fin a → Finset V) :
    R.SatisfiesA4 B ↔ ∀ i j : Fin a, (B j).card ≤ (B i).card →
      ∀ u ∈ B i, ∀ v ∈ B j, R.vWeight u ≤ R.vWeight v := Iff.rfl

/-- A weighted graph $R$ admits a $(b, a)$-partition (with parameter $s$) if $|V| = b$, $s \le b$,
$1 \le a \le b$, and $R$ satisfies properties (A1)–(A5) with $a$ parts. -/
def AdmitsWeightedPartition (R : WeightedGraph V) (s b a : ℕ) : Prop :=
  Fintype.card V = b ∧ s ≤ b ∧ 1 ≤ a ∧ a ≤ b ∧ R.SatisfiesA1 ∧
    ∃ B : Fin a → Finset V,
      R.HasBlockPartition a B ∧ SatisfiesA3 B ∧ R.SatisfiesA4 B ∧ SatisfiesA5 B s

lemma admitsWeightedPartition_iff (R : WeightedGraph V) (s b a : ℕ) :
    R.AdmitsWeightedPartition s b a ↔ Fintype.card V = b ∧ s ≤ b ∧ 1 ≤ a ∧ a ≤ b ∧ R.SatisfiesA1 ∧
      ∃ B : Fin a → Finset V,
        R.HasBlockPartition a B ∧ SatisfiesA3 B ∧ R.SatisfiesA4 B ∧ SatisfiesA5 B s := Iff.rfl

lemma satisfiesA1_of_hasBlockPartition {R : WeightedGraph V} {a : ℕ} {B : Fin a → Finset V}
    (hB : R.HasBlockPartition a B) : R.SatisfiesA1 := by
  intro u v huv
  rcases hB.2.2.1 u with ⟨i, hui⟩; rcases hB.2.2.1 v with ⟨j, hvj⟩
  by_cases hij : i = j
  · subst hij; exact Or.inl (hB.2.2.2.2.1 i u hui v hvj huv)
  · exact Or.inr (hB.2.2.2.2.2 i j hij u hui v hvj)

/-- Any weighted graph with an $a$-part block partition satisfying $a + |V| < t$ is
$\mathcal{K}_t$-free. -/
theorem isWeightedCliqueFree_of_hasBlockPartition {R : WeightedGraph V} {a t : ℕ}
    {B : Fin a → Finset V} (hB : R.HasBlockPartition a B)
    (ht : a + Fintype.card V < t) : R.IsWeightedCliqueFree t := by
  intro S₁ S₂ hwc
  have hS₁ := Finset.card_le_univ S₁
  have hsum := hwc.2.2.2.1
  have hS₂ : S₂.card ≤ a := by
    choose f hf using fun v : S₂ ↦ hB.2.2.1 v.val
    have hinj : Function.Injective f := fun u v huv ↦ by
      by_contra hne
      have hne' : u.val ≠ v.val := fun h ↦ hne (Subtype.ext h)
      have hgt := (hwc.2.2.2.2.2 u.property v.property hne').2
      have hew := hB.2.2.2.2.1 (f u) u.val (hf u) v.val (huv ▸ hf v) hne'
      linarith
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  omega

/-- Every weighted graph admitting a $(b, a)$-partition with $a + b < t$ is
$\mathcal{K}_t$-free. -/
theorem isWeightedCliqueFree_of_admitsWeightedPartition {R : WeightedGraph V} {s b a t : ℕ}
    (hpart : R.AdmitsWeightedPartition s b a) (ht : a + b < t) :
    R.IsWeightedCliqueFree t := by
  rcases hpart with ⟨hcard, _, _, _, _, B, hB, _, _, _⟩
  exact isWeightedCliqueFree_of_hasBlockPartition hB (by omega)

end BlockPartitions

end WeightedGraph

/-- A sequence of $n$-vertex graphs $(G_n)_{n \ge 0}$ is an asymptotic extremal family for
$\varrho_s(K_t)$ if $G_n$ is eventually $K_t$-free, $\alpha(G_n) / n \to 0$, and its normalized
$K_s$-density converges to $\varrho_s(K_t)$. -/
def IsExtremalFamily (s t : ℕ) (G : (n : ℕ) → SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj] : Prop :=
  (∀ᶠ n in atTop, (G n).CliqueFree t) ∧
  Tendsto (fun n ↦ ((G n).indepNum : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ chooseCliqueDensity (G n) s) atTop (𝓝 (ramseyTuranDensity s t))

lemma isExtremalFamily_iff (s t : ℕ) (G : (n : ℕ) → SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj] :
    IsExtremalFamily s t G ↔ (∀ᶠ n in atTop, (G n).CliqueFree t) ∧
      Tendsto (fun n ↦ ((G n).indepNum : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ chooseCliqueDensity (G n) s) atTop (𝓝 (ramseyTuranDensity s t)) := Iff.rfl

/-- A sequence of $n$-vertex graphs $(G_n)$ admits a $(b, a)$-partition if $1 \le a \le b$ and
there exist $b_1, \dots, b_a \in \{\lfloor b/a \rfloor, \lceil b/a \rceil\}$ summing to $b$ and
vertex partitions $V_1 \cup \dots \cup V_a$ with equipartitions
$V_i = V_i^1 \cup \dots \cup V_i^{b_i}$ such that $d(V_i, V_j) \to 1$ for $i \neq j$,
$d(V_i^j, V_i^j) \to 0$, and $d(V_i^j, V_i^k) \to 1/2$ for $j \neq k$. -/
def AdmitsGraphPartition (G : (n : ℕ) → SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj] (b a : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧
    ∃ (bPart : Fin a → ℕ),
      (∀ i, bPart i = b / a ∨ bPart i = (b + a - 1) / a) ∧ (∑ i, bPart i = b) ∧
      ∃ (Vpart : (n : ℕ) → Fin a → Finset (Fin n))
        (Vsub : (n : ℕ) → (i : Fin a) → Fin (bPart i) → Finset (Fin n)),
        (∀ᶠ n in atTop,
          (∀ i j, i ≠ j → Disjoint (Vpart n i) (Vpart n j)) ∧
          Finset.univ.biUnion (Vpart n) = Finset.univ ∧
          (∀ i, (∀ j k, j ≠ k → Disjoint (Vsub n i j) (Vsub n i k)) ∧
            Finset.univ.biUnion (Vsub n i) = Vpart n i ∧
            ∀ j k, (Vsub n i j).card ≤ (Vsub n i k).card + 1)) ∧
        (∀ i j, i ≠ j →
          Tendsto (fun n ↦ ((G n).edgeDensity (Vpart n i) (Vpart n j) : ℝ)) atTop (𝓝 1)) ∧
        (∀ i j,
          Tendsto (fun n ↦ ((G n).edgeDensity (Vsub n i j) (Vsub n i j) : ℝ)) atTop (𝓝 0)) ∧
        (∀ i j k, j ≠ k →
          Tendsto (fun n ↦ ((G n).edgeDensity (Vsub n i j) (Vsub n i k) : ℝ)) atTop (𝓝 (1 / 2)))

lemma admitsGraphPartition_iff (G : (n : ℕ) → SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj] (b a : ℕ) :
    AdmitsGraphPartition G b a ↔ 1 ≤ a ∧ a ≤ b ∧
      ∃ (bPart : Fin a → ℕ),
        (∀ i, bPart i = b / a ∨ bPart i = (b + a - 1) / a) ∧ (∑ i, bPart i = b) ∧
        ∃ (Vpart : (n : ℕ) → Fin a → Finset (Fin n))
          (Vsub : (n : ℕ) → (i : Fin a) → Fin (bPart i) → Finset (Fin n)),
          (∀ᶠ n in atTop,
            (∀ i j, i ≠ j → Disjoint (Vpart n i) (Vpart n j)) ∧
            Finset.univ.biUnion (Vpart n) = Finset.univ ∧
            (∀ i, (∀ j k, j ≠ k → Disjoint (Vsub n i j) (Vsub n i k)) ∧
              Finset.univ.biUnion (Vsub n i) = Vpart n i ∧
              ∀ j k, (Vsub n i j).card ≤ (Vsub n i k).card + 1)) ∧
          (∀ i j, i ≠ j →
            Tendsto (fun n ↦ ((G n).edgeDensity (Vpart n i) (Vpart n j) : ℝ)) atTop (𝓝 1)) ∧
          (∀ i j,
            Tendsto (fun n ↦ ((G n).edgeDensity (Vsub n i j) (Vsub n i j) : ℝ)) atTop (𝓝 0)) ∧
          (∀ i j k, j ≠ k →
            Tendsto (fun n ↦ ((G n).edgeDensity (Vsub n i j) (Vsub n i k) : ℝ))
              atTop (𝓝 (1 / 2))) := Iff.rfl

/-- The Balogh–Liu–Sharifzadeh conjecture for parameters $(s, t)$: there exists an extremal
family for $\varrho_s(K_t)$ admitting a $(b, t - 1 - b)$-partition with
$b = \max(s, \lfloor t / 2 \rfloor)$. -/
def BLSConjecture (s t : ℕ) : Prop :=
  ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
    IsExtremalFamily s t G ∧ AdmitsGraphPartition G (max s (t / 2)) (t - 1 - max s (t / 2))

lemma blsConjecture_iff (s t : ℕ) :
    BLSConjecture s t ↔ ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
      IsExtremalFamily s t G ∧ AdmitsGraphPartition G (max s (t / 2)) (t - 1 - max s (t / 2)) :=
  Iff.rfl

/-- Case split of `BLSConjecture` for $s \ge 1$ matching clauses (i) $t \le 2s - 1$ and
(ii) $t \ge 2s$. -/
theorem blsConjecture_iff_cases {s t : ℕ} (hs : 1 ≤ s) :
    BLSConjecture s t ↔
      (t ≤ 2 * s - 1 →
        ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
          IsExtremalFamily s t G ∧ AdmitsGraphPartition G s (t - 1 - s)) ∧
      (2 * s ≤ t →
        ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
          IsExtremalFamily s t G ∧ AdmitsGraphPartition G (t / 2) (t - 1 - t / 2)) := by
  by_cases hcase : t ≤ 2 * s - 1
  · have hmax : max s (t / 2) = s := Nat.max_eq_left (by omega)
    have hnot : ¬ 2 * s ≤ t := by omega
    simp only [BLSConjecture, hmax, hcase, true_implies, hnot, false_implies, and_true]
  · have hge : 2 * s ≤ t := by omega
    have hmax : max s (t / 2) = t / 2 := Nat.max_eq_right (by omega)
    simp only [BLSConjecture, hmax, hcase, false_implies, true_and, hge, true_implies]

/-- Weighted-graph form of the Balogh–Liu–Sharifzadeh conjecture: the maximum $K_s$-density
$\pi_s(\mathcal{K}_t)$ is attained by a $\mathcal{K}_t$-free weighted graph on
$b = \max(s, \lfloor t / 2 \rfloor)$ vertices admitting a $(b, t - 1 - b)$-partition. -/
def BLSWeightedConjecture (s t : ℕ) : Prop :=
  ∃ R : WeightedGraph (Fin (max s (t / 2))),
    R.IsWeightedCliqueFree t ∧
    R.AdmitsWeightedPartition s (max s (t / 2)) (t - 1 - max s (t / 2)) ∧
    R.cliqueDensity s = weightedTuranDensity s t

lemma blsWeightedConjecture_iff (s t : ℕ) :
    BLSWeightedConjecture s t ↔ ∃ R : WeightedGraph (Fin (max s (t / 2))),
      R.IsWeightedCliqueFree t ∧
      R.AdmitsWeightedPartition s (max s (t / 2)) (t - 1 - max s (t / 2)) ∧
      R.cliqueDensity s = weightedTuranDensity s t := Iff.rfl

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive witness: $K_2^w$ on `Fin 2` is $\mathcal{K}_5$-free. -/
theorem witness_completeBalanced_fin2_isWeightedCliqueFree_five :
    (completeBalancedWeightedGraph 2 (by norm_num)).IsWeightedCliqueFree 5 :=
  isWeightedCliqueFree_completeBalancedWeightedGraph 2 (by norm_num)

/-- Negative witness: $K_2^w$ on `Fin 2` is not $\mathcal{K}_4$-free. -/
theorem witness_completeBalanced_fin2_not_isWeightedCliqueFree_four :
    ¬ (completeBalancedWeightedGraph 2 (by norm_num)).IsWeightedCliqueFree 4 :=
  not_isWeightedCliqueFree_completeBalancedWeightedGraph 2 (by norm_num)

/-- Exact $K_2$-density witness: $d_{K_2}(K_2^w) = 1/2$. -/
theorem witness_completeBalanced_fin2_cliqueDensity_two :
    (completeBalancedWeightedGraph 2 (by norm_num)).cliqueDensity 2 = 1 / 2 := by
  rw [cliqueDensity_completeBalancedWeightedGraph]; norm_num [Nat.descFactorial]

/-- Exact $K_3$-density witness: $d_{K_3}(K_3^w) = 2/9$. -/
theorem witness_completeBalanced_fin3_cliqueDensity_three :
    (completeBalancedWeightedGraph 3 (by norm_num)).cliqueDensity 3 = 2 / 9 := by
  rw [cliqueDensity_completeBalancedWeightedGraph]; norm_num [Nat.descFactorial]

/-- Positive partition witness: $K_2^w$ admits a $(2, 2)$-partition with parameter $s = 2$. -/
theorem witness_completeBalanced_fin2_admitsWeightedPartition :
    (completeBalancedWeightedGraph 2 (by norm_num)).AdmitsWeightedPartition 2 2 2 := by
  refine ⟨Fintype.card_fin 2, le_rfl, by norm_num, le_rfl,
    fun _ _ huv ↦ Or.inr (by simp [huv]), fun i ↦ {i}, ?_, fun _ _ ↦ by simp,
    fun _ _ _ _ _ _ _ ↦ by simp, Or.inr ⟨le_rfl, fun _ ↦ by simp⟩⟩
  refine ⟨fun i ↦ Finset.singleton_nonempty i,
    fun _ _ hij ↦ Finset.disjoint_singleton.mpr hij, fun v ↦ ⟨v, Finset.mem_singleton_self v⟩,
    fun _ _ hu _ hv ↦ by simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; rfl,
    fun _ _ hu _ hv huv ↦ by
      simp only [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) huv,
    fun _ _ hij _ hu _ hv ↦ by
      simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; simp [hij]⟩

/-- Negative partition witness: $K_2^w$ does not admit a $(2, 1)$-partition, because its distinct
vertices have edge weight $1 \neq 1/2$. -/
theorem witness_completeBalanced_fin2_not_admitsWeightedPartition_one :
    ¬ (completeBalancedWeightedGraph 2 (by norm_num)).AdmitsWeightedPartition 2 2 1 := by
  rintro ⟨_, _, _, _, _, B, hB, _, _, _⟩
  rcases hB.2.2.1 (0 : Fin 2) with ⟨i₀, hi₀⟩
  rcases hB.2.2.1 (1 : Fin 2) with ⟨i₁, hi₁⟩
  have hew := hB.2.2.2.2.1 (0 : Fin 1) (0 : Fin 2) (Subsingleton.elim i₀ 0 ▸ hi₀)
    (1 : Fin 2) (Subsingleton.elim i₁ 0 ▸ hi₁) (by decide)
  simp only [completeBalancedWeightedGraph_eWeight, show (0 : Fin 2) ≠ 1 by decide,
    ↓reduceIte] at hew
  norm_num at hew

/-- Concrete nontrivial witness for `ramseyTuranNumber`: $\mathrm{RT}(3, K_2, K_4, 2) = 3$. -/
theorem witness_ramseyTuranNumber_three : ramseyTuranNumber 3 2 4 2 = 3 := by
  refine le_antisymm ((ramseyTuranNumber_le_choose 3 2 4 2).trans (by decide)) ?_
  have hcf : (⊤ : SimpleGraph (Fin 3)).CliqueFree 4 := SimpleGraph.cliqueFree_of_card_lt (by simp)
  have hind : (⊤ : SimpleGraph (Fin 3)).indepNum < 2 := by
    rw [← SimpleGraph.cliqueNum_compl, compl_top, SimpleGraph.cliqueNum_bot]; norm_num
  exact (show ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 2).card = 3 by decide) ▸
    card_cliqueFinset_le_ramseyTuranNumber (⊤ : SimpleGraph (Fin 3)) hcf hind

/-- Negative concrete witness for `ramseyTuranNumber`: $\mathrm{RT}(3, K_2, K_3, 2) = 0$ because
every $3$-vertex graph with $\alpha(G) < 2$ is complete and contains $K_3$. -/
theorem witness_ramseyTuranNumber_three_zero : ramseyTuranNumber 3 2 3 2 = 0 := by
  rw [ramseyTuranNumber_def]
  have hempty : {m : ℕ | ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ G.indepNum < 2 ∧ (G.cliqueFinset 2).card = m} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨G, _, hcf, hind, _⟩
    have htop : G = ⊤ := by
      ext u v; simp only [SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
      by_contra hnadj
      have hind2 : G.IsIndepSet ({u, v} : Finset (Fin 3)) := by
        rw [Finset.coe_pair, ← SimpleGraph.isClique_compl, SimpleGraph.isClique_pair]
        exact fun h ↦ ⟨h, hnadj⟩
      have hle := hind2.card_le_indepNum; rw [Finset.card_pair huv] at hle; omega
    subst htop
    exact hcf Finset.univ ⟨SimpleGraph.IsClique.top _, by simp⟩
  rw [hempty, csSup_empty, Nat.bot_eq_zero]

end Witnesses

end RamseyTuran

end Papers.arxiv_2403_12919
