module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiang Zhou, "A combinatorial problem related to the classical probability", arXiv:2405.02577v1,
https://arxiv.org/abs/2405.02577v1 (Discrete Mathematics, 2024; DOI: 10.1016/j.disc.2024.114067).
Original paper copyright (c) 2024 Jiang Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.IndexedDesign
public import PaperLib.Combinatorics.Configuration.MOLS
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2405_02577.HadamardBound

/-!
# Combinatorial `2`-Designs, Power Set Graphs, Generalized Johnson Graphs, and Conjectures

This module formalizes the design-theoretic lower bounds and graph-theoretic reformulations for
classical pairwise independent event families:

1. **Lower bounds from `2`-designs and projective planes**: any incomplete `2`-`(v, k, l)`-design
   (`k < v`) with `l * (v - 1)^2 / (k - 1)^2 = n` (`0 < n`) yields `g(n) ≥ v + 1` (together with a
   complete-design counterexample showing sharpness of `k < v`), and projective planes of order `q`
   yield `q^2 + q + 2 ≤ g(q^2 + 2q + 1) ≤ q^2 + 2q + 1`.
2. **Power set graph and generalized Johnson graph embeddings**: the power set graph
   `SimpleGraph.powerSetGraph n`, the equality `ω(G(Ω)) = f(n)`, containment of `∅` and `univ` in
   every maximum clique, the induced subgraph embedding of `J(n, r, s)` when `n * s = r^2` and
   `n > r > s > 0`, the lower bound `f(n) ≥ ω(n, r, s) + 2`, and the Hadamard evaluation
   `ω(n, n / 2, n / 4) = n - 1` for `4 ∣ n` (along with the `n ∈ {1, 2}` counterexample for
   `4 ∤ n`).
3. **Conjectural Hadamard characterization**: `Matrix.HadamardConjecture` implies `g(n) = n` for
   all `n > 0` divisible by `4`, with unconditional equality `g(2 ^ k) = 2 ^ k`.

## Main declarations

- `ProbabilityTheory.maxIntersectingIndepCount_ge_add_one_of_blockIncidenceIsBIBD`,
  `ProbabilityTheory.maxIntersectingIndepCount_ge_add_one_of_isBIBD`,
  `ProbabilityTheory.exists_isBIBD_complete_counterexample`: `2`-design lower bound `g(n) ≥ v + 1`
  under `k < v` and `v = k = 2` counterexample showing `k < v` is essential.
- `ProbabilityTheory.maxIntersectingIndepCount_projectiveDesign_bounds`,
  `ProbabilityTheory.maxIntersectingIndepCount_existsFiniteProjectivePlane_bounds`,
  `ProbabilityTheory.maxIntersectingIndepCount_prime_pow_projective_bounds`: projective-plane
  sandwich bounds `q^2 + q + 2 ≤ g(q^2 + 2q + 1) ≤ q^2 + 2q + 1`.
- `SimpleGraph.powerSetGraph`, `SimpleGraph.powerSetGraph_def`, `SimpleGraph.powerSetGraph_adj`,
  `SimpleGraph.isClique_powerSetGraph_iff`, `SimpleGraph.cliqueNum_powerSetGraph_eq`,
  `SimpleGraph.empty_mem_of_isMaximumClique_powerSetGraph`,
  `SimpleGraph.univ_mem_of_isMaximumClique_powerSetGraph`: power set graph `G(Ω)` and its maximum
  cliques.
- `SimpleGraph.generalizedJohnsonGraphEmbedPowerSetGraph`,
  `SimpleGraph.generalizedJohnsonGraphEmbedPowerSetGraph_apply`,
  `SimpleGraph.maxPairwiseIndepCount_ge_cliqueNum_generalizedJohnsonGraph_add_two`,
  `SimpleGraph.cliqueNum_generalizedJohnsonGraph_of_isHadamard`,
  `SimpleGraph.not_four_dvd_hadamardOne_and_hadamardTwo`,
  `SimpleGraph.cliqueNum_generalizedJohnsonGraph_ne_hadamardOne_and_hadamardTwo`:
  generalized Johnson induced embedding, lower bound `f(n) ≥ ω(n, r, s) + 2`, and Hadamard order
  evaluation `ω(n, n / 2, n / 4) = n - 1` for `4 ∣ n`.
- `ProbabilityTheory.maxIntersectingIndepCount_eq_of_four_dvd_of_hadamardConjecture`,
  `ProbabilityTheory.maxIntersectingIndepCount_pow_two`: conditional equality from
  `Matrix.HadamardConjecture` and unconditional `2 ^ k` family.
-/

@[expose] public section

open Finset
open SimpleGraph

namespace Papers.arxiv_2405_02577

namespace ProbabilityTheory

section DesignLowerBounds

/-- Lower bound from an indexed incomplete `(v, k, l)`-BIBD: if `k < v`, `0 < n`, and
`l * (v - 1)^2 / (k - 1)^2 = n`, then `v + 1 ≤ g(n)`. -/
theorem maxIntersectingIndepCount_ge_add_one_of_blockIncidenceIsBIBD {V B : Type*}
    [Fintype V] [Fintype B] {blocks : B → Finset V} {v k l n : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hkv : k < v) (hn : 0 < n)
    (hparam : ((l : ℚ) * ((v : ℚ) - 1) ^ 2) / (((k : ℚ) - 1) ^ 2) = n) :
    v + 1 ≤ maxIntersectingIndepCount n := by
  classical
  have hl_pos : 0 < l := hB.pos
  have hv2 : 2 ≤ v := by
    by_contra hlt
    have hv1 : v ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv1 with rfl | rfl
    · omega
    · simp only [Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div] at hparam
      have hnpos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
      linarith
  have hk2 : 2 ≤ k := (hB.le_of_isTDesign (by omega : 2 ≤ v)).1
  let r : ℕ := (v - 1) * l / (k - 1)
  have hdvd : (k - 1) ∣ (v - 1) * l := hB.sub_one_dvd_mul (by omega : 1 ≤ v)
  have hr_mul : r * (k - 1) = (v - 1) * l := by
    dsimp only [r]
    exact Nat.div_mul_cancel hdvd
  have hl_lt_r : l < r := by
    have hmul : l * (k - 1) < r * (k - 1) := by
      rw [hr_mul, mul_comm (v - 1) l]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hl_pos
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hr_sq : r ^ 2 = l * n := by
    have hk1_ne : (k : ℚ) - 1 ≠ 0 := by
      have hk_q : (2 : ℚ) ≤ k := by exact_mod_cast hk2
      linarith
    have hmul_q : (r : ℚ) * ((k : ℚ) - 1) = ((v : ℚ) - 1) * l := by
      have hcast := congrArg (Nat.cast (R := ℚ)) hr_mul
      push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ v)] at hcast
      exact hcast
    have hr_q : (r : ℚ) = ((v : ℚ) - 1) * l / ((k : ℚ) - 1) := (eq_div_iff hk1_ne).mpr hmul_q
    have hsq_q : (r : ℚ) ^ 2 = (l : ℚ) * n := by
      rw [hr_q, ← hparam]
      field_simp [hk1_ne]
    exact_mod_cast hsq_q
  have hr_lt_n : r < n := by
    have hmul : l * r < l * n := by
      rw [← hr_sq, sq]
      exact Nat.mul_lt_mul_of_pos_right hl_lt_r (by omega)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hbk_eq_vr : Fintype.card B * k = v * r := by
    have htot := hB.card_blocks_mul_mul_sub_one_eq hk2
    have hmul : Fintype.card B * k * (k - 1) = v * r * (k - 1) := by
      calc
        Fintype.card B * k * (k - 1) = Fintype.card B * (k * (k - 1)) := by ring
        _ = v * (v - 1) * l := htot
        _ = v * ((v - 1) * l) := by ring
        _ = v * (r * (k - 1)) := by rw [hr_mul]
        _ = v * r * (k - 1) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) hmul
  have hB_le_n : Fintype.card B ≤ n := by
    have hmul_ineq : v * (l * Fintype.card B) ≤ v * (l * n) := by
      have hkr : Fintype.card B * k * r = Fintype.card B * (r + (v - 1) * l) := by
        have hk_eq : k = 1 + (k - 1) := by omega
        calc
          Fintype.card B * k * r = Fintype.card B * (r * k) := by ring
          _ = Fintype.card B * (r * (1 + (k - 1))) := by nth_rw 1 [hk_eq]
          _ = Fintype.card B * (r + r * (k - 1)) := by ring
          _ = Fintype.card B * (r + (v - 1) * l) := by rw [hr_mul]
      have hstep : Fintype.card B * (l + (v - 1) * l) ≤ Fintype.card B * (r + (v - 1) * l) :=
        Nat.mul_le_mul_left _ (by omega)
      have hstep2 : v * (l * Fintype.card B) = Fintype.card B * (l + (v - 1) * l) := by
        calc
          v * (l * Fintype.card B) = Fintype.card B * (v * l) := by ring
          _ = Fintype.card B * ((1 + (v - 1)) * l) := by
                rw [show 1 + (v - 1) = v by omega]
          _ = Fintype.card B * (l + (v - 1) * l) := by ring
      calc
        v * (l * Fintype.card B) = Fintype.card B * (l + (v - 1) * l) := hstep2
        _ ≤ Fintype.card B * (r + (v - 1) * l) := hstep
        _ = Fintype.card B * k * r := hkr.symm
        _ = (v * r) * r := by rw [hbk_eq_vr]
        _ = v * r ^ 2 := by ring
        _ = v * (l * n) := by rw [hr_sq]
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hmul_ineq (by omega)) hl_pos
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let emb : B ↪ Fin n :=
    eB.toEmbedding.trans ⟨Fin.castLE hB_le_n, Fin.castLE_injective hB_le_n⟩
  let A : V → Finset (Fin n) := fun p ↦ (BlockIncidence.pointPencil blocks p).map emb
  have hA_card : ∀ p : V, #(A p) = r := fun p ↦ by
    dsimp only [A]
    rw [Finset.card_map, hB.card_pointPencil_eq hk2 p]
  have hA_inter : ∀ {p₁ p₂ : V}, p₁ ≠ p₂ → #(A p₁ ∩ A p₂) = l := fun {p₁ p₂} hne ↦ by
    dsimp only [A]
    rw [← Finset.map_inter, Finset.card_map]
    have hfilt : BlockIncidence.pointPencil blocks p₁ ∩ BlockIncidence.pointPencil blocks p₂ =
        Finset.univ.filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b := by
      ext b
      simp only [Finset.mem_inter, BlockIncidence.mem_pointPencil, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [hfilt, hB.card_filter_pair_eq hne]
  have hA_inj : Function.Injective A := by
    intro p₁ p₂ heq
    by_contra hne
    have hc := hA_inter hne
    rw [heq, Finset.inter_self, hA_card p₂] at hc
    omega
  have hA_ne_univ : ∀ p : V, A p ≠ Finset.univ := fun p heq ↦ by
    have hc := hA_card p
    rw [heq, Finset.card_univ, Fintype.card_fin] at hc
    omega
  let ℱ₀ : Finset (Finset (Fin n)) := insert Finset.univ (Finset.univ.image A)
  have hℱ₀_card : #ℱ₀ = v + 1 := by
    have huniv_notMem : Finset.univ ∉ (Finset.univ : Finset V).image A := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, -, hp⟩
      exact hA_ne_univ p hp
    dsimp only [ℱ₀]
    rw [Finset.card_insert_of_notMem huniv_notMem,
      Finset.card_image_of_injective _ hA_inj, Finset.card_univ, hB.card_points]
  have hinter : (ℱ₀ : Set (Finset (Fin n))).Intersecting := by
    rw [intersecting_iff_nonempty_inter]
    intro X hX Y hY
    simp only [ℱ₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
    rcases hX with rfl | ⟨p₁, rfl⟩ <;> rcases hY with rfl | ⟨p₂, rfl⟩
    · exact ⟨⟨0, hn⟩, by simp⟩
    · exact Finset.card_pos.mp (by rw [Finset.univ_inter, hA_card]; omega)
    · exact Finset.card_pos.mp (by rw [Finset.inter_univ, hA_card]; omega)
    · rcases eq_or_ne p₁ p₂ with rfl | hne
      · exact Finset.card_pos.mp (by rw [Finset.inter_self, hA_card]; omega)
      · exact Finset.card_pos.mp (by rw [hA_inter hne]; exact hl_pos)
  have hindep : IsPairwiseIndepEvents n ℱ₀ := by
    rw [isPairwiseIndepEvents_iff]
    intro X hX Y hY hne
    simp only [ℱ₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
    rcases hX with rfl | ⟨p₁, rfl⟩ <;> rcases hY with rfl | ⟨p₂, rfl⟩
    · exact absurd rfl hne
    · simp [Fintype.card_fin]
    · simp [Fintype.card_fin, mul_comm]
    · have hp : p₁ ≠ p₂ := fun h ↦ hne (congrArg A h)
      rw [hA_inter hp, hA_card p₁, hA_card p₂, ← sq, hr_sq, mul_comm]
  have hle := card_le_maxIntersectingIndepCount ⟨hinter, hindep⟩
  rwa [hℱ₀_card] at hle

/-- Lower bound from a set-system `2`-`(v, k, l)`-design: if `k < v`, `0 < n`, and
`l * (v - 1)^2 / (k - 1)^2 = n`, then `v + 1 ≤ g(n)`. -/
theorem maxIntersectingIndepCount_ge_add_one_of_isBIBD {V : Type*} [Fintype V] {v k l n : ℕ}
    {B : Finset (Finset V)} (hB : B.IsBIBD v k l) (hkv : k < v) (hn : 0 < n)
    (hparam : ((l : ℚ) * ((v : ℚ) - 1) ^ 2) / (((k : ℚ) - 1) ^ 2) = n) :
    v + 1 ≤ maxIntersectingIndepCount n :=
  maxIntersectingIndepCount_ge_add_one_of_blockIncidenceIsBIBD
    (Finset.isBIBD_iff_blockIncidence.mp hB) hkv hn hparam

/-- Counterexample showing that `k < v` (incomplete blocks) cannot be omitted from the `2`-design
lower bound: the complete `2`-`(2, 2, 1)`-design on `Fin 2` gives `1 * (2 - 1)^2 / (2 - 1)^2 = 1`,
yet `g(1) = 1 < 2 + 1`. -/
theorem exists_isBIBD_complete_counterexample :
    ∃ (V : Type) (_ : Fintype V) (B : Finset (Finset V)),
      B.IsBIBD 2 2 1 ∧
        ((1 : ℚ) * ((2 : ℚ) - 1) ^ 2) / (((2 : ℚ) - 1) ^ 2) = (1 : ℕ) ∧
        maxIntersectingIndepCount 1 < 2 + 1 := by
  refine ⟨Fin 2, inferInstance, (Finset.univ : Finset (Fin 2)).powersetCard 2, ?_, ?_, ?_⟩
  · simpa using Finset.isBIBD_powersetCard_univ (V := Fin 2) (k := 2) (by decide) (by decide)
  · norm_num
  · have hle : maxIntersectingIndepCount 1 ≤ 1 := maxIntersectingIndepCount_le Nat.one_pos
    omega

/-- Projective-plane design bounds: any symmetric `2`-`(q^2 + q + 1, q + 1, 1)`-design (`0 < q`)
yields `q^2 + q + 2 ≤ g(q^2 + 2q + 1) ≤ q^2 + 2q + 1`. -/
theorem maxIntersectingIndepCount_projectiveDesign_bounds {V : Type*} [Fintype V] {q : ℕ}
    (hq : 0 < q) {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD (q ^ 2 + q + 1) (q + 1) 1) :
    q ^ 2 + q + 2 ≤ maxIntersectingIndepCount (q ^ 2 + 2 * q + 1) ∧
      maxIntersectingIndepCount (q ^ 2 + 2 * q + 1) ≤ q ^ 2 + 2 * q + 1 := by
  have hn : 0 < q ^ 2 + 2 * q + 1 := by positivity
  have hkv : q + 1 < q ^ 2 + q + 1 := by nlinarith
  have hparam :
      ((1 : ℚ) * (((q ^ 2 + q + 1 : ℕ) : ℚ) - 1) ^ 2) / ((((q + 1 : ℕ) : ℚ) - 1) ^ 2) =
        ((q ^ 2 + 2 * q + 1 : ℕ) : ℚ) := by
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    push_cast
    field_simp [hq_ne]
    ring
  have hlb := maxIntersectingIndepCount_ge_add_one_of_isBIBD hB.isBIBD hkv hn hparam
  have hub := maxIntersectingIndepCount_le hn
  exact ⟨by omega, hub⟩

/-- Projective-plane sandwich bounds: whenever there exists a finite projective plane of order `q`,
`q^2 + q + 2 ≤ g(q^2 + 2q + 1) ≤ q^2 + 2q + 1`. -/
theorem maxIntersectingIndepCount_existsFiniteProjectivePlane_bounds {q : ℕ}
    (hplane : Configuration.ExistsFiniteProjectivePlane q) :
    q ^ 2 + q + 2 ≤ maxIntersectingIndepCount (q ^ 2 + 2 * q + 1) ∧
      maxIntersectingIndepCount (q ^ 2 + 2 * q + 1) ≤ q ^ 2 + 2 * q + 1 := by
  classical
  have hq2 : 2 ≤ q := by
    by_contra hlt
    exact Configuration.not_existsFiniteProjectivePlane_of_lt_two (by omega) hplane
  rcases hplane with ⟨P, L, _, _, _, _, rfl⟩
  cases nonempty_fintype P
  cases nonempty_fintype L
  let blocks : L → Finset P := fun l ↦ Finset.univ.filter (· ∈ l)
  have hB : BlockIncidence.IsBIBD blocks
      (Configuration.ProjectivePlane.order P L ^ 2 + Configuration.ProjectivePlane.order P L + 1)
      (Configuration.ProjectivePlane.order P L + 1) 1 := by
    rw [BlockIncidence.isBIBD_iff]
    refine ⟨Configuration.ProjectivePlane.card_points P L, Nat.one_pos, fun l ↦ ?_, fun T hT ↦ ?_⟩
    · have hpc := Configuration.ProjectivePlane.pointCount_eq P l
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hpc
      simpa [blocks] using hpc
    · obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
      have huniq :
          ∃! l : L, {p₁, p₂} ⊆ blocks l := by
        obtain ⟨l, hl, hu⟩ := Configuration.HasLines.existsUnique_line P L p₁ p₂ hne
        refine ⟨l, ?_, fun l' hl' ↦ ?_⟩
        · simpa [blocks, Finset.insert_subset_iff, Finset.singleton_subset_iff] using hl
        · have hl'' : p₁ ∈ l' ∧ p₂ ∈ l' := by
            simpa [blocks, Finset.insert_subset_iff, Finset.singleton_subset_iff] using hl'
          exact hu l' hl''
      obtain ⟨l, hl, hu⟩ := huniq
      have hfilt :
          (Finset.univ : Finset L).filter (fun b ↦ {p₁, p₂} ⊆ blocks b) = {l} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hb ↦ hu b hb, fun hb ↦ hb ▸ hl⟩
      rw [hfilt, Finset.card_singleton]
  have hn : 0 < Configuration.ProjectivePlane.order P L ^ 2 +
      2 * Configuration.ProjectivePlane.order P L + 1 := by positivity
  have hkv : Configuration.ProjectivePlane.order P L + 1 <
      Configuration.ProjectivePlane.order P L ^ 2 +
        Configuration.ProjectivePlane.order P L + 1 := by nlinarith
  have hparam :
      ((1 : ℚ) * (((Configuration.ProjectivePlane.order P L ^ 2 +
        Configuration.ProjectivePlane.order P L + 1 : ℕ) : ℚ) - 1) ^ 2) /
          ((((Configuration.ProjectivePlane.order P L + 1 : ℕ) : ℚ) - 1) ^ 2) =
        ((Configuration.ProjectivePlane.order P L ^ 2 +
          2 * Configuration.ProjectivePlane.order P L + 1 : ℕ) : ℚ) := by
    have hq_ne : (Configuration.ProjectivePlane.order P L : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hq_ne]
    ring
  have hlb := maxIntersectingIndepCount_ge_add_one_of_blockIncidenceIsBIBD hB hkv hn hparam
  have hub := maxIntersectingIndepCount_le hn
  exact ⟨by omega, hub⟩

/-- Finite-field projective-plane bounds: for any prime power `q = p ^ k` (`p` prime, `k ≠ 0`),
`q^2 + q + 2 ≤ g(q^2 + 2q + 1) ≤ q^2 + 2q + 1`. -/
theorem maxIntersectingIndepCount_prime_pow_projective_bounds {p k : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) :
    let q := p ^ k
    q ^ 2 + q + 2 ≤ maxIntersectingIndepCount (q ^ 2 + 2 * q + 1) ∧
      maxIntersectingIndepCount (q ^ 2 + 2 * q + 1) ≤ q ^ 2 + 2 * q + 1 :=
  maxIntersectingIndepCount_existsFiniteProjectivePlane_bounds
    (Configuration.existsFiniteProjectivePlane_of_prime_pow hp hk)

end DesignLowerBounds

end ProbabilityTheory

namespace SimpleGraph

section PowerSetAndGeneralizedJohnson

/-- The *power set graph* `G(Ω)` on `Finset (Fin n)`, where distinct subsets `A ≠ B` are adjacent
iff `n * #(A ∩ B) = #A * #B`. -/
def powerSetGraph (n : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj A B := A ≠ B ∧ n * #(A ∩ B) = #A * #B
  symm.symm A B h := ⟨h.1.symm, by rw [Finset.inter_comm, mul_comm (#B) (#A)]; exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.powerSetGraph` adjacency. -/
theorem powerSetGraph_def (n : ℕ) :
    (powerSetGraph n).Adj = fun A B ↦ A ≠ B ∧ n * #(A ∩ B) = #A * #B := rfl

/-- Adjacency characterization for `SimpleGraph.powerSetGraph`. -/
@[simp, grind =]
theorem powerSetGraph_adj (n : ℕ) (A B : Finset (Fin n)) :
    (powerSetGraph n).Adj A B ↔ A ≠ B ∧ n * #(A ∩ B) = #A * #B := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.powerSetGraph`. -/
instance instDecidableRelPowerSetGraphAdj (n : ℕ) :
    DecidableRel (powerSetGraph n).Adj :=
  fun A B ↦ inferInstanceAs (Decidable (A ≠ B ∧ n * #(A ∩ B) = #A * #B))

/-- A finset `ℱ : Finset (Finset (Fin n))` is a clique in `powerSetGraph n` iff it is a family
of pairwise independent events. -/
theorem isClique_powerSetGraph_iff (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    (powerSetGraph n).IsClique ℱ ↔ ProbabilityTheory.IsPairwiseIndepEvents n ℱ := by
  rw [ProbabilityTheory.isPairwiseIndepEvents_iff]
  simp only [IsClique, Set.Pairwise, Finset.mem_coe, powerSetGraph_adj]
  exact ⟨fun h A hA B hB hne ↦ (h hA hB hne).2, fun h A hA B hB hne ↦ ⟨hne, h A hA B hB hne⟩⟩

/-- The clique number of the power set graph `G(Ω)` equals `f(n)`. -/
theorem cliqueNum_powerSetGraph_eq (n : ℕ) :
    (powerSetGraph n).cliqueNum = ProbabilityTheory.maxPairwiseIndepCount n := by
  apply le_antisymm
  · obtain ⟨ℱ, hℱ⟩ := (powerSetGraph n).exists_isNClique_cliqueNum
    rw [← hℱ.card_eq]
    exact ProbabilityTheory.card_le_maxPairwiseIndepCount
      ((isClique_powerSetGraph_iff n ℱ).mp hℱ.isClique)
  · rw [ProbabilityTheory.maxPairwiseIndepCount_le_iff]
    intro ℱ hℱ
    exact ((isClique_powerSetGraph_iff n ℱ).mpr hℱ).card_le_cliqueNum

/-- Every maximum clique of `powerSetGraph n` contains `∅`. -/
theorem empty_mem_of_isMaximumClique_powerSetGraph {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hℱ : (powerSetGraph n).IsMaximumClique ℱ) :
    ∅ ∈ ℱ := by
  by_contra hempty
  have hindep : ProbabilityTheory.IsPairwiseIndepEvents n ℱ :=
    (isClique_powerSetGraph_iff n ℱ).mp hℱ.isClique
  have hclq : (powerSetGraph n).IsClique (insert ∅ ℱ : Finset (Finset (Fin n))) :=
    (isClique_powerSetGraph_iff n (insert ∅ ℱ)).mpr hindep.insert_empty
  have hle := hℱ.maximum (insert ∅ ℱ) hclq
  rw [Finset.card_insert_of_notMem hempty] at hle
  omega

/-- Every maximum clique of `powerSetGraph n` contains `Finset.univ`. -/
theorem univ_mem_of_isMaximumClique_powerSetGraph {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hℱ : (powerSetGraph n).IsMaximumClique ℱ) :
    Finset.univ ∈ ℱ := by
  by_contra huniv
  have hindep : ProbabilityTheory.IsPairwiseIndepEvents n ℱ :=
    (isClique_powerSetGraph_iff n ℱ).mp hℱ.isClique
  have hclq : (powerSetGraph n).IsClique (insert Finset.univ ℱ : Finset (Finset (Fin n))) :=
    (isClique_powerSetGraph_iff n (insert Finset.univ ℱ)).mpr hindep.insert_univ
  have hle := hℱ.maximum (insert Finset.univ ℱ) hclq
  rw [Finset.card_insert_of_notMem huniv] at hle
  omega

/-- When `0 < n`, `r ≠ s`, and `n * s = r^2`, the generalized Johnson graph `J(n, r, s)` embeds as
an induced subgraph of the power set graph `G(Ω)`. -/
def generalizedJohnsonGraphEmbedPowerSetGraph {n r s : ℕ} (hn : 0 < n) (hrs : r ≠ s)
    (hns : n * s = r ^ 2) :
    generalizedJohnsonGraph (Fin n) r s ↪g powerSetGraph n where
  toFun A := A.1
  inj' := Subtype.val_injective
  map_rel_iff' {A B} := by
    change (powerSetGraph n).Adj A.1 B.1 ↔ (generalizedJohnsonGraph (Fin n) r s).Adj A B
    rw [powerSetGraph_adj, generalizedJohnsonGraph_adj_iff_of_ne hrs, Subtype.coe_ne_coe, A.2, B.2]
    have hr2 : r * r = n * s := by rw [hns, sq]
    rw [hr2]
    refine ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hn h.2, fun h ↦ ⟨fun heq ↦ hrs ?_, ?_⟩⟩
    · rw [heq, Finset.inter_self, B.2] at h
      exact h
    · rw [h]

/-- Evaluation of `SimpleGraph.generalizedJohnsonGraphEmbedPowerSetGraph`. -/
@[simp, grind =]
theorem generalizedJohnsonGraphEmbedPowerSetGraph_apply {n r s : ℕ} (hn : 0 < n) (hrs : r ≠ s)
    (hns : n * s = r ^ 2) (A : {S : Finset (Fin n) // S.card = r}) :
    generalizedJohnsonGraphEmbedPowerSetGraph hn hrs hns A = A.1 := rfl

/-- Lower bound from generalized Johnson graphs: if `0 < s < r < n` and `n * s = r^2`, then
`f(n) ≥ ω(n, r, s) + 2`. -/
theorem maxPairwiseIndepCount_ge_cliqueNum_generalizedJohnsonGraph_add_two {n r s : ℕ}
    (hs : 0 < s) (hsr : s < r) (hrn : r < n) (hns : n * s = r ^ 2) :
    (generalizedJohnsonGraph (Fin n) r s).cliqueNum + 2 ≤
      ProbabilityTheory.maxPairwiseIndepCount n := by
  let e := generalizedJohnsonGraphEmbedPowerSetGraph (by omega : 0 < n) hsr.ne' hns
  obtain ⟨C, hC⟩ := (generalizedJohnsonGraph (Fin n) r s).exists_isNClique_cliqueNum
  let C' : Finset (Finset (Fin n)) := C.map e.toEmbedding
  have hC'_card : #C' = (generalizedJohnsonGraph (Fin n) r s).cliqueNum := by
    dsimp only [C']
    rw [Finset.card_map, hC.card_eq]
  have hC'_indep : ProbabilityTheory.IsPairwiseIndepEvents n C' := by
    rw [← isClique_powerSetGraph_iff]
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
    exact e.map_rel_iff.mpr (hC.isClique hu hv (fun huv ↦ hxy (congrArg e huv)))
  have hmem_r : ∀ A ∈ C', #A = r := fun A hA ↦ by
    rcases Finset.mem_map.mp hA with ⟨u, -, rfl⟩
    exact u.2
  have hempty_notMem : (∅ : Finset (Fin n)) ∉ C' := fun hmem ↦ by
    have hc := hmem_r ∅ hmem
    simp at hc
    omega
  have huniv_notMem : (Finset.univ : Finset (Fin n)) ∉ C' := fun hmem ↦ by
    have hc := hmem_r Finset.univ hmem
    simp [Fintype.card_fin] at hc
    omega
  have hempty_ne_univ : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    simp [Fintype.card_fin] at hc
    omega
  have huniv_notMem_ins : (Finset.univ : Finset (Fin n)) ∉ insert (∅ : Finset (Fin n)) C' := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hempty_ne_univ h.symm
    · exact huniv_notMem h
  have hfull_indep :
      ProbabilityTheory.IsPairwiseIndepEvents n (insert Finset.univ (insert ∅ C')) :=
    hC'_indep.insert_empty.insert_univ
  have hle := ProbabilityTheory.card_le_maxPairwiseIndepCount hfull_indep
  rw [Finset.card_insert_of_notMem huniv_notMem_ins,
    Finset.card_insert_of_notMem hempty_notMem, hC'_card] at hle
  exact hle

/-- If there exists a Hadamard matrix of order `n` with `0 < n` and `4 ∣ n`, then the clique number
of `J(n, n / 2, n / 4)` equals `n - 1`. -/
theorem cliqueNum_generalizedJohnsonGraph_of_isHadamard {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hH : ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) :
    (generalizedJohnsonGraph (Fin n) (n / 2) (n / 4)).cliqueNum = n - 1 := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  have hdiv2 : 4 * m / 2 = 2 * m := by omega
  have hdiv4 : 4 * m / 4 = m := by omega
  rw [hdiv2, hdiv4]
  apply le_antisymm
  · have hprop := maxPairwiseIndepCount_ge_cliqueNum_generalizedJohnsonGraph_add_two
      hm (by omega : m < 2 * m) (by omega : 2 * m < 4 * m) (by ring : 4 * m * m = (2 * m) ^ 2)
    have hub := ProbabilityTheory.maxPairwiseIndepCount_le hn
    omega
  · obtain ⟨H, hH⟩ := hH
    obtain ⟨C, hC_inj, hC_card, hC_inter, -⟩ :=
      ProbabilityTheory.exists_hadamard_equicard_family hm hH
    let C' : Fin (4 * m - 1) → {S : Finset (Fin (4 * m)) // S.card = 2 * m} :=
      fun i ↦ ⟨C i, hC_card i⟩
    have hC'_inj : Function.Injective C' := fun i₁ i₂ heq ↦
      hC_inj (congrArg Subtype.val heq)
    let K : Finset {S : Finset (Fin (4 * m)) // S.card = 2 * m} := Finset.univ.image C'
    have hK_clq : (generalizedJohnsonGraph (Fin (4 * m)) (2 * m) m).IsClique K := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
      have hij : i ≠ j := fun h ↦ huv (congrArg C' h)
      rw [generalizedJohnsonGraph_adj]
      exact ⟨huv, hC_inter hij⟩
    have hK_le := hK_clq.card_le_cliqueNum
    have hK_card : #K = 4 * m - 1 := by
      dsimp only [K]
      rw [Finset.card_image_of_injective _ hC'_inj, Finset.card_univ, Fintype.card_fin]
    omega

/-- Boundary counterexamples showing why `4 ∣ n` (equivalently `2 < n`) is required in
`SimpleGraph.cliqueNum_generalizedJohnsonGraph_of_isHadamard`: Hadamard matrices of orders `1` and
`2` exist, yet `4 ∤ 1` and `4 ∤ 2` (so `n / 4` is not a positive integer). -/
theorem not_four_dvd_hadamardOne_and_hadamardTwo :
    (Matrix.hadamardOne.IsHadamard ∧ ¬ 4 ∣ 1) ∧
      (Matrix.hadamardTwo.IsHadamard ∧ ¬ 4 ∣ 2) :=
  ⟨⟨Matrix.isHadamard_hadamardOne, by decide⟩,
    ⟨Matrix.isHadamard_hadamardTwo, by decide⟩⟩

/-- Under integer floor division `n / 2` and `n / 4`, the formula
`ω(n, n / 2, n / 4) = n - 1` also fails at the sporadic Hadamard orders `n = 1` and `n = 2`. -/
theorem cliqueNum_generalizedJohnsonGraph_ne_hadamardOne_and_hadamardTwo :
    (generalizedJohnsonGraph (Fin 1) (1 / 2) (1 / 4)).cliqueNum ≠ 1 - 1 ∧
      (generalizedJohnsonGraph (Fin 2) (2 / 2) (2 / 4)).cliqueNum ≠ 2 - 1 := by
  constructor
  · let v0 : {s : Finset (Fin 1) // s.card = 1 / 2} := ⟨∅, rfl⟩
    have hclq :
        (generalizedJohnsonGraph (Fin 1) (1 / 2) (1 / 4)).IsClique ({v0} : Finset _) := by
      simp only [Finset.coe_singleton, isClique_singleton]
    have hle := hclq.card_le_cliqueNum
    simp only [Finset.card_singleton] at hle
    omega
  · let u0 : {s : Finset (Fin 2) // s.card = 2 / 2} := ⟨{0}, rfl⟩
    let u1 : {s : Finset (Fin 2) // s.card = 2 / 2} := ⟨{1}, rfl⟩
    have hne : u0 ≠ u1 := by decide
    have hclq :
        (generalizedJohnsonGraph (Fin 2) (2 / 2) (2 / 4)).IsClique ({u0, u1} : Finset _) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact ⟨hab, by decide⟩
      · exact ⟨hab, by decide⟩
      · exact absurd rfl hab
    have hle := hclq.card_le_cliqueNum
    rw [Finset.card_pair hne] at hle
    omega

end PowerSetAndGeneralizedJohnson

end SimpleGraph

namespace ProbabilityTheory

section Conjectures

/-- Conditional characterization under `Matrix.HadamardConjecture`: if Hadamard's conjecture holds,
then `g(n) = n` for every positive integer `n` divisible by `4`. -/
theorem maxIntersectingIndepCount_eq_of_four_dvd_of_hadamardConjecture
    (hconj : Matrix.HadamardConjecture) {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    maxIntersectingIndepCount n = n := by
  obtain ⟨m, rfl⟩ := h4
  exact maxIntersectingIndepCount_eq_of_isHadamard hn (hconj m (by omega))

/-- Unconditional Hadamard-order equality for powers of two: `g(2 ^ k) = 2 ^ k` for all `k : ℕ`.
-/
theorem maxIntersectingIndepCount_pow_two (k : ℕ) :
    maxIntersectingIndepCount (2 ^ k) = 2 ^ k :=
  maxIntersectingIndepCount_eq_of_isHadamard (pow_pos Nat.two_pos k)
    ⟨Matrix.hadamardPowTwo k, Matrix.isHadamard_hadamardPowTwo k⟩

end Conjectures

end ProbabilityTheory

end Papers.arxiv_2405_02577
