module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Integrating
   High-Dimensional Functions Deterministically", arXiv:2402.08232 (v1),
   https://arxiv.org/abs/2402.08232v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08232.Algorithm
public import Papers.arxiv_2402_08232.RiemannApprox
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Deterministic Quasi-Polynomial Approximation of High-Dimensional Integrals

This module combines the correlation-decay partition function estimator (`approxZ` from
`Algorithm.lean`) with the Riemann sum discretization (`chosenGridSize` and
`riemannSum_chosenGridSize_bounds` from `RiemannApprox.lean`) to prove the main theorem of
Gamarnik and Smedira (`arXiv:2402.08232v1`, Theorem 1): deterministic `1 ± O(1 / n)` relative
approximation of the unit-cube integral of a separable hypergraph potential in `n^{O(log n)}`
quasi-polynomial time.

## Main declarations

- `approxIntegral`, `approxIntegral_def`: deterministic integral estimator
  `approxZ H Φ (chosenGridSize H k) vOrd (chosenDepth δ (chosenGridSize H k) n) /`
  `(chosenGridSize H k) ^ n`.
- `card_edgeFinset_le_mul_degree`, `chosenGridSize_le_mul_cube`: hyperedge count bound
  `|E(H)| ≤ Δ * |V| + 1` and cubic grid resolution bound `N ≤ (2 k (Δ + 1) + 1) |V|^3`.
- `main_result_relative_error`, `abs_approxIntegral_div_unitCubeIntegral_sub_one_le`,
  `main_result_relative_error_isBigO`: Theorem 1 relative accuracy bounds
  `1 - 2 / n ≤ Ṽ / I ≤ 1 + 5 / n` and `O(1 / n)` asymptotic error.
- `approxIntegralOps`, `main_result_quasipolynomial_bound`, `main_result_quasipolynomial_isBigO`,
  `main_result`: Theorem 1 `n^{O(log n)}` quasi-polynomial operation complexity bound and combined
  accuracy-and-complexity statement.

## Source correspondence

- Section 2 (`sections/definitions.tex`, Theorem 1 `\label{main result}`):
  `main_result`, `main_result_relative_error`,
  `abs_approxIntegral_div_unitCubeIntegral_sub_one_le`,
  `main_result_relative_error_isBigO`, `main_result_quasipolynomial_bound`,
  `main_result_quasipolynomial_isBigO`.
- Section 6 (`sections/integrals_arxiv.tex`, Proof of Theorem 1): `approxIntegral`,
  `card_edgeFinset_le_mul_degree`, `chosenGridSize_le_mul_cube`, `approxIntegralOps`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open Hypergraph Asymptotics Filter

namespace Papers.arxiv_2402_08232

section EstimatorAndEdgeBound

/-- Deterministic integral estimator `Ṽ = Z̃(H) / N^n` at grid resolution
`N = chosenGridSize H k` and recursion depth `d = chosenDepth δ N n`. -/
noncomputable def approxIntegral {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (k δ : ℝ) {n : ℕ} (vOrd : Fin n ≃ V(H)) : ℝ :=
  let N := chosenGridSize H k
  approxZ H Φ N vOrd (chosenDepth δ N n) / (N : ℝ) ^ n

/-- Definitional unfolding of `approxIntegral`. -/
lemma approxIntegral_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    (k δ : ℝ) {n : ℕ} (vOrd : Fin n ≃ V(H)) :
    approxIntegral H Φ k δ vOrd =
      approxZ H Φ (chosenGridSize H k) vOrd (chosenDepth δ (chosenGridSize H k) n) /
        (chosenGridSize H k : ℝ) ^ n := by rfl

/-- Total elementary operations executed by `approxIntegral` (combining the `n` sequential
`approxProb` evaluations in `approxZ` and the `n`-factor normalization). -/
noncomputable def approxIntegralOps {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (k δ : ℝ) {n : ℕ} (vOrd : Fin n ≃ V(H)) : ℕ :=
  let N := chosenGridSize H k
  approxZOps H N vOrd (chosenDepth δ N n) + n

/-- Definitional unfolding of `approxIntegralOps`. -/
lemma approxIntegralOps_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (k δ : ℝ) {n : ℕ} (vOrd : Fin n ≃ V(H)) :
    approxIntegralOps H k δ vOrd =
      approxZOps H (chosenGridSize H k) vOrd (chosenDepth δ (chosenGridSize H k) n) + n := by rfl

/-- Double-counting bound on the number of hyperedges of a finite hypergraph of maximum degree
`Δ`: `(edgeFinset H).card ≤ Δ * Fintype.card V + 1` (accounting for a possible empty hyperedge). -/
theorem card_edgeFinset_le_mul_degree {V : Type*} [Fintype V]
    {H : Hypergraph V} {Δ : ℕ} (hΔ : ∀ v ∈ V(H), H.degree v ≤ Δ) :
    (edgeFinset H).card ≤ Δ * Fintype.card V + 1 := by
  classical
  let nonEmptyEdges : Finset (Finset V) := (edgeFinset H).filter Finset.Nonempty
  have hsub : edgeFinset H ⊆ insert ∅ nonEmptyEdges := by
    intro e he
    rcases e.eq_empty_or_nonempty with rfl | hne
    · exact Finset.mem_insert_self ∅ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨he, hne⟩)
  have hcard_le : (edgeFinset H).card ≤ nonEmptyEdges.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le ∅ nonEmptyEdges)
  have hsum_ge : nonEmptyEdges.card ≤ ∑ e ∈ nonEmptyEdges, e.card := by
    calc nonEmptyEdges.card
        = ∑ _e ∈ nonEmptyEdges, 1 := by simp
      _ ≤ ∑ e ∈ nonEmptyEdges, e.card :=
          Finset.sum_le_sum fun e he => Finset.card_pos.mpr (Finset.mem_filter.mp he).2
  have hswap : ∑ e ∈ nonEmptyEdges, e.card = ∑ v : V, (incEdgesFinset H v).card := by
    have h1 : ∀ e ∈ nonEmptyEdges,
        e.card = ∑ v : V, if e ∈ incEdgesFinset H v then 1 else 0 := by
      intro e he
      have heE : (e : Set V) ∈ E(H) := (mem_edgeFinset_iff.mp (Finset.mem_filter.mp he).1)
      have hfilt : (Finset.univ.filter fun v : V => e ∈ incEdgesFinset H v) = e := by
        ext v
        simp [mem_incEdgesFinset_iff, heE]
      rw [Finset.sum_boole, Nat.cast_id, hfilt]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfilt : (nonEmptyEdges.filter fun e => e ∈ incEdgesFinset H v) = incEdgesFinset H v := by
      ext e
      simp only [nonEmptyEdges, Finset.mem_filter, mem_incEdgesFinset_iff, mem_edgeFinset_iff]
      exact ⟨fun h => h.2, fun h => ⟨⟨h.1, ⟨v, h.2⟩⟩, h⟩⟩
    rw [Finset.sum_boole, Nat.cast_id, hfilt]
  have hdeg_sum : ∑ v : V, (incEdgesFinset H v).card ≤ Δ * Fintype.card V := by
    calc ∑ v : V, (incEdgesFinset H v).card
        ≤ ∑ _v : V, Δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [card_incEdgesFinset_eq_degree]
          by_cases hv : v ∈ V(H)
          · exact hΔ v hv
          · have hemp : H.incEdges v = ∅ := by
              ext e
              simp only [Hypergraph.mem_incEdges_iff, Set.mem_empty_iff_false, iff_false, not_and]
              intro he hve
              exact hv (H.mem_vertexSet_of_mem_edgeSet he hve)
            rw [Hypergraph.degree_def, hemp, Set.ncard_empty]
            exact Nat.zero_le Δ
      _ = Δ * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

/-- Cubic upper bound `(chosenGridSize H k : ℝ) ≤ (2 * k * (Δ + 1) + 1) * |V|^3` when
`2 ≤ Fintype.card V`, `0 < k`, and maximum degree is at most `Δ`. -/
theorem chosenGridSize_le_mul_cube {V : Type*} [Fintype V]
    {H : Hypergraph V} {Δ : ℕ} (hΔ : ∀ v ∈ V(H), H.degree v ≤ Δ)
    {k : ℝ} (hk : 0 < k) (hn : 2 ≤ Fintype.card V) :
    (chosenGridSize H k : ℝ) ≤ (2 * k * ((Δ : ℝ) + 1) + 1) * (Fintype.card V : ℝ) ^ 3 := by
  let n : ℕ := Fintype.card V
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hm_le : ((edgeFinset H).card : ℝ) ≤ ((Δ : ℝ) + 1) * (n : ℝ) := by
    have hmN : (edgeFinset H).card ≤ Δ * n + 1 := card_edgeFinset_le_mul_degree hΔ
    have hmR : ((edgeFinset H).card : ℝ) ≤ (Δ : ℝ) * (n : ℝ) + 1 := by exact_mod_cast hmN
    linarith
  have hrpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h32 : (3 / 2 : ℝ) ≤ (2 : ℕ) := by norm_num
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn1 h32
  have hterm :
      2 * k * (n : ℝ) ^ (3 / 2 : ℝ) * ((edgeFinset H).card : ℝ) ≤
        2 * k * ((Δ : ℝ) + 1) * (n : ℝ) ^ 3 := by
    calc 2 * k * (n : ℝ) ^ (3 / 2 : ℝ) * ((edgeFinset H).card : ℝ)
        ≤ 2 * k * (n : ℝ) ^ 2 * (((Δ : ℝ) + 1) * (n : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
            hm_le (Nat.cast_nonneg _) (by positivity)
      _ = 2 * k * ((Δ : ℝ) + 1) * (n : ℝ) ^ 3 := by ring
  have hceil :
      (⌈2 * k * (n : ℝ) ^ (3 / 2 : ℝ) * ((edgeFinset H).card : ℝ)⌉₊ : ℝ) ≤
        2 * k * (n : ℝ) ^ (3 / 2 : ℝ) * ((edgeFinset H).card : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h3_le : (3 : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (3 : ℝ) ≤ 2 ^ 3 := by norm_num
      _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
  rw [chosenGridSize_def, Nat.cast_max, Nat.cast_ofNat]
  change max (2 : ℝ) (⌈2 * k * (n : ℝ) ^ (3 / 2 : ℝ) * ((edgeFinset H).card : ℝ)⌉₊ : ℝ) ≤
    (2 * k * ((Δ : ℝ) + 1) + 1) * (n : ℝ) ^ 3
  refine max_le ?_ ?_
  · have hpos_coeff : 0 ≤ 2 * k * ((Δ : ℝ) + 1) := by positivity
    have hcube_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  · have hrhs : (2 * k * ((Δ : ℝ) + 1) + 1) * (n : ℝ) ^ 3 =
        2 * k * ((Δ : ℝ) + 1) * (n : ℝ) ^ 3 + (n : ℝ) ^ 3 := by ring
    linarith

end EstimatorAndEdgeBound

section MainResultAccuracy

/-- Relative accuracy bound for `approxIntegral`: for any hypergraph `H` on `n ≥ 2` vertices
(`V(H) = Set.univ`) with differentiable edge potentials `Φ` satisfying
`PotentialBounds H Φ c δ Δ η` (`1 ≤ η`) and `‖gradient (Φ e) z‖ ≤ k * c e` on `[0, 1]^e`,
`approxIntegral H Φ k δ vOrd` approximates `unitCubeIntegral H Φ` within relative factor
`[1 - 2 / n, 1 + 5 / n]`. -/
theorem main_result_relative_error {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hV : V(H) = Set.univ)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    {c : Finset V → ℝ} {δ k : ℝ} {Δ η : ℕ}
    (hn : 2 ≤ Fintype.card V) (hk : 0 < k)
    (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (hΦ_diff : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z)
    (hΦ_grad : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ k * c e)
    (vOrd : Fin (Fintype.card V) ≃ V(H)) :
    1 - 2 / (Fintype.card V : ℝ) ≤ approxIntegral H Φ k δ vOrd / unitCubeIntegral H Φ ∧
      approxIntegral H Φ k δ vOrd / unitCubeIntegral H Φ ≤ 1 + 5 / (Fintype.card V : ℝ) := by
  obtain ⟨hc, -, -, -, -, hΦ_bnd⟩ := potentialBounds_iff.mp hPot
  have hc' : ∀ e ∈ edgeFinset H, 0 < c e := fun e he => hc e (mem_edgeFinset_iff.mp he)
  have hΦ_lo : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, c e ≤ Φ e z :=
    fun e he z hz => (hΦ_bnd e (mem_edgeFinset_iff.mp he) z hz).1
  let n : ℕ := Fintype.card V
  let N : ℕ := chosenGridSize H k
  let valI : ℝ := unitCubeIntegral H Φ
  let valR : ℝ := partitionFun H Φ N (fun _ => none) / (N : ℝ) ^ n
  let valEst : ℝ := approxIntegral H Φ k δ vOrd
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hI_pos : 0 < valI := unitCubeIntegral_pos H Φ hc' hΦ_lo hΦ_diff
  have hZ_pos : 0 < partitionFun H Φ N (fun _ => none) :=
    partitionFun_pos (fun e he z hz => lt_of_lt_of_le (hc' e he) (hΦ_lo e he z hz)) N
      (fun u hu => by simp at hu)
  have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) n
  have hR_pos : 0 < valR := div_pos hZ_pos hN_pow_pos
  obtain ⟨hR_lo, hR_hi⟩ :=
    riemannSum_chosenGridSize_bounds hV Φ (by omega) hk hc' hΦ_lo hΦ_diff hΦ_grad
  obtain ⟨hZ_lo, hZ_hi⟩ := approxZ_relative_error hPot hη N hn vOrd
  have hprod_eq :
      valEst / valI =
        (approxZ H Φ N vOrd (chosenDepth δ N n) / partitionFun H Φ N (fun _ => none)) *
          (valR / valI) := by
    have hZ_ne : partitionFun H Φ N (fun _ => none) ≠ 0 := hZ_pos.ne'
    have hI_ne : valI ≠ 0 := hI_pos.ne'
    have hN_ne : (N : ℝ) ^ n ≠ 0 := hN_pow_pos.ne'
    dsimp only [valEst, valR, valI, N, n] at hZ_ne hI_ne hN_ne ⊢
    rw [approxIntegral_def]
    field_simp
  change 1 - 2 / (n : ℝ) ≤ valEst / valI ∧ valEst / valI ≤ 1 + 5 / (n : ℝ)
  rw [hprod_eq]
  have h1n_le_half : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  have h1mn_nn : 0 ≤ 1 - 1 / (n : ℝ) := by linarith
  constructor
  · have hmul_lo :
        (1 - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ≤
          (approxZ H Φ N vOrd (chosenDepth δ N n) / partitionFun H Φ N (fun _ => none)) *
            (valR / valI) :=
      mul_le_mul hZ_lo hR_lo h1mn_nn (h1mn_nn.trans hZ_lo)
    have hsq : (1 - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) =
        1 - 2 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 := by ring
    linarith [sq_nonneg (1 / (n : ℝ))]
  · have hmul_hi :
        (approxZ H Φ N vOrd (chosenDepth δ N n) / partitionFun H Φ N (fun _ => none)) *
            (valR / valI) ≤
          (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) :=
      mul_le_mul hZ_hi hR_hi (div_nonneg hR_pos.le hI_pos.le) (by positivity)
    have hprod_bound : (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) ≤ 1 + 5 / (n : ℝ) := by
      have hexp : (1 + 2 / (n : ℝ)) * (1 + 1 / (n : ℝ)) =
          1 + 3 / (n : ℝ) + 2 * (1 / (n : ℝ)) ^ 2 := by ring
      have hsq_le : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [sq]
        exact mul_le_of_le_one_left (one_div_nonneg.mpr hn_pos.le) (by linarith)
      have h32 : 3 / (n : ℝ) + 2 * (1 / (n : ℝ)) = 5 / (n : ℝ) := by ring
      linarith
    exact hmul_hi.trans hprod_bound

/-- Symmetric relative error bound `|approxIntegral / unitCubeIntegral - 1| ≤ 5 / n` for `n ≥ 2`. -/
theorem abs_approxIntegral_div_unitCubeIntegral_sub_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hV : V(H) = Set.univ)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    {c : Finset V → ℝ} {δ k : ℝ} {Δ η : ℕ}
    (hn : 2 ≤ Fintype.card V) (hk : 0 < k)
    (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (hΦ_diff : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z)
    (hΦ_grad : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ k * c e)
    (vOrd : Fin (Fintype.card V) ≃ V(H)) :
    |approxIntegral H Φ k δ vOrd / unitCubeIntegral H Φ - 1| ≤ 5 / (Fintype.card V : ℝ) := by
  obtain ⟨hlo, hhi⟩ := main_result_relative_error hV Φ hn hk hPot hη hΦ_diff hΦ_grad vOrd
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have h25 : 2 / (Fintype.card V : ℝ) ≤ 5 / (Fintype.card V : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hn_pos.le
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic `O(1 / n)` relative accuracy bound for `approxIntegral` across any sequence of
hypergraph potential instances indexed by vertex cardinality `n`. -/
theorem main_result_relative_error_isBigO
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hCard : ∀ n, Fintype.card (V n) = n)
    (H : ∀ n, Hypergraph (V n)) (hV : ∀ n, V(H n) = Set.univ)
    (Φ : ∀ n, (e : Finset (V n)) → EuclideanSpace ℝ e → ℝ)
    (c : ∀ n, Finset (V n) → ℝ) {δ k : ℝ} {Δ η : ℕ}
    (hk : 0 < k) (hPot : ∀ n, PotentialBounds (H n) (Φ n) (c n) δ Δ η) (hη : 1 ≤ η)
    (hΦ_diff : ∀ n, ∀ e ∈ edgeFinset (H n), ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ n e) z)
    (hΦ_grad : ∀ n, ∀ e ∈ edgeFinset (H n), ∀ z ∈ unitBox e, ‖gradient (Φ n e) z‖ ≤ k * c n e)
    (vOrd : ∀ n, Fin (Fintype.card (V n)) ≃ V(H n)) :
    (fun n : ℕ => approxIntegral (H n) (Φ n) k δ (vOrd n) / unitCubeIntegral (H n) (Φ n) - 1)
      =O[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnV : 2 ≤ Fintype.card (V n) := by rw [hCard n]; exact hn
  have h := abs_approxIntegral_div_unitCubeIntegral_sub_one_le (hV n) (Φ n) hnV hk (hPot n) hη
    (hΦ_diff n) (hΦ_grad n) (vOrd n)
  have hcard_eq : (Fintype.card (V n) : ℝ) = (n : ℝ) := by exact_mod_cast hCard n
  rw [hcard_eq] at h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simpa [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos), div_eq_mul_inv] using h

end MainResultAccuracy

section MainResultComplexity

/-- Explicit quasi-polynomial exponent constant `C(k, δ, Δ, η)` governing the `n^{O(log n)}`
operation complexity of `approxIntegral` when `k, Δ, η, δ` are fixed. -/
noncomputable def quasiPolyConst (k δ : ℝ) (Δ η : ℕ) : ℝ :=
  let A : ℝ := 2 * k * ((Δ : ℝ) + 1) + 1
  let B : ℝ := 1 / Real.log 2 + 10 / (-Real.log (1 - δ)) + 5 / Real.log 4
  B * (η : ℝ) * (Real.log A / Real.log 2 + 3) * (Real.log A / Real.log 2 + 4) + 1 / Real.log 2

/-- Quasi-polynomial operation complexity bound for `approxIntegral`: for any hypergraph `H` on
`n ≥ 2` vertices satisfying `PotentialBounds H Φ c δ Δ η` (`1 ≤ η`) and `0 < k`, the total number
of elementary operations `approxIntegralOps H k δ vOrd` is bounded by
`n^{quasiPolyConst k δ Δ η * log n}`, which is `n^{O(log n)}` for constant `k, Δ, η, δ`. -/
theorem main_result_quasipolynomial_bound {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ}
    {c : Finset V → ℝ} {δ k : ℝ} {Δ η : ℕ}
    (hn : 2 ≤ Fintype.card V) (hk : 0 < k)
    (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (vOrd : Fin (Fintype.card V) ≃ V(H)) :
    (approxIntegralOps H k δ vOrd : ℝ) ≤
      (Fintype.card V : ℝ) ^ (quasiPolyConst k δ Δ η * Real.log (Fintype.card V)) := by
  obtain ⟨-, hδ0, hδ1, hΔ, -, -⟩ := potentialBounds_iff.mp hPot
  let n : ℕ := Fintype.card V
  let N : ℕ := chosenGridSize H k
  let A : ℝ := 2 * k * ((Δ : ℝ) + 1) + 1
  let B : ℝ := 1 / Real.log 2 + 10 / (-Real.log (1 - δ)) + 5 / Real.log 4
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlogn_ge
  have h1_le_logn : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have hpos : 0 ≤ 2 * k * ((Δ : ℝ) + 1) := by positivity
    linarith
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hden_pos : 0 < -Real.log (1 - δ) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0))
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hN2 : 2 ≤ N := two_le_chosenGridSize H k
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ A * (n : ℝ) ^ 3 := chosenGridSize_le_mul_cube hΔ hk hn
  have hlogN_le : Real.log (N : ℝ) ≤ (Real.log A / Real.log 2 + 3) * Real.log (n : ℝ) := by
    have hmulA : Real.log A ≤ Real.log A * (Real.log (n : ℝ) / Real.log 2) :=
      le_mul_of_one_le_right hlogA_nn h1_le_logn
    calc Real.log (N : ℝ)
        ≤ Real.log (A * (n : ℝ) ^ 3) := Real.log_le_log hN_pos hN_le
      _ = Real.log A + 3 * Real.log (n : ℝ) := by
          rw [Real.log_mul (by linarith) (pow_ne_zero 3 hn_pos.ne'), Real.log_pow]
          ring
      _ ≤ (Real.log A / Real.log 2 + 3) * Real.log (n : ℝ) := by
          have heq : Real.log A * (Real.log (n : ℝ) / Real.log 2) + 3 * Real.log (n : ℝ) =
              (Real.log A / Real.log 2 + 3) * Real.log (n : ℝ) := by ring
          linarith
  have hlogNn_le : Real.log ((N : ℝ) * n) ≤ (Real.log A / Real.log 2 + 4) * Real.log (n : ℝ) := by
    calc Real.log ((N : ℝ) * n)
        = Real.log (N : ℝ) + Real.log (n : ℝ) := Real.log_mul hN_pos.ne' hn_pos.ne'
      _ ≤ (Real.log A / Real.log 2 + 4) * Real.log (n : ℝ) := by
          have heq : (Real.log A / Real.log 2 + 3) * Real.log (n : ℝ) + Real.log (n : ℝ) =
              (Real.log A / Real.log 2 + 4) * Real.log (n : ℝ) := by ring
          linarith
  have hzOps :
      (approxZOps H N vOrd (chosenDepth δ N n) : ℝ) ≤
        (N : ℝ) ^ (B * (η : ℝ) * Real.log ((N : ℝ) * n)) :=
    approxZOps_chosenDepth_le_rpow hN2 hn hPot hη vOrd
  have hN_rpow :
      (N : ℝ) ^ (B * (η : ℝ) * Real.log ((N : ℝ) * n)) ≤
        (n : ℝ) ^ ((B * (η : ℝ) * (Real.log A / Real.log 2 + 3) *
          (Real.log A / Real.log 2 + 4)) * Real.log (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hN_pos, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hfac1 : 0 ≤ B * (η : ℝ) * Real.log ((N : ℝ) * n) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) * n := by
        have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
        nlinarith
      exact mul_nonneg (mul_nonneg hB_pos.le (Nat.cast_nonneg η)) (Real.log_nonneg h1)
    have hfac2 : 0 ≤ (Real.log A / Real.log 2 + 3) * Real.log (n : ℝ) := by positivity
    calc Real.log (N : ℝ) * (B * (η : ℝ) * Real.log ((N : ℝ) * n))
        ≤ ((Real.log A / Real.log 2 + 3) * Real.log (n : ℝ)) *
            (B * (η : ℝ) * ((Real.log A / Real.log 2 + 4) * Real.log (n : ℝ))) :=
          mul_le_mul hlogN_le (mul_le_mul_of_nonneg_left hlogNn_le (by positivity))
            hfac1 hfac2
      _ = Real.log (n : ℝ) * ((B * (η : ℝ) * (Real.log A / Real.log 2 + 3) *
            (Real.log A / Real.log 2 + 4)) * Real.log (n : ℝ)) := by ring
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ ((1 / Real.log 2) * Real.log (n : ℝ)) := by
    calc (n : ℝ)
        = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ ((1 / Real.log 2) * Real.log (n : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          rw [one_div_mul_eq_div]
          exact h1_le_logn
  have hadd_le :
      (n : ℝ) ^ ((B * (η : ℝ) * (Real.log A / Real.log 2 + 3) *
        (Real.log A / Real.log 2 + 4)) * Real.log (n : ℝ)) +
        (n : ℝ) ^ ((1 / Real.log 2) * Real.log (n : ℝ)) ≤
        (n : ℝ) ^ (quasiPolyConst k δ Δ η * Real.log (n : ℝ)) := by
    let E₁ : ℝ := (B * (η : ℝ) * (Real.log A / Real.log 2 + 3) *
      (Real.log A / Real.log 2 + 4)) * Real.log (n : ℝ)
    let E₂ : ℝ := (1 / Real.log 2) * Real.log (n : ℝ)
    have hE2_ge1 : 1 ≤ E₂ := by
      dsimp [E₂]
      rw [one_div_mul_eq_div]
      exact h1_le_logn
    have hE2_le_E1 : E₂ ≤ E₁ := by
      dsimp only [E₁, E₂]
      refine mul_le_mul_of_nonneg_right ?_ hlogn_pos.le
      have hB_ge : 1 / Real.log 2 ≤ B := by
        dsimp only [B]
        have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
        have hpos_rest : 0 ≤ 10 / (-Real.log (1 - δ)) + 5 / Real.log 4 := by positivity
        linarith
      have hη1 : (1 : ℝ) ≤ η := Nat.one_le_cast.mpr hη
      have hfac_ge1 :
          (1 : ℝ) ≤ (η : ℝ) * (Real.log A / Real.log 2 + 3) *
            (Real.log A / Real.log 2 + 4) := by
        have hq_nn : 0 ≤ Real.log A / Real.log 2 := div_nonneg hlogA_nn hlog2.le
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hη1 (by linarith)) (by linarith)
      calc 1 / Real.log 2
          = (1 / Real.log 2) * 1 := (mul_one _).symm
        _ ≤ B * ((η : ℝ) * (Real.log A / Real.log 2 + 3) *
              (Real.log A / Real.log 2 + 4)) :=
            mul_le_mul hB_ge hfac_ge1 zero_le_one hB_pos.le
        _ = B * (η : ℝ) * (Real.log A / Real.log 2 + 3) *
              (Real.log A / Real.log 2 + 4) := by ring
    have hnE1 : (2 : ℝ) ≤ (n : ℝ) ^ E₁ := by
      calc (2 : ℝ) ≤ (n : ℝ) := hn2
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ E₁ :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (hE2_ge1.trans hE2_le_E1)
    have hnE2 : (2 : ℝ) ≤ (n : ℝ) ^ E₂ := by
      calc (2 : ℝ) ≤ (n : ℝ) := hn2
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ E₂ := Real.rpow_le_rpow_of_exponent_le (by linarith) hE2_ge1
    have hsum_le_prod : (n : ℝ) ^ E₁ + (n : ℝ) ^ E₂ ≤ (n : ℝ) ^ E₁ * (n : ℝ) ^ E₂ := by
      have hfac : (1 : ℝ) ≤ ((n : ℝ) ^ E₁ - 1) * ((n : ℝ) ^ E₂ - 1) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      have hexp : ((n : ℝ) ^ E₁ - 1) * ((n : ℝ) ^ E₂ - 1) =
          (n : ℝ) ^ E₁ * (n : ℝ) ^ E₂ - (n : ℝ) ^ E₁ - (n : ℝ) ^ E₂ + 1 := by ring
      linarith
    have hprod_rpow : (n : ℝ) ^ E₁ * (n : ℝ) ^ E₂ =
        (n : ℝ) ^ (quasiPolyConst k δ Δ η * Real.log (n : ℝ)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp only [E₁, E₂, quasiPolyConst, A, B]
      ring
    exact hsum_le_prod.trans_eq hprod_rpow
  rw [approxIntegralOps_def, Nat.cast_add]
  change (approxZOps H N vOrd (chosenDepth δ N n) : ℝ) + (n : ℝ) ≤
    (n : ℝ) ^ (quasiPolyConst k δ Δ η * Real.log (n : ℝ))
  exact (add_le_add (hzOps.trans hN_rpow) hn_le_rpow).trans hadd_le

/-- Asymptotic `n^{O(log n)}` quasi-polynomial operation complexity bound for `approxIntegral`
across any sequence of hypergraph potential instances indexed by vertex cardinality `n` for
constant `k, Δ, η, δ`. -/
theorem main_result_quasipolynomial_isBigO
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hCard : ∀ n, Fintype.card (V n) = n)
    (H : ∀ n, Hypergraph (V n))
    (Φ : ∀ n, (e : Finset (V n)) → EuclideanSpace ℝ e → ℝ)
    (c : ∀ n, Finset (V n) → ℝ) {δ k : ℝ} {Δ η : ℕ}
    (hk : 0 < k) (hPot : ∀ n, PotentialBounds (H n) (Φ n) (c n) δ Δ η) (hη : 1 ≤ η)
    (vOrd : ∀ n, Fin (Fintype.card (V n)) ≃ V(H n)) :
    (fun n : ℕ => (approxIntegralOps (H n) k δ (vOrd n) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (quasiPolyConst k δ Δ η * Real.log (n : ℝ))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnV : 2 ≤ Fintype.card (V n) := by rw [hCard n]; exact hn
  have h := main_result_quasipolynomial_bound hnV hk (hPot n) hη (vOrd n)
  have hcard_eq : (Fintype.card (V n) : ℝ) = (n : ℝ) := by exact_mod_cast hCard n
  rw [hcard_eq] at h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : 0 < (n : ℝ) ^ (quasiPolyConst k δ Δ η * Real.log (n : ℝ)) :=
    Real.rpow_pos_of_pos hn_pos _
  simpa [Real.norm_eq_abs, abs_of_pos hrpow_pos] using h

/-- Combined deterministic integration guarantee: for any hypergraph `H` on `n ≥ 2` vertices
(`V(H) = Set.univ`) with differentiable edge potentials `Φ` satisfying
`PotentialBounds H Φ c δ Δ η` (`1 ≤ η`) and `‖gradient (Φ e) z‖ ≤ k * c e` on `[0, 1]^e` (`0 < k`),
the deterministic estimator `approxIntegral H Φ k δ vOrd` simultaneously achieves
`|approxIntegral / unitCubeIntegral - 1| ≤ 5 / n` and executes at most
`n^{quasiPolyConst k δ Δ η * log n}` elementary operations. -/
theorem main_result {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hV : V(H) = Set.univ)
    (Φ : (e : Finset V) → EuclideanSpace ℝ e → ℝ)
    {c : Finset V → ℝ} {δ k : ℝ} {Δ η : ℕ}
    (hn : 2 ≤ Fintype.card V) (hk : 0 < k)
    (hPot : PotentialBounds H Φ c δ Δ η) (hη : 1 ≤ η)
    (hΦ_diff : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, DifferentiableAt ℝ (Φ e) z)
    (hΦ_grad : ∀ e ∈ edgeFinset H, ∀ z ∈ unitBox e, ‖gradient (Φ e) z‖ ≤ k * c e)
    (vOrd : Fin (Fintype.card V) ≃ V(H)) :
    |approxIntegral H Φ k δ vOrd / unitCubeIntegral H Φ - 1| ≤ 5 / (Fintype.card V : ℝ) ∧
      (approxIntegralOps H k δ vOrd : ℝ) ≤
        (Fintype.card V : ℝ) ^ (quasiPolyConst k δ Δ η * Real.log (Fintype.card V)) :=
  ⟨abs_approxIntegral_div_unitCubeIntegral_sub_one_le hV Φ hn hk hPot hη hΦ_diff hΦ_grad vOrd,
    main_result_quasipolynomial_bound hn hk hPot hη vOrd⟩

end MainResultComplexity

end Papers.arxiv_2402_08232
