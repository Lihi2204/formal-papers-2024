module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunmeng Liu, Changjiang Bu, "A tensor's
   spectral bound on the clique number", arXiv:2412.19481v1 (arXiv:2412.19481),
   https://arxiv.org/abs/2412.19481v1, DOI: https://doi.org/10.1016/j.disc.2025.114694. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CliqueTensor

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranEditStability
import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius

/-!
# Preliminaries for Spectral Clique Bounds and Stability

Section 1–2 preliminary lemmas for Chunmeng Liu and Changjiang Bu, *A tensor's spectral bound on
the clique number* (`arXiv:2412.19481v1`, `1.tex`), matching every
notation, hypothesis, and conclusion of Section 2 (plus the `t = 2` clique-tensor identifications
and Erdős–Simonovits stability theorem from Section 1) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_19481.isEigenvector_iff_sum_succ`
- `Papers.arxiv_2412_19481.qi_spectralRadius_eq_sSup`
- `Papers.arxiv_2412_19481.holder_ineq_and_eq_iff`,
  `Papers.arxiv_2412_19481.holder_proportional_vectors_counterexample`
- `Papers.arxiv_2412_19481.maclaurin_ineq_avg`,
  `Papers.arxiv_2412_19481.maclaurin_eq_avg_iff`,
  `Papers.arxiv_2412_19481.maclaurin_k_one_counterexample`
- `Papers.arxiv_2412_19481.cliqueTensor_two_and_cliqueSpectralRadius_two`
- `Papers.arxiv_2412_19481.card_cliqueFinset_le_and_eq_of_tCliqueDegree_const`
- `Papers.arxiv_2412_19481.erdos_frankl_rodl_removal_of_free`
- `Papers.arxiv_2412_19481.sos_straus_clique_ratio_le`
- `Papers.arxiv_2412_19481.erdos_simonovits_stability_of_free`

## Source correspondence

Corresponds to `1.tex` (`arXiv:2412.19481v1`):
- Section 1 (`lines 135, 148–149`): `cliqueTensor_two_and_cliqueSpectralRadius_two`
- Section 1 (`\label{thm Sim}`, `lines 184–188`): `erdos_simonovits_stability_of_free`
- Section 2 (`\label{equ1}`, `lines 211–215`): `isEigenvector_iff_sum_succ`
- Section 2 (`\label{lem Qi}`, `lines 219–226`): `qi_spectralRadius_eq_sSup`
- Section 2 (`\label{lem inequation of clique}`, `lines 228–234`):
  `card_cliqueFinset_le_and_eq_of_tCliqueDegree_const`
- Section 2 (`\label{Erdos}`, `lines 236–239`): `erdos_frankl_rodl_removal_of_free`
- Section 2 (`\label{lem Sos}`, `lines 241–247`): `sos_straus_clique_ratio_le`
- Section 2 (Hölder inequality and equality characterization, `lines 249–254`):
  `holder_ineq_and_eq_iff`, `holder_proportional_vectors_counterexample`
- Section 2 (Maclaurin inequality and equality characterization, `lines 255–259`):
  `maclaurin_ineq_avg`, `maclaurin_eq_avg_iff`, `maclaurin_k_one_counterexample`

## Formalization Notes

1. **Hölder equality condition (`1.tex`, line 254)**: the source states that equality holds iff
   `x` and `y` are proportional (`a * x_i = b * y_i`), whereas for `p ≠ q` the exact condition is
   nontrivial nonnegative proportionality of `x ^ p` and `y ^ q` (`a * x_i ^ p = b * y_i ^ q`).
   Repaired in `holder_ineq_and_eq_iff` and disproved in
   `holder_proportional_vectors_counterexample`.
2. **Maclaurin equality condition (`1.tex`, lines 255–259)**: the source states the equality
   characterization `x_1 = ... = x_n` for all `k ∈ {1, ..., n}`, which fails at `k = 1` where both
   sides coincide with the arithmetic mean. Repaired with `2 ≤ k` in `maclaurin_eq_avg_iff` and
   disproved at `k = 1` in `maclaurin_k_one_counterexample`.
-/

public section

namespace Papers.arxiv_2412_19481

open SimpleGraph
open scoped Finset symmDiff

/-! ### 1. Tensor Eigenpairs and Qi's Variational Formula -/

/-- Coordinate expansion of a complex tensor eigenpair `(μ, x)` of order `r + 1`:
`A.IsEigenvector μ x` holds iff `x ≠ 0` and
`μ * x i ^ r = ∑ m : Fin r → V, A (Fin.cons i m) * ∏ j : Fin r, x (m j)` for every `i : V`. -/
theorem isEigenvector_iff_sum_succ {V : Type*} [Fintype V] {r : ℕ}
    (A : Hypermatrix (r + 1) V ℂ) (μ : ℂ) (x : V → ℂ) :
    A.IsEigenvector μ x ↔
      x ≠ 0 ∧ ∀ i : V,
        μ * x i ^ r = ∑ m : Fin r → V, A (Fin.cons i m) * ∏ j : Fin r, x (m j) := by
  rw [Hypermatrix.isEigenvector_iff, funext_iff]
  simp only [Nat.add_sub_cancel, Hypermatrix.contract_apply_succ, Pi.smul_apply, smul_eq_mul,
    Hypermatrix.powVec_apply]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm

/-- **Qi's variational characterization**: for any order-`m` (`2 ≤ m`) symmetric nonnegative real
hypermatrix `A` on a nonempty finite index type `V`, `A.spectralRadius` is the maximum of the
homogeneous form `∑ idx, A idx * ∏ j, x (idx j)` over nonnegative vectors `x` with
`∑ v, x v ^ m = 1`. -/
theorem qi_spectralRadius_eq_sSup {V : Type*} [Fintype V] [Nonempty V] {m : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    IsGreatest
      { r : ℝ | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v : V, x v ^ m = 1 ∧
        r = ∑ idx : Fin m → V, A idx * ∏ j : Fin m, x (idx j) }
      A.spectralRadius := by
  have hset :
      Hypermatrix.eval A '' Hypermatrix.unitSphereNonneg m V =
        { r : ℝ | ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∑ v : V, x v ^ m = 1 ∧
          r = ∑ idx : Fin m → V, A idx * ∏ j : Fin m, x (idx j) } := by
    ext r
    simp only [Set.mem_image, Hypermatrix.mem_unitSphereNonneg, Set.mem_ofPred_eq,
      Hypermatrix.eval_def]
    exact ⟨fun ⟨x, ⟨hx0, hx1⟩, hr⟩ ↦ ⟨x, hx0, hx1, hr.symm⟩,
      fun ⟨x, hx0, hx1, hr⟩ ↦ ⟨x, ⟨hx0, hx1⟩, hr.symm⟩⟩
  rw [← hset]
  exact Hypermatrix.isGreatest_eval_unitSphereNonneg hm hSym hNonneg

/-! ### 2. Hölder's Inequality, Equality Characterization, and Proportionality Disproof -/

/-- **Hölder's inequality and exact equality characterization** on a finite index set `s` for
conjugate exponents `p.HolderConjugate q` and nonnegative vectors `x, y`: the inequality holds,
and equality holds iff `x ^ p` and `y ^ q` are nontrivially nonnegatively proportional on `s`. -/
theorem holder_ineq_and_eq_iff {ι : Type*} (s : Finset ι) {p q : ℝ} (hpq : p.HolderConjugate q)
    {x y : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, x i * y i ≤ (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) ∧
      (∑ i ∈ s, x i * y i =
          (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) ↔
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i ∈ s, a * x i ^ p = b * y i ^ q) :=
  ⟨Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hx hy,
    Real.finset_sum_mul_eq_rpow_mul_rpow_iff s hpq hx hy⟩

/-- **Counterexample to literal vector proportionality in Hölder equality**: for `p = 3`,
`q = 3 / 2`, `x = ![1, 2]`, and `y = ![1, 4]` on `Fin 2`, `p` and `q` are conjugate and Hölder
equality holds, yet `x` and `y` are not proportional. -/
theorem holder_proportional_vectors_counterexample :
    let p : ℝ := 3
    let q : ℝ := 3 / 2
    let x : Fin 2 → ℝ := ![(1 : ℝ), 2]
    let y : Fin 2 → ℝ := ![(1 : ℝ), 4]
    p.HolderConjugate q ∧
      ∑ i, x i * y i = (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q) ∧
      ¬ ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i : Fin 2, a * x i = b * y i := by
  intro p q x y
  have hpq : p.HolderConjugate q := by constructor <;> norm_num [p, q]
  refine ⟨hpq, ?_, ?_⟩
  · have heq := (Real.finset_sum_mul_eq_rpow_mul_rpow_iff (Finset.univ : Finset (Fin 2)) hpq
      (x := x) (y := y) (fun i _ ↦ by fin_cases i <;> norm_num [x])
      (fun i _ ↦ by fin_cases i <;> norm_num [y])).mpr
      ⟨1, 1, zero_le_one, zero_le_one, Or.inl one_ne_zero, fun i _ ↦ ?_⟩
    · exact heq
    · fin_cases i
      · norm_num [p, q, x, y]
      · have h4 : (4 : ℝ) ^ q = 8 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num [q]
        norm_num [p, x, y, h4]
  · rintro ⟨a, b, hab, h⟩
    have h0 := h 0
    have h1 := h 1
    norm_num [x, y] at h0 h1
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    exact hab.elim (· ha0) (· hb0)

/-! ### 3. Maclaurin's Inequality, Repaired Equality Condition, and `k = 1` Disproof -/

/-- **Maclaurin's inequality**: for `1 ≤ k ≤ s.card` and nonnegative `x` on `s`, the normalized
`k`-th elementary symmetric mean is at most the arithmetic mean `(∑ i ∈ s, x i) / #s`. -/
theorem maclaurin_ineq_avg {ι : Type*} (s : Finset ι) {k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s.card)
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (s.esymmSum k x / (s.card.choose k : ℝ)) ^ (1 / (k : ℝ)) ≤
      (∑ i ∈ s, x i) / (s.card : ℝ) := by
  simpa using s.maclaurin_ineq_esymmSum_rpow le_rfl hk1 hks hx

/-- **Maclaurin equality characterization** (`2 ≤ k`): for `2 ≤ k ≤ s.card` and nonnegative `x` on
`s`, the normalized `k`-th elementary symmetric mean equals the arithmetic mean if and only if `x`
is constant on `s`. -/
theorem maclaurin_eq_avg_iff {ι : Type*} (s : Finset ι) {k : ℕ} (hk2 : 2 ≤ k) (hks : k ≤ s.card)
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (s.esymmSum k x / (s.card.choose k : ℝ)) ^ (1 / (k : ℝ)) =
        (∑ i ∈ s, x i) / (s.card : ℝ) ↔
      ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hchk_pos : (0 : ℝ) < s.card.choose k := Nat.cast_pos.mpr (Nat.choose_pos hks)
  have hL_nn : 0 ≤ s.esymmSum k x / (s.card.choose k : ℝ) :=
    div_nonneg (s.esymmSum_nonneg k hx) (Nat.cast_nonneg _)
  have hR_nn : 0 ≤ (∑ i ∈ s, x i) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg hx) (Nat.cast_nonneg _)
  have hiff :
      (s.esymmSum k x / (s.card.choose k : ℝ)) ^ (1 / (k : ℝ)) =
          (∑ i ∈ s, x i) / (s.card : ℝ) ↔
        s.esymmSum k x = (s.card.choose k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k := by
    constructor
    · intro h
      have hpow := congrArg (· ^ k) h
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hL_nn, one_div_mul_cancel hk_pos.ne',
        Real.rpow_one, div_eq_iff hchk_pos.ne', mul_comm] at hpow
      exact hpow
    · intro h
      have hdiv : s.esymmSum k x / (s.card.choose k : ℝ) =
          ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k := by
        rw [div_eq_iff hchk_pos.ne', mul_comm]
        exact h
      rw [hdiv, ← Real.rpow_natCast _ k, ← Real.rpow_mul hR_nn, mul_one_div_cancel hk_pos.ne',
        Real.rpow_one]
  exact hiff.trans (s.esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg hk2 hks hx)

/-- **Counterexample to Maclaurin equality forcing equal coordinates at `k = 1`**: on `Fin 2` with
`x = ![0, 1]`, Maclaurin equality holds at `k = 1`, yet `x 0 ≠ x 1`. -/
theorem maclaurin_k_one_counterexample :
    let s : Finset (Fin 2) := Finset.univ
    let x : Fin 2 → ℝ := ![(0 : ℝ), 1]
    (s.esymmSum 1 x / (s.card.choose 1 : ℝ)) ^ (1 / (1 : ℝ)) =
        (∑ i ∈ s, x i) / (s.card : ℝ) ∧
      x 0 ≠ x 1 := by
  intro s x
  simp [s, x, Fin.sum_univ_two]

/-! ### 4. Clique Tensors, Graph Removal, Sós–Straus, and Erdős–Simonovits Stability -/

/-- At `t = 2`, the `2`-clique tensor of `G` coincides entrywise with the adjacency matrix
`G.adjMatrix ℝ`, and the `2`-clique spectral radius equals `G.adjSpectralRadius`. -/
theorem cliqueTensor_two_and_cliqueSpectralRadius_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∀ m : Fin 2 → V, G.cliqueTensor 2 m = G.adjMatrix ℝ (m 0) (m 1)) ∧
      G.cliqueSpectralRadius 2 = G.adjSpectralRadius :=
  ⟨G.cliqueTensor_two_eq_adjMatrix, G.cliqueSpectralRadius_two_eq_adjSpectralRadius⟩

/-- **Clique-counting spectral bound and constant-clique-degree equality**: for `1 ≤ t`,
`#(G.cliqueFinset t) ≤ (|V| / t) * G.cliqueSpectralRadius t`, with equality whenever every vertex
lies in the same number of `t`-cliques. -/
theorem card_cliqueFinset_le_and_eq_of_tCliqueDegree_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    (#(G.cliqueFinset t) : ℝ) ≤ ((Fintype.card V : ℝ) / (t : ℝ)) * G.cliqueSpectralRadius t ∧
      ((∀ u v : V, G.tCliqueDegree t u = G.tCliqueDegree t v) →
        (#(G.cliqueFinset t) : ℝ) =
          ((Fintype.card V : ℝ) / (t : ℝ)) * G.cliqueSpectralRadius t) :=
  ⟨G.card_cliqueFinset_le_div_mul_cliqueSpectralRadius ht,
    G.card_cliqueFinset_eq_div_mul_cliqueSpectralRadius_of_tCliqueDegree_eq ht⟩

/-- **Erdős–Frankl–Rödl clique-removal lemma**: for every finite graph `H` with
`H.chromaticNumber = r + 1` and `ε > 0`, there exists `n₀ > 0` such that every `H`-free finite
graph `G` on `n > n₀` vertices admits a `K_{r+1}`-free spanning subgraph `G' ≤ G` obtained by
deleting strictly fewer than `ε * n ^ 2` edges. -/
theorem erdos_frankl_rodl_removal_of_free.{u, w} {W : Type w} [Finite W] (H : SimpleGraph W)
    (r : ℕ) (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ < Fintype.card V → H.Free G →
        ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
          G' ≤ G ∧ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 ∧
          G'.CliqueFree (r + 1) :=
  exists_cliqueFree_sub_of_free.{u, w} H r hχ hε

/-- **Sós–Straus clique-counting inequality**: for any `K_{r+1}`-free finite graph `G` and
`1 ≤ s ≤ t ≤ r`,
`(#(G.cliqueFinset t) / C(r, t)) ^ (1 / t) ≤ (#(G.cliqueFinset s) / C(r, s)) ^ (1 / s)`. -/
theorem sos_straus_clique_ratio_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (htr : t ≤ r)
    (hG : G.CliqueFree (r + 1)) :
    ((#(G.cliqueFinset t) : ℝ) / (r.choose t : ℝ)) ^ (1 / (t : ℝ)) ≤
      ((#(G.cliqueFinset s) : ℝ) / (r.choose s : ℝ)) ^ (1 / (s : ℝ)) :=
  hG.cliqueFinset_card_div_choose_rpow_le hs hst htr

/-- **Erdős–Simonovits stability theorem**: for every finite graph `H` with
`H.chromaticNumber = r + 1 > 2` and `ε > 0`, there exist `δ > 0` and `n₀ : ℕ` such that every
`H`-free graph `G` on `n ≥ n₀` vertices with `#(G.cliqueFinset 2) ≥ (1 - 1 / r - δ) * n ^ 2 / 2`
lies within `ε * n ^ 2` symmetric-difference edge edits of a copy of `turanGraph n r`. -/
theorem erdos_simonovits_stability_of_free.{u, w} {W : Type w} [Finite W] (H : SimpleGraph W)
    {r : ℕ} (hr : 2 < r + 1) (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V → H.Free G →
        (1 - 1 / (r : ℝ) - δ) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤ (#(G.cliqueFinset 2) : ℝ) →
        ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
          Nonempty (T ≃g turanGraph (Fintype.card V) r) ∧
          (#(G.edgeFinset ∆ T.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨δ, hδ, n₀, hstab⟩ :=
    exists_iso_turanGraph_card_symmDiff_le_of_free_sq.{u, w} H (by omega : 1 ≤ r) hχ hε
  refine ⟨δ, hδ, n₀, fun {V} _ _ G _ hn hfree hC2 ↦ ?_⟩
  rw [G.card_cliqueFinset_two] at hC2
  exact hstab G hn hfree hC2

end Papers.arxiv_2412_19481
