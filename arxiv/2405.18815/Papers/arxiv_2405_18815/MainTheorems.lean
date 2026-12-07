module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Chheda, Ram Goel, Eddie Qiao, "Number
   of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey", arXiv:2405.18815
   (v2), https://arxiv.org/abs/2405.18815. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18815.ZhaoDoubleCover
public import Papers.arxiv_2405_18815.SahLowerBound
public import Papers.arxiv_2405_18815.SahUpperBound
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Top-Level Theorems and Concrete Witnesses for `arXiv:2405.18815v2`

Synthesizes the main results of Chheda–Goel–Qiao (*Number of Independent Sets in Regular and
Irregular Graphs: A 31 Year Journey*, `arXiv:2405.18815v2`), including the resolution of the
Alon–Kahn regular-graph conjecture, Kahn's bipartite regular theorem, Zhao's regular-graph theorem
with its full $K_{d,d}$ equality characterization, the general Sah–Sawhney–Stoner–Zhao upper and
lower bounds (unweighted, single-fugacity, and biweighted bigraph forms), and concrete non-vacuity
and strictness witnesses.

## Main declarations

- **Edge-factor symmetries**: `sahEdgeFactor_one_symm`, `sahEdgeFactor_aeval_symm`,
  `sahEdgeFactor_pow2_symm`.
- **Alon–Kahn conjecture & regular bounds**: `thm_kahn`, `thm_regular`.
- **General upper bounds**: `thm_main`, `thm_main_general`, `thm_sah_main`, `thm_sah_general`,
  `thm_sah_general_with_iso`.
- **General lower bounds**: `thm_sah_lower`, `thm_sah_lower_general`.
- **Non-vacuity & strictness witnesses**: `witness_regular_strict_k3`, `witness_regular_eq_k22`,
  `witness_irregular_p4`, `witness_bigraph_k23`, `witness_with_isolated_k12_sum_k1`,
  `witness_cliques_k3_sum_k2`.
- **Source discrepancy counterexamples**: `errata_main_tex_413_counterexample`,
  `errata_main_tex_414_435_counterexample`, `errata_main_tex_415_counterexample`,
  `errata_main_tex_507_counterexample`.

## Source correspondence

- `main.tex:92-98` (`conj:regular`): `AlonKahnRegularConjecture`,
  `alonKahnRegularConjecture_holds`.
- `main.tex:103-108` (`thm:main`): `thm_main`.
- `main.tex:116-120` (`thm:main-general`): `thm_main_general`.
- `main.tex:129-134` (`thm:Kahn`): `thm_kahn`.
- `main.tex:160-164` (`lemma: Shearer`): `shearer_lemma_bits` (exported from `KahnEntropy`).
- `main.tex:217-224` (`thm:regular`): `thm_regular`.
- `main.tex:232-300` (`lma:bipartite`, `fig:bipartite`): `bipartiteSwapEquiv` and cell-edge
  lemmas (exported from `ZhaoDoubleCover`).
- `main.tex:331-339` (`thm:sah-main`): `thm_sah_main`.
- `main.tex:413-415, 435`: layer-expansion counterexamples `errata_main_tex_413_counterexample`,
  `errata_main_tex_414_435_counterexample`, `errata_main_tex_415_counterexample`.
- `main.tex:461-467` (`thm:sah-lower`): `thm_sah_lower`.
- `main.tex:476-484` (`thm:sah-lower-general`): `thm_sah_lower_general`.
- `main.tex:488-508` (`thm:sah-general`): `thm_sah_general`, repaired `thm_sah_general_with_iso`,
  and `errata_main_tex_507_counterexample`.

## Formalization Notes

Five local discrepancies in `arXiv:2405.18815v2` (`main.tex`) are
repaired in our proofs and explicitly refuted by public counterexamples in `ErrataCounterexamples`:

- `main.tex:413`: drops exponent $1 / (d_u d_v)$ in $j(G)$ (`errata_main_tex_413_counterexample` on
  $K_{1,2}$).
- `main.tex:414, 435`: drop `- 1` on $d_v$ in the $E_2$ term of $j(G - w)$ and inside
  $i(K_{d_u, d_v})$ of the derived inequality (`errata_main_tex_414_435_counterexample` on $P_4$
  with $w = 1$; repaired at `main.tex:442`).
- `main.tex:415`: places `+` on $d_u$ ($u \in V_3$) rather than $d_v$ ($v \in V_2$) and drops `+`
  in $1 / (d_u d_v)$ (`errata_main_tex_415_counterexample` on $P_6$ with $w = 1$).
- `main.tex:507`: claims `thm:sah-general` extends to all bigraphs via a factor
  $2^{\mathrm{iso}(G)}$ instead of $(1 + \lambda)^{\mathrm{iso}_A(G)}
  (1 + \mu)^{\mathrm{iso}_B(G)}$ (`errata_main_tex_507_counterexample` on $K_{1,2} \oplus K_1$
  with $(\lambda, \mu) = (2, 1)$; sharp repair in `thm_sah_general_with_iso`).

See `README.md#formalization-notes` for details.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_18815

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Regular-Graph Theorems (`thm:Kahn` and `thm:regular`) -/

section RegularMainTheorems

/-- Symmetry of the unweighted $K_{d_u,d_v}$ edge factor under swapping endpoints. -/
lemma sahEdgeFactor_one_symm {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (u v : V) :
    ((completeBipartiteGraph (Fin (G.degree u)) (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
        (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))) =
      ((completeBipartiteGraph (Fin (G.degree v))
          (Fin (G.degree u))).merrifieldSimmonsIndex : ℝ) ^
        (1 / ((G.degree v : ℝ) * (G.degree u : ℝ))) := by
  rw [← sahEdgeFactor_one_eq_merrifieldSimmonsIndex,
    ← sahEdgeFactor_one_eq_merrifieldSimmonsIndex, sahEdgeFactor_comm]

/-- Symmetry of the $\lambda$-weighted $K_{d_u,d_v}$ edge factor under swapping endpoints. -/
lemma sahEdgeFactor_aeval_symm {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (lam : ℝ)
    (u v : V) :
    (Polynomial.aeval lam
        (completeBipartiteGraph (Fin (G.degree u)) (Fin (G.degree v))).independencePolynomial) ^
        (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))) =
      (Polynomial.aeval lam
        (completeBipartiteGraph (Fin (G.degree v)) (Fin (G.degree u))).independencePolynomial) ^
        (1 / ((G.degree v : ℝ) * (G.degree u : ℝ))) := by
  rw [← sahEdgeFactor_eq_aeval_independencePolynomial,
    ← sahEdgeFactor_eq_aeval_independencePolynomial, sahEdgeFactor_comm]

/-- Symmetry of $(2^{d_u} + 2^{d_v} - 1)^{1/(d_u d_v)}$ under swapping endpoints. -/
lemma sahEdgeFactor_pow2_symm {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (u v : V) :
    ((2 : ℝ) ^ G.degree u + (2 : ℝ) ^ G.degree v - 1) ^
        (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))) =
      ((2 : ℝ) ^ G.degree v + (2 : ℝ) ^ G.degree u - 1) ^
        (1 / ((G.degree v : ℝ) * (G.degree u : ℝ))) := by
  rw [← sahEdgeFactor_one, ← sahEdgeFactor_one, sahEdgeFactor_comm]

/-- **Zhao's Regular Graph Theorem** (`thm:regular`, `main.tex:217-224`): for any finite
`d`-regular graph `G` (`0 < d`), $i(G) \le i(K_{d,d})^{|V|/(2d)} = (2^{d+1}-1)^{|V|/(2d)}$,
with equality if and only if $G$ is a disjoint union of copies of $K_{d,d}$. -/
theorem thm_regular {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
        ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
          ((Fintype.card V : ℝ) / (2 * (d : ℝ))) ∧
      ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
          ((Fintype.card V : ℝ) / (2 * (d : ℝ))) =
        ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) ∧
      ((G.merrifieldSimmonsIndex : ℝ) =
          ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) ↔
        IsDisjointUnionOfKdd G d) := by
  have heq_base :
      ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
          ((Fintype.card V : ℝ) / (2 * (d : ℝ))) =
        ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
    rw [merrifieldSimmonsIndex_completeBipartiteGraph,
      Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  refine ⟨zhao_regular_le hd hreg, heq_base,
    ⟨fun heq ↦ ?_, zhao_regular_eq_of_isDisjointUnionOfKdd hd⟩⟩
  have hno : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg v]; exact hd
  have hsah := (sah_main_no_iso hno).2
  rw [sahUpperProd_regular hd hreg, isDisjointUnionOfCompleteBipartite_iff_kdd hd hreg] at hsah
  exact hsah.mp heq

/-- **Kahn's Bipartite Regular Graph Theorem** (`thm:Kahn`, `main.tex:129-134`): for every finite
`d`-regular (`0 < d`) bipartite graph `G`, $i(G) \le (2^{d+1} - 1)^{|V| / (2d)}$, with equality
if and only if $G$ is a disjoint union of copies of $K_{d,d}$. -/
theorem thm_kahn {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
        ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) ∧
      (IsDisjointUnionOfKdd G d →
        (G.merrifieldSimmonsIndex : ℝ) =
          ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ)))) ∧
      ((G.merrifieldSimmonsIndex : ℝ) =
          ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) ↔
        IsDisjointUnionOfKdd G d) :=
  ⟨kahn_bipartite_regular_le hd hreg hbip,
    kahn_bipartite_regular_eq_of_isDisjointUnionOfKdd hd, (thm_regular hd hreg).2.2⟩

end RegularMainTheorems

/-! ### 2. Sah–Sawhney–Stoner–Zhao Upper Bounds -/

section IrregularUpperMainTheorems

private lemma sahUpperProd_one_eq_ms_prod {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] [Fintype G.edgeSet] :
    sahUpperProd G 1 =
      ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
          ((completeBipartiteGraph (Fin (G.degree u)) (Fin (G.degree v))).merrifieldSimmonsIndex :
              ℝ) ^
            (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
          sahEdgeFactor_one_symm G⟩ e := by
  rw [sahUpperProd_eq_prod_degree G 1]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e with | h u v =>
  exact sahEdgeFactor_one_eq_merrifieldSimmonsIndex (G.degree u) (G.degree v)

private lemma sahUpperProd_one_eq_pow2_prod {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] [Fintype G.edgeSet] :
    sahUpperProd G 1 =
      ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
          ((2 : ℝ) ^ G.degree u + (2 : ℝ) ^ G.degree v - 1) ^
            (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
          sahEdgeFactor_pow2_symm G⟩ e := by
  rw [sahUpperProd_eq_prod_degree G 1]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e with | h u v =>
  exact sahEdgeFactor_one (G.degree u) (G.degree v)

private lemma sahUpperProd_eq_aeval_prod {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] [Fintype G.edgeSet] (lam : ℝ) :
    sahUpperProd G lam =
      ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
          (Polynomial.aeval lam
            (completeBipartiteGraph (Fin (G.degree u)) (Fin (G.degree v))).independencePolynomial)
              ^
            (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
          sahEdgeFactor_aeval_symm G lam⟩ e := by
  rw [sahUpperProd_eq_prod_degree G lam]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e with | h u v =>
  exact sahEdgeFactor_eq_aeval_independencePolynomial lam (G.degree u) (G.degree v)

/-- **Sah–Sawhney–Stoner–Zhao Main Theorem without Isolated Vertices** (`thm:main`,
`main.tex:103-108`): for any finite graph `G` with `isolatedCount G = 0`,
$i(G) \le \prod_{uv \in E(G)} i(K_{d_u, d_v})^{1/(d_u d_v)}$, with equality if and only if $G$ is
a disjoint union of complete bipartite graphs. -/
theorem thm_main {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] (hno : isolatedCount G = 0) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
        ∏ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦
            ((completeBipartiteGraph (Fin (G.degree u))
                (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
              (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
            sahEdgeFactor_one_symm G⟩ e ∧
      ((G.merrifieldSimmonsIndex : ℝ) =
          ∏ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦
              ((completeBipartiteGraph (Fin (G.degree u))
                  (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
                (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
              sahEdgeFactor_one_symm G⟩ e ↔
        IsDisjointUnionOfCompleteBipartite G) := by
  rw [← sahUpperProd_one_eq_ms_prod G]
  exact sah_main_no_iso ((isolatedCount_eq_zero_iff G).mp hno)

/-- **General-Fugacity Sah–Sawhney–Stoner–Zhao Theorem** (`thm:main-general`, `main.tex:116-120`):
for any finite graph `G` without isolated vertices and `lam > 0`,
$P_G(\lambda) \le \prod_{uv \in E(G)} P_{K_{d_u, d_v}}(\lambda)^{1/(d_u d_v)}$, with equality if
and only if $G$ is a disjoint union of complete bipartite graphs. -/
theorem thm_main_general {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] (hno : isolatedCount G = 0) {lam : ℝ} (hlam : 0 < lam) :
    Polynomial.aeval lam G.independencePolynomial ≤
        ∏ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦
            (Polynomial.aeval lam
              (completeBipartiteGraph (Fin (G.degree u))
                  (Fin (G.degree v))).independencePolynomial) ^
              (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
            sahEdgeFactor_aeval_symm G lam⟩ e ∧
      (Polynomial.aeval lam G.independencePolynomial =
          ∏ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦
              (Polynomial.aeval lam
                (completeBipartiteGraph (Fin (G.degree u))
                    (Fin (G.degree v))).independencePolynomial) ^
                (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
              sahEdgeFactor_aeval_symm G lam⟩ e ↔
        IsDisjointUnionOfCompleteBipartite G) := by
  rw [← sahUpperProd_eq_aeval_prod G lam]
  exact sah_main_general ((isolatedCount_eq_zero_iff G).mp hno) hlam

/-- **Sah–Sawhney–Stoner–Zhao Main Theorem with Isolated Vertices** (`thm:sah-main`,
`main.tex:331-339`): for every finite graph `G`,
$i(G) \le 2^{\mathrm{iso}(G)} \prod_{uv \in E(G)} i(K_{d_u, d_v})^{1/(d_u d_v)}
= 2^{\mathrm{iso}(G)} \prod_{uv \in E(G)} (2^{d_u} + 2^{d_v} - 1)^{1/(d_u d_v)}$, with equality if
and only if $G$ is a disjoint union of complete bipartite graphs and isolated vertices. -/
theorem thm_sah_main {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    [Fintype G.edgeSet] :
    (G.merrifieldSimmonsIndex : ℝ) ≤
        (2 : ℝ) ^ isolatedCount G *
          ∏ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦
              ((completeBipartiteGraph (Fin (G.degree u))
                  (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
                (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
              sahEdgeFactor_one_symm G⟩ e ∧
      ((2 : ℝ) ^ isolatedCount G *
          ∏ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦
              ((completeBipartiteGraph (Fin (G.degree u))
                  (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
                (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
              sahEdgeFactor_one_symm G⟩ e =
        (2 : ℝ) ^ isolatedCount G *
          ∏ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦
              ((2 : ℝ) ^ G.degree u + (2 : ℝ) ^ G.degree v - 1) ^
                (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
              sahEdgeFactor_pow2_symm G⟩ e) ∧
      ((G.merrifieldSimmonsIndex : ℝ) =
          (2 : ℝ) ^ isolatedCount G *
            ∏ e ∈ G.edgeFinset,
              Sym2.lift ⟨fun u v ↦
                ((2 : ℝ) ^ G.degree u + (2 : ℝ) ^ G.degree v - 1) ^
                  (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
                sahEdgeFactor_pow2_symm G⟩ e ↔
        IsDisjointUnionOfCompleteBipartiteOrIsolated G) := by
  rw [← sahUpperProd_one_eq_ms_prod G, ← sahUpperProd_one_eq_pow2_prod G, ← sahUpperWithIso_def]
  exact ⟨(sah_main G).1, rfl, (sah_main G).2⟩

/-- **Sah–Sawhney–Stoner–Zhao Biweighted Bigraph Theorem** (`thm:sah-general`, `main.tex:497-505`):
for any bigraph `G` with parts `(A, B)` covering `V` and no isolated vertices, and `0 < lam, mu`,
$P_G(\lambda, \mu) \le \prod_{uv \in E, u \in A, v \in B}
((1 + \lambda)^{d_v} + (1 + \mu)^{d_u} - 1)^{1/(d_u d_v)}$, with equality if and only if $G$ is a
disjoint union of complete bipartite graphs. -/
theorem thm_sah_general {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {A B : Set V} (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ)
    (hno : isolatedCount G = 0) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    biweightedIndepSum G A B lam mu ≤
        (by
          classical
          exact ∏ p ∈ (Finset.univ : Finset (V × V)).filter
              (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2),
            ((1 + lam) ^ G.degree p.2 + (1 + mu) ^ G.degree p.1 - 1) ^
              (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))) ∧
      (biweightedIndepSum G A B lam mu =
          (by
            classical
            exact ∏ p ∈ (Finset.univ : Finset (V × V)).filter
                (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2),
              ((1 + lam) ^ G.degree p.2 + (1 + mu) ^ G.degree p.1 - 1) ^
                (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))) ↔
        IsDisjointUnionOfCompleteBipartite G) := by
  rw [← bigraphUpperProd_eq_prod_directed hbip lam mu]
  exact sah_general hbip hcov ((isolatedCount_eq_zero_iff G).mp hno) hlam hmu

/-- Sharp repaired extension of `thm_sah_general` to arbitrary bigraphs including isolated
vertices (`main.tex:507`), replacing the literal $2^{\mathrm{iso}(G)}$ factor (refuted at
$(\lambda, \mu) \ne (1, 1)$ by `errata_main_tex_507_counterexample`) with
$(1 + \lambda)^{\mathrm{iso}_A(G)} (1 + \mu)^{\mathrm{iso}_B(G)}$ (`bigraphUpperWithIso`). -/
theorem thm_sah_general_with_iso {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    biweightedIndepSum G A B lam mu ≤ bigraphUpperWithIso G A B lam mu ∧
      (biweightedIndepSum G A B lam mu = bigraphUpperWithIso G A B lam mu ↔
        IsDisjointUnionOfCompleteBipartiteOrIsolated G) :=
  bigraph_upper_with_iso hbip hcov hlam hmu

end IrregularUpperMainTheorems

/-! ### 3. Sah–Sawhney–Stoner–Zhao Lower Bounds (`thm:sah-lower` and `thm:sah-lower-general`) -/

section LowerMainTheorems

/-- **Sah–Sawhney–Stoner–Zhao Unweighted Lower Bound** (`thm:sah-lower`, `main.tex:461-467`):
for every finite graph `G`, $i(G) \ge \prod_{v \in V(G)} (d_v + 2)^{1/(d_v + 1)}$, with equality
if and only if $G$ is a disjoint union of cliques. -/
theorem thm_sah_lower {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    ∏ v : V, ((G.degree v : ℝ) + 2) ^ (1 / ((G.degree v : ℝ) + 1)) ≤
        (G.merrifieldSimmonsIndex : ℝ) ∧
      ((G.merrifieldSimmonsIndex : ℝ) =
          ∏ v : V, ((G.degree v : ℝ) + 2) ^ (1 / ((G.degree v : ℝ) + 1)) ↔
        IsDisjointUnionOfCliques G) :=
  ⟨sah_lower_prod_degree G, sah_lower_prod_degree_eq_iff G⟩

/-- **Sah–Sawhney–Stoner–Zhao Weighted Lower Bound** (`thm:sah-lower-general`, `main.tex:476-484`):
for every finite graph `G` and `lam > 0`,
$P_G(\lambda) \ge \prod_{v \in V(G)} ((d_v + 1)\lambda + 1)^{1/(d_v + 1)}$, with equality if and
only if $G$ is a disjoint union of cliques. -/
theorem thm_sah_lower_general {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {lam : ℝ} (hlam : 0 < lam) :
    ∏ v : V, (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1)) ≤
        Polynomial.aeval lam G.independencePolynomial ∧
      (Polynomial.aeval lam G.independencePolynomial =
          ∏ v : V, (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1)) ↔
        IsDisjointUnionOfCliques G) :=
  ⟨sah_lower_general_prod_degree G hlam, sah_lower_general_prod_degree_eq_iff G hlam⟩

end LowerMainTheorems

/-! ### 4. Concrete Non-Vacuity and Strictness Witnesses -/

section Witnesses

private lemma eq_top_of_connected_isDisjointUnionOfCliques {U : Type*} {H : SimpleGraph U}
    (hconn : H.Connected) (hclq : IsDisjointUnionOfCliques H) : H = ⊤ := by
  rw [isDisjointUnionOfCliques_iff] at hclq
  ext u v
  refine ⟨fun h ↦ H.ne_of_adj h, fun hne ↦ ?_⟩
  exact hclq (H.connectedComponentMk u) ConnectedComponent.connectedComponentMk_mem
    ((ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr
      (hconn.preconnected v u))) hne

/-- Regular non-bipartite strictness witness on $K_3$ (`⊤ : SimpleGraph (Fin 3)`): $K_3$ is
`2`-regular and satisfies $i(K_3) = 4 < 7^{3/4} = i(K_{2,2})^{3/(2 \cdot 2)}$. -/
theorem witness_regular_strict_k3 :
    (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex = 4 ∧
      ((⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex : ℝ) <
        ((completeBipartiteGraph (Fin 2) (Fin 2)).merrifieldSimmonsIndex : ℝ) ^
          ((Fintype.card (Fin 3) : ℝ) / (2 * (2 : ℝ))) ∧
      ¬ IsDisjointUnionOfKdd (⊤ : SimpleGraph (Fin 3)) 2 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by
    fin_cases v <;> decide
  have hms : (⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex = 4 := by simp
  have hle := (thm_regular (by decide : 0 < 2) hreg).1
  have heq_iff := (thm_regular (by decide : 0 < 2) hreg).2.2
  have hnot_kdd : ¬ IsDisjointUnionOfKdd (⊤ : SimpleGraph (Fin 3)) 2 := fun hkdd ↦ by
    have hbip := isBipartite_of_isDisjointUnionOfKdd hkdd
    obtain ⟨c⟩ := hbip
    have h01 : c 0 ≠ c 1 := c.valid (by decide)
    have h12 : c 1 ≠ c 2 := c.valid (by decide)
    have h02 : c 0 ≠ c 2 := c.valid (by decide)
    revert h01 h12 h02
    rcases c 0 with ⟨_ | _, _⟩ <;> rcases c 1 with ⟨_ | _, _⟩ <;> rcases c 2 with ⟨_ | _, _⟩ <;>
      omega
  have hne : ((⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex : ℝ) ≠
      ((completeBipartiteGraph (Fin 2) (Fin 2)).merrifieldSimmonsIndex : ℝ) ^
        ((Fintype.card (Fin 3) : ℝ) / (2 * (2 : ℝ))) := by
    intro h
    have h2 : ((⊤ : SimpleGraph (Fin 3)).merrifieldSimmonsIndex : ℝ) =
        ((2 : ℝ) ^ (2 + 1) - 1) ^ ((Fintype.card (Fin 3) : ℝ) / (2 * ((2 : ℕ) : ℝ))) := by
      simpa using h.trans (thm_regular (by decide : 0 < 2) hreg).2.1
    exact hnot_kdd (heq_iff.mp h2)
  exact ⟨hreg, hms, lt_of_le_of_ne hle hne, hnot_kdd⟩

/-- Regular bipartite equality witness on $K_{2,2}$: `2`-regular, $i(K_{2,2}) = 7$, and
`IsDisjointUnionOfKdd` holds. -/
theorem witness_regular_eq_k22 :
    (∀ [(completeBipartiteGraph (Fin 2) (Fin 2)).LocallyFinite],
        (completeBipartiteGraph (Fin 2) (Fin 2)).IsRegularOfDegree 2) ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).merrifieldSimmonsIndex = 7 ∧
      ((completeBipartiteGraph (Fin 2) (Fin 2)).merrifieldSimmonsIndex : ℝ) =
        ((2 : ℝ) ^ (2 + 1) - 1) ^
          ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / (2 * (2 : ℝ))) ∧
      IsDisjointUnionOfKdd (completeBipartiteGraph (Fin 2) (Fin 2)) 2 := by
  classical
  have hreg : (completeBipartiteGraph (Fin 2) (Fin 2)).IsRegularOfDegree 2 :=
    isRegularOfDegree_completeBipartiteGraph 2
  have hreg' : ∀ [(completeBipartiteGraph (Fin 2) (Fin 2)).LocallyFinite],
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsRegularOfDegree 2 := by
    intro _
    exact isRegularOfDegree_completeBipartiteGraph 2
  have hms : (completeBipartiteGraph (Fin 2) (Fin 2)).merrifieldSimmonsIndex = 7 := by simp
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / (2 * (2 : ℝ)) = 1 := by norm_num
  refine ⟨hreg', hms, ?_, ?_⟩
  · rw [hms, hcard, Real.rpow_one]; norm_num
  · refine (thm_regular (by decide : 0 < 2) hreg).2.2.mp ?_
    have hcard' : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hms, hcard', Real.rpow_one]; norm_num

/-- Irregular connected strictness witness on the 4-vertex path $P_4$ (`SimpleGraph.pathGraph 4`):
no isolated vertices, $i(P_4) = 8$, and BOTH `thm_main` and `thm_sah_lower` hold with strict
inequality: $\mathrm{sahLowerProd}(P_4, 1) < 8 < \mathrm{sahUpperProd}(P_4, 1)$. -/
theorem witness_irregular_p4 :
    isolatedCount (pathGraph 4) = 0 ∧
      (pathGraph 4).merrifieldSimmonsIndex = 8 ∧
      sahLowerProd (pathGraph 4) 1 < ((pathGraph 4).merrifieldSimmonsIndex : ℝ) ∧
      ((pathGraph 4).merrifieldSimmonsIndex : ℝ) < sahUpperProd (pathGraph 4) 1 ∧
      ¬ IsDisjointUnionOfCompleteBipartite (pathGraph 4) ∧
      ¬ IsDisjointUnionOfCliques (pathGraph 4) := by
  have hdeg0 : (pathGraph 4).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 4).degree 2 = 2 := by decide
  have hdeg3 : (pathGraph 4).degree 3 = 1 := by decide
  have hno_deg : ∀ v : Fin 4, 0 < (pathGraph 4).degree v := fun v ↦ by
    fin_cases v <;> simp [hdeg0, hdeg1, hdeg2, hdeg3]
  have hiso : isolatedCount (pathGraph 4) = 0 :=
    (isolatedCount_eq_zero_iff (pathGraph 4)).mpr hno_deg
  have hms : (pathGraph 4).merrifieldSimmonsIndex = 8 := by
    classical
    rw [merrifieldSimmonsIndex_def]
    have heq : (pathGraph 4).indepFinsets = (Finset.univ : Finset (Fin 4)).powerset.filter
        (fun I : Finset (Fin 4) ↦ ∀ a ∈ I, ∀ b ∈ I, ¬ (pathGraph 4).Adj a b) := by
      ext I
      simp only [mem_indepFinsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      exact ⟨fun h a ha b hb hadj ↦ h ha hb ((pathGraph 4).ne_of_adj hadj) hadj,
        fun h a ha b hb _ hadj ↦ h a ha b hb hadj⟩
    rw [heq]
    decide
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hnot_clq : ¬ IsDisjointUnionOfCliques (pathGraph 4) := fun hclq ↦ by
    have htop := eq_top_of_connected_isDisjointUnionOfCliques hconn hclq
    have hadj : (pathGraph 4).Adj 0 2 := by rw [htop]; simp
    revert hadj; decide
  classical
  have hnot_cb : ¬ IsDisjointUnionOfCompleteBipartite (pathGraph 4) := fun hcb ↦ by
    have hcomp := (isDisjointUnionOfCompleteBipartite_iff.mp hcb)
      ((pathGraph 4).connectedComponentMk 0)
    rcases hcomp with ⟨a, b, ha, hb, ⟨e⟩⟩
    have hcardC : Fintype.card ((pathGraph 4).connectedComponentMk 0) = 4 := by
      have hall : ∀ v : Fin 4, v ∈ (pathGraph 4).connectedComponentMk 0 := fun v ↦
        (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.eq.mpr (hconn.preconnected v 0))
      rw [Fintype.card_subtype, Finset.filter_eq_self.mpr (fun v _ ↦ hall v), Finset.card_univ,
        Fintype.card_fin]
    have hab : a + b = 4 := by
      have hc := Fintype.card_congr e.toEquiv
      rw [hcardC, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
      exact hc.symm
    have h01 : a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 2 ∨ a = 3 ∧ b = 1 := by omega
    have hdeg_e : ∀ x : (pathGraph 4).connectedComponentMk 0,
        (completeBipartiteGraph (Fin a) (Fin b)).degree (e x) =
          (pathGraph 4).degree x.1 := fun x ↦ by
      rw [e.degree_eq x, degree_toSimpleGraph]
    have hmem0 : (0 : Fin 4) ∈ (pathGraph 4).connectedComponentMk 0 :=
      ConnectedComponent.connectedComponentMk_mem
    have hmem1 : (1 : Fin 4) ∈ (pathGraph 4).connectedComponentMk 0 :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq.mpr (hconn.preconnected 1 0))
    have h0' := hdeg_e ⟨0, hmem0⟩
    have h1' := hdeg_e ⟨1, hmem1⟩
    rw [hdeg0] at h0'; rw [hdeg1] at h1'
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases he1 : e ⟨1, hmem1⟩ with i | j <;> rw [he1] at h1'
      · rw [degree_completeBipartiteGraph_inl] at h1'; omega
      · rw [degree_completeBipartiteGraph_inr] at h1'; omega
    · rcases he0 : e ⟨0, hmem0⟩ with i | j <;> rw [he0] at h0'
      · rw [degree_completeBipartiteGraph_inl] at h0'; omega
      · rw [degree_completeBipartiteGraph_inr] at h0'; omega
    · rcases he1 : e ⟨1, hmem1⟩ with i | j <;> rw [he1] at h1'
      · rw [degree_completeBipartiteGraph_inl] at h1'; omega
      · rw [degree_completeBipartiteGraph_inr] at h1'; omega
  have hlow := sah_lower (pathGraph 4)
  have hup := sah_main_no_iso hno_deg
  have hlow_lt : sahLowerProd (pathGraph 4) 1 < ((pathGraph 4).merrifieldSimmonsIndex : ℝ) :=
    lt_of_le_of_ne hlow.1 (fun h ↦ hnot_clq (hlow.2.mp h.symm))
  have hup_lt : ((pathGraph 4).merrifieldSimmonsIndex : ℝ) < sahUpperProd (pathGraph 4) 1 :=
    lt_of_le_of_ne hup.1 (fun h ↦ hnot_cb (hup.2.mp h))
  exact ⟨hiso, hms, hlow_lt, hup_lt, hnot_cb, hnot_clq⟩

/-- Unbalanced biweighted bigraph witness on $K_{2,3}$ with $(\lambda, \mu) = (1, 2)$:
$P_{K_{2,3}}(1, 2) = 2^2 + 3^3 - 1 = 30$, achieving equality in `thm_sah_general`. -/
theorem witness_bigraph_k23 :
    let K := completeBipartiteGraph (Fin 2) (Fin 3)
    let A : Set (Fin 2 ⊕ Fin 3) := Set.range Sum.inl
    let B : Set (Fin 2 ⊕ Fin 3) := Set.range Sum.inr
    K.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧ isolatedCount K = 0 ∧
      biweightedIndepSum K A B 1 2 = 30 ∧
      bigraphUpperProd K A B 1 2 = 30 ∧
      IsDisjointUnionOfCompleteBipartite K := by
  intro K A B
  classical
  have hbip : K.IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; simp at hj
    · rintro (i | j) (i' | j') hadj <;> simp [K, A, B] at hadj ⊢
  have hcov : A ∪ B = Set.univ := by
    ext x; rcases x with i | j <;> simp [A, B]
  have hno_deg : ∀ x : Fin 2 ⊕ Fin 3, 0 < K.degree x := fun x ↦ by
    rcases x with i | j
    · rw [degree_completeBipartiteGraph_inl]; decide
    · rw [degree_completeBipartiteGraph_inr]; decide
  have hiso : isolatedCount K = 0 := (isolatedCount_eq_zero_iff K).mpr hno_deg
  have hbw : biweightedIndepSum K A B 1 2 = 30 := by
    rw [biweightedIndepSum_completeBipartiteGraph_unbalanced]; norm_num
  have hup : bigraphUpperProd K A B 1 2 = 30 := by
    rw [bigraphUpperProd_completeBipartiteGraph (by decide) (by decide) 1 2 zero_le_one
      (by norm_num)]
    norm_num
  exact ⟨hbip, hcov, hiso, hbw, hup,
    (sah_general hbip hcov hno_deg zero_lt_one (by norm_num)).2.mp (hbw.trans hup.symm)⟩

/-- Isolated-vertex equality witness on $K_{1,2} \oplus K_1$: $\mathrm{iso} = 1$,
$i(K_{1,2} \oplus K_1) = 10 = \mathrm{sahUpperWithIso}(K_{1,2} \oplus K_1)$, and
`IsDisjointUnionOfCompleteBipartiteOrIsolated` holds while `IsDisjointUnionOfCompleteBipartite`
fails. -/
theorem witness_with_isolated_k12_sum_k1 :
    let G := completeBipartiteGraph (Fin 1) (Fin 2) ⊕g (⊤ : SimpleGraph (Fin 1))
    isolatedCount G = 1 ∧
      G.merrifieldSimmonsIndex = 10 ∧
      (G.merrifieldSimmonsIndex : ℝ) = sahUpperWithIso G ∧
      IsDisjointUnionOfCompleteBipartiteOrIsolated G ∧
      ¬ IsDisjointUnionOfCompleteBipartite G := by
  intro G
  classical
  have hiso : isolatedCount G = 1 := by
    have hd : ∀ x : (Fin 1 ⊕ Fin 2) ⊕ Fin 1,
        G.neighborSet x = ∅ ↔ ∃ y : Fin 1, x = Sum.inr y := fun x ↦ by
      rcases x with (i | j) | y
      · simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet, reduceCtorEq, exists_false,
          iff_false, not_forall, not_not]
        exact ⟨Sum.inl (Sum.inr 0), by simp [G]⟩
      · simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet, reduceCtorEq, exists_false,
          iff_false, not_forall, not_not]
        exact ⟨Sum.inl (Sum.inl 0), by simp [G]⟩
      · simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet]
        refine ⟨fun _ ↦ ⟨y, rfl⟩, fun _ x hadj ↦ ?_⟩
        rcases x with (i | j) | z
        · exact not_adj_sum_inl_inr (Sum.inl i) y hadj.symm
        · exact not_adj_sum_inl_inr (Sum.inr j) y hadj.symm
        · exact (sum_adj_inr.mp hadj) (Subsingleton.elim y z)
    rw [isolatedCount_def]
    have hf : Finset.univ.filter (fun x : (Fin 1 ⊕ Fin 2) ⊕ Fin 1 ↦ G.neighborSet x = ∅) =
        {Sum.inr 0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hd]
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ congrArg Sum.inr (Subsingleton.elim y 0), fun h ↦ ⟨0, h⟩⟩
    rw [hf, Finset.card_singleton]
  have hms : G.merrifieldSimmonsIndex = 10 := by
    rw [merrifieldSimmonsIndex_disjointSum,
      merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced,
      merrifieldSimmonsIndex_top, Fintype.card_fin]
    norm_num
  have hup : sahUpperWithIso G = 10 := by
    have hadj : ∀ e : Sym2 ((Fin 1 ⊕ Fin 2) ⊕ Fin 1), e ∈ G.edgeSet →
        ∃ u v, e = s(Sum.inl u, Sum.inl v) ∧ (completeBipartiteGraph (Fin 1) (Fin 2)).Adj u v :=
      fun e he ↦ by
        induction e with | h x y =>
        have hxy : G.Adj x y := he
        rcases x with x | x <;> rcases y with y | y
        · exact ⟨x, y, rfl, sum_adj_inl.mp hxy⟩
        · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
            (H := (⊤ : SimpleGraph (Fin 1))) x y hxy)
        · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
            (H := (⊤ : SimpleGraph (Fin 1))) y x hxy.symm)
        · exact False.elim ((sum_adj_inr.mp hxy) (Subsingleton.elim x y))
    have hK12 : sahUpperProd (completeBipartiteGraph (Fin 1) (Fin 2)) 1 = 5 := by
      rw [sahUpperProd_completeBipartiteGraph (by decide) (by decide) zero_le_one]
      norm_num
    have hdegG : ∀ u : Fin 1 ⊕ Fin 2,
        Nat.card (G.neighborSet (Sum.inl u)) =
          Nat.card ((completeBipartiteGraph (Fin 1) (Fin 2)).neighborSet u) := fun u ↦
      Nat.card_congr
        { toFun := fun ⟨x, hx⟩ ↦
            match x, hx with
            | .inl v, hv => ⟨v, sum_adj_inl.mp (show G.Adj (.inl u) (.inl v) from hv)⟩
            | .inr v, hv => False.elim (not_adj_sum_inl_inr
                (G := completeBipartiteGraph (Fin 1) (Fin 2)) (H := (⊤ : SimpleGraph (Fin 1)))
                u v hv)
          invFun := fun ⟨v, hv⟩ ↦
            ⟨.inl v, (G.mem_neighborSet _ _).mpr (sum_adj_inl.mpr hv)⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            rcases x with v | v
            · rfl
            · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
                (H := (⊤ : SimpleGraph (Fin 1))) u v hx)
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hprodG : sahUpperProd G 1 =
        sahUpperProd (completeBipartiteGraph (Fin 1) (Fin 2)) 1 := by
      have hmem : ∀ (inst : Fintype G.edgeSet) (e : Sym2 ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)),
          e ∈ @SimpleGraph.edgeFinset _ G inst → e ∈ G.edgeSet := fun inst e h ↦
        (@Set.mem_toFinset _ G.edgeSet inst e).mp h
      have hmem_mpr : ∀ (inst : Fintype G.edgeSet) {x y : (Fin 1 ⊕ Fin 2) ⊕ Fin 1},
          G.Adj x y → s(x, y) ∈ @SimpleGraph.edgeFinset _ G inst := fun inst _ _ h ↦
        (@Set.mem_toFinset _ G.edgeSet inst _).mpr h
      rw [sahUpperProd_def, sahUpperProd_def]
      refine Finset.prod_bij (fun e _ ↦ Sym2.map (Sum.elim id (fun _ ↦ Sum.inl 0)) e)
        ?_ ?_ ?_ ?_
      · intro e he
        rcases hadj e (hmem _ e he) with ⟨u, v, rfl, huv⟩
        exact Set.mem_toFinset.mpr huv
      · intro e₁ he₁ e₂ he₂ heq
        rcases hadj e₁ (hmem _ e₁ he₁) with ⟨u₁, v₁, rfl, _⟩
        rcases hadj e₂ (hmem _ e₂ he₂) with ⟨u₂, v₂, rfl, _⟩
        simp only [Sym2.map_mk, Sum.elim_inl, id_eq] at heq
        simpa only [Sym2.map_mk] using congrArg (Sym2.map Sum.inl) heq
      · intro e he
        induction e with | h u v =>
        have huv : (completeBipartiteGraph (Fin 1) (Fin 2)).Adj u v := Set.mem_toFinset.mp he
        exact ⟨s(Sum.inl u, Sum.inl v),
          hmem_mpr _ (show G.Adj (Sum.inl u) (Sum.inl v) from sum_adj_inl.mpr huv), rfl⟩
      · intro e he
        rcases hadj e (hmem _ e he) with ⟨u, v, rfl, _⟩
        change sahEdgeFactor 1 (Nat.card (G.neighborSet (Sum.inl u)))
            (Nat.card (G.neighborSet (Sum.inl v))) =
          sahEdgeFactor 1 (Nat.card ((completeBipartiteGraph (Fin 1) (Fin 2)).neighborSet u))
            (Nat.card ((completeBipartiteGraph (Fin 1) (Fin 2)).neighborSet v))
        rw [hdegG u, hdegG v]
    rw [sahUpperWithIso_def, hiso, hprodG, hK12]
    norm_num
  have heq : (G.merrifieldSimmonsIndex : ℝ) = sahUpperWithIso G := by
    rw [hms, hup]; norm_num
  have hnot_cb : ¬ IsDisjointUnionOfCompleteBipartite G := fun hcb ↦ by
    have hiso0 : isolatedCount G = 0 := by
      rw [isolatedCount_eq_zero_iff]
      intro x
      let C := G.connectedComponentMk x
      obtain ⟨a, b, ha, hb, ⟨e⟩⟩ := isDisjointUnionOfCompleteBipartite_iff.mp hcb C
      have hx : x ∈ C := ConnectedComponent.connectedComponentMk_mem
      rw [← degree_toSimpleGraph C ⟨x, hx⟩, ← e.degree_eq ⟨x, hx⟩]
      rcases e ⟨x, hx⟩ with i | j
      · rw [degree_completeBipartiteGraph_inl]; exact hb
      · rw [degree_completeBipartiteGraph_inr]; exact ha
    omega
  exact ⟨hiso, hms, heq, (sah_main G).2.mp heq, hnot_cb⟩

/-- Disconnected clique equality witness on $K_3 \oplus K_2$: `IsDisjointUnionOfCliques` holds and
$i(K_3 \oplus K_2) = 12 = \mathrm{sahLowerProd}(K_3 \oplus K_2, 1)$. -/
theorem witness_cliques_k3_sum_k2 :
    let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))
    G.merrifieldSimmonsIndex = 12 ∧
      (G.merrifieldSimmonsIndex : ℝ) = sahLowerProd G 1 ∧
      IsDisjointUnionOfCliques G := by
  intro G
  have hclq : IsDisjointUnionOfCliques G := by
    rw [isDisjointUnionOfCliques_iff]
    intro C
    refine C.ind (fun x y hy z hz _ ↦ ?_)
    have hy' : G.Reachable x y :=
      (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ y).mp hy)).symm
    have hz' : G.Reachable x z :=
      (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ z).mp hz)).symm
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
    · exact sum_adj_inl.mpr (by intro h; subst h; simp_all)
    · exact False.elim (not_reachable_sum_inl_inr (G := (⊤ : SimpleGraph (Fin 3)))
        (H := (⊤ : SimpleGraph (Fin 2))) x z hz')
    · exact False.elim (not_reachable_sum_inl_inr (G := (⊤ : SimpleGraph (Fin 3)))
        (H := (⊤ : SimpleGraph (Fin 2))) x y hy')
    · exact False.elim (not_reachable_sum_inl_inr (G := (⊤ : SimpleGraph (Fin 3)))
        (H := (⊤ : SimpleGraph (Fin 2))) x y hy')
    · exact False.elim (not_reachable_sum_inl_inr (G := (⊤ : SimpleGraph (Fin 3)))
        (H := (⊤ : SimpleGraph (Fin 2))) y x hy'.symm)
    · exact False.elim (not_reachable_sum_inl_inr (G := (⊤ : SimpleGraph (Fin 3)))
        (H := (⊤ : SimpleGraph (Fin 2))) y x hy'.symm)
    · exact False.elim (not_reachable_sum_inl_inr (G := (⊤ : SimpleGraph (Fin 3)))
        (H := (⊤ : SimpleGraph (Fin 2))) z x hz'.symm)
    · exact sum_adj_inr.mpr (by intro h; subst h; simp_all)
  have hms : G.merrifieldSimmonsIndex = 12 := by
    rw [merrifieldSimmonsIndex_disjointSum, merrifieldSimmonsIndex_top, merrifieldSimmonsIndex_top,
      Fintype.card_fin, Fintype.card_fin]
  exact ⟨hms, (sah_lower G).2.mpr hclq, hclq⟩

end Witnesses

/-! ### 5. Counterexamples to Source Discrepancies (`main.tex:413-415, 435, 507`) -/

section ErrataCounterexamples

/-- Counterexample to `main.tex:413` (`arXiv:2405.18815v2`): omitting the exponent
$1 / (d_u d_v)$ in the displayed expansion $j(G) = 2^{\mathrm{iso}(G)} \prod_{(u,v) \in E}
i(K_{d_u, d_v})$ fails on the connected bipartite graph $K_{1,2}$ (no isolated vertices), where
the true value is $j(K_{1,2}) = 5$ whereas the un-exponentiated product equals $5 \cdot 5 = 25$.
-/
theorem errata_main_tex_413_counterexample :
    let G := completeBipartiteGraph (Fin 1) (Fin 2)
    G.Connected ∧ G.IsBipartite ∧ isolatedCount G = 0 ∧ sahUpperWithIso G = 5 ∧
      ∀ [G.LocallyFinite] [Fintype G.edgeSet],
        let literalRHS : ℝ :=
          (2 : ℝ) ^ isolatedCount G *
            ∏ e ∈ G.edgeFinset,
              Sym2.lift ⟨fun u v ↦
                ((completeBipartiteGraph (Fin (G.degree u))
                    (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ),
                fun _ _ ↦ by
                  simp only [merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced,
                    add_comm]⟩ e
        literalRHS = 25 ∧ sahUpperWithIso G < literalRHS := by
  intro G
  have hconn : G.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 1 ⊕ Fin 2, G.Reachable (Sum.inl 0) x := by
      rintro (i | j)
      · rw [Fin.eq_zero i]
      · exact Adj.reachable (by simp [G])
    exact (h0 u).symm.trans (h0 v)
  have hbip : G.IsBipartite :=
    ⟨Coloring.mk (fun x ↦ match x with | .inl _ => 0 | .inr _ => 1) fun {u v} hadj ↦ by
      rcases u with _ | _ <;> rcases v with _ | _ <;> simp [G] at hadj ⊢⟩
  have hiso : isolatedCount G = 0 := by
    classical
    rw [isolatedCount_eq_zero_iff]
    rintro (i | j)
    · rw [degree_completeBipartiteGraph_inl]; decide
    · rw [degree_completeBipartiteGraph_inr]; decide
  have hsah : sahUpperWithIso G = 5 := by
    rw [sahUpperWithIso_def, hiso,
      sahUpperProd_completeBipartiteGraph (by decide) (by decide) zero_le_one]
    norm_num
  have hd_inl : Nat.card (G.neighborSet (Sum.inl 0)) = 2 := by
    classical
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      degree_completeBipartiteGraph_inl]
  have hd_inr : ∀ j : Fin 2, Nat.card (G.neighborSet (Sum.inr j)) = 1 := fun j ↦ by
    classical
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      degree_completeBipartiteGraph_inr]
  refine ⟨hconn, hbip, hiso, hsah, ?_⟩
  intro _ _
  dsimp only
  have hdinl : G.degree (Sum.inl 0) = 2 := by
    rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, hd_inl]
  have hdinr : ∀ j : Fin 2, G.degree (Sum.inr j) = 1 := fun j ↦ by
    rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, hd_inr j]
  have hedges : G.edgeFinset = {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 0, Sum.inr 1)} := by
    ext e; induction e with | h x y =>
    simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    rcases x with i | j <;> rcases y with i' | j'
    · simp [G]
    · fin_cases i; fin_cases j' <;> simp [G]
    · fin_cases j <;> fin_cases i' <;> simp [G]
    · simp [G]
  have hne : s(Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 2)) ≠ s(Sum.inl 0, Sum.inr 1) := by
    decide
  have hlit :
      (2 : ℝ) ^ isolatedCount G *
          ∏ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦
              ((completeBipartiteGraph (Fin (G.degree u))
                  (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ),
              fun _ _ ↦ by
                simp only [merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced,
                  add_comm]⟩ e = 25 := by
    rw [hiso, pow_zero, one_mul, hedges, Finset.prod_pair hne]
    simp only [Sym2.lift_mk, hdinl, hdinr,
      merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced]
    norm_num
  exact ⟨hlit, by rw [hsah, hlit]; norm_num⟩

/-- Counterexample to `main.tex:414` and `main.tex:435` (`arXiv:2405.18815v2`): on $P_4$ with
maximum-degree root $w = 1$ (degree $2$), $j(P_4 - 1) = 6$, whereas the literal expression for
$j(G - w)$ at `main.tex:414` (omitting `- 1` on $d_v$ for $v \in V_1$) evaluates to $2\sqrt{5} < 6$,
and the literal left-hand side of `main.tex:435` (retaining $i(K_{d_u, d_v})$ instead of
$2^{d_u} + 2^{d_v - 1} - 1$) equals $12$, exceeding the right-hand side $5 \cdot 7^{1/4} < 10$.
-/
theorem errata_main_tex_414_435_counterexample :
    let G := pathGraph 4
    let w : Fin 4 := 1
    let A : Set (Fin 4) := {v | v.1 % 2 = 1}
    let B : Set (Fin 4) := {v | v.1 % 2 = 0}
    let lit414 : ℝ :=
      (2 : ℝ) ^ isolatedCount (G.deleteVertex w) *
        (∏ p ∈ layerAdjPairs G w 2 1,
          ((completeBipartiteGraph (Fin (G.degree p.1))
              (Fin (G.degree p.2))).merrifieldSimmonsIndex : ℝ) ^
            (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))) *
        (∏ e ∈ tailEdgeFinset G w 3,
          Sym2.lift ⟨fun u v ↦
            ((completeBipartiteGraph (Fin (G.degree u))
                (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
              (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
            sahEdgeFactor_one_symm G⟩ e)
    let lit435LHS : ℝ :=
      (2 : ℝ) ^ (layerDeadVertices G w 1).card *
          (∏ p ∈ layerAdjPairs G w 2 1,
            ((completeBipartiteGraph (Fin (G.degree p.1))
                (Fin (G.degree p.2))).merrifieldSimmonsIndex : ℝ) ^
              (1 / ((G.degree p.1 : ℝ) * ((G.degree p.2 : ℝ) - 1)))) +
        (2 : ℝ) ^ (layerDeadVertices G w 2).card *
          (∏ p ∈ layerAdjPairs G w 2 3,
            ((completeBipartiteGraph (Fin (fwdDegree G w p.1))
                (Fin (G.degree p.2))).merrifieldSimmonsIndex : ℝ) ^
              (1 / ((fwdDegree G w p.1 : ℝ) * (G.degree p.2 : ℝ))) /
            ((completeBipartiteGraph (Fin (G.degree p.1))
                (Fin (G.degree p.2))).merrifieldSimmonsIndex : ℝ) ^
              (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ))))
    let lit435RHS : ℝ :=
      ∏ e ∈ (layerEdgeFinset G w 1 ∪ layerEdgeFinset G w 2),
        Sym2.lift ⟨fun u v ↦
          ((completeBipartiteGraph (Fin (G.degree u))
              (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
            (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
          sahEdgeFactor_one_symm G⟩ e
    G.Connected ∧ G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧ w ∈ A ∧
      (∀ v : Fin 4, G.degree v ≤ G.degree w) ∧
      sahUpperWithIso (G.deleteVertex w) = 6 ∧
      lit414 = 2 * (5 : ℝ) ^ (1 / 2 : ℝ) ∧
      lit414 < sahUpperWithIso (G.deleteVertex w) ∧
      lit435LHS = 12 ∧ lit435RHS = 5 * (7 : ℝ) ^ (1 / 4 : ℝ) ∧ lit435RHS < lit435LHS := by
  intro G w A B lit414 lit435LHS lit435RHS
  have hconn : G.Connected := connected_pathGraph_add_one 3
  have hbip : G.IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr fun v hvA hvB ↦ ?_, fun {u v} hadj ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, A, B] at hvA hvB; omega
    · simp only [G, pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> simp_all [A, B]
  have hcov : A ∪ B = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A, B]
    omega
  have hw : w ∈ A := by simp [A, w]
  have hw1 : w = 1 := rfl
  have hfin4 : ∀ v : Fin 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := fun v ↦ by fin_cases v <;> decide
  have hd0 : G.degree 0 = 1 := by decide
  have hd1 : G.degree 1 = 2 := by decide
  have hd2 : G.degree 2 = 2 := by decide
  have hd3 : G.degree 3 = 1 := by decide
  have hmax : ∀ v : Fin 4, G.degree v ≤ G.degree w := fun v ↦ by
    fin_cases v <;> simp [w, hd0, hd1, hd2, hd3]
  have hdist0 : G.dist 1 0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hdist1 : G.dist 1 1 = 0 := SimpleGraph.dist_self
  have hdist2 : G.dist 1 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hdist3 : G.dist 1 3 = 2 := by
    let p : G.Walk 1 3 := Walk.cons (by decide : G.Adj 1 2) (Walk.cons (by decide : G.Adj 2 3) .nil)
    have hle : G.dist 1 3 ≤ 2 := (SimpleGraph.dist_le p).trans (by simp [p])
    have hgt : 1 < G.dist 1 3 := hconn.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    omega
  have hnc : ∀ v : Fin 4, Nat.card (G.neighborSet v) = G.degree v := fun v ↦ by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  have hf0 : fwdDegree G w 0 = 0 := by
    rw [fwdDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨hadj, hdeq⟩
    rcases hfin4 z with rfl | rfl | rfl | rfl
    · rw [hw1, hdist0] at hdeq; omega
    · rw [hw1, hdist1, hdist0] at hdeq; omega
    · rw [hw1, hdist2, hdist0] at hdeq; omega
    · exact absurd hadj (by decide)
  have hf2 : fwdDegree G w 2 = 1 := by
    rw [fwdDegree_def, Finset.card_eq_one]
    refine ⟨3, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hdeq⟩ ↦ ?_, ?_⟩
    · rcases hfin4 z with rfl | rfl | rfl | rfl
      · rw [hw1, hdist0, hdist2] at hdeq; omega
      · rw [hw1, hdist1, hdist2] at hdeq; omega
      · exact absurd rfl (G.ne_of_adj hadj)
      · rfl
    · rintro rfl; exact ⟨by decide, by rw [hw1, hdist3, hdist2]⟩
  have hf3 : fwdDegree G w 3 = 0 := by
    rw [fwdDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hdeq := hz.2
    rcases hfin4 z with rfl | rfl | rfl | rfl
    · rw [hw1, hdist0, hdist3] at hdeq; omega
    · rw [hw1, hdist1, hdist3] at hdeq; omega
    · rw [hw1, hdist2, hdist3] at hdeq; omega
    · rw [hw1, hdist3] at hdeq; omega
  have hV1 : distLayer G w 1 = {0, 2} := by
    ext v; fin_cases v <;> simp [mem_distLayer, w, hdist0, hdist2, hdist3]
  have hI1 : layerDeadVertices G w 1 = {0} := by
    ext v; fin_cases v <;>
      simp [mem_layerDeadVertices, w, hdist0, hdist2, hdist3, hf0, hf2]
  have hI2 : layerDeadVertices G w 2 = {3} := by
    ext v; fin_cases v <;> simp [mem_layerDeadVertices, w, hdist0, hdist2, hdist3, hf3]
  have hE2p : layerAdjPairs G w 2 1 = {(3, 2)} := by
    ext p; rcases p with ⟨a, b⟩
    simp only [mem_layerAdjPairs, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨ha, hb, hadj⟩ ↦ ?_, ?_⟩
    · have ha3 : a = 3 := by
        rcases hfin4 a with rfl | rfl | rfl | rfl
        · exact absurd ha (by rw [hw1, hdist0]; decide)
        · exact absurd ha (by rw [hw1, hdist1]; decide)
        · exact absurd ha (by rw [hw1, hdist2]; decide)
        · rfl
      have hb2 : b = 2 := by
        subst ha3
        rcases hfin4 b with rfl | rfl | rfl | rfl
        · exact absurd hadj (by decide)
        · exact absurd hadj (by decide)
        · rfl
        · exact absurd hadj (by decide)
      exact ⟨ha3, hb2⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨hdist3, hdist2, by decide⟩
  have hE3p : layerAdjPairs G w 2 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ h
    rw [mem_layerAdjPairs] at h
    fin_cases b <;> simp [w, hdist0, hdist2, hdist3] at h
  have htail3 : tailEdgeFinset G w 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he; induction e with | h u v =>
    rw [mem_tailEdgeFinset, edgeMinDist_mk] at he
    fin_cases u <;> fin_cases v <;>
      simp [w, hdist0, hdist2, hdist3] at he
  have hiso_del : isolatedCount (G.deleteVertex w) = 1 := by
    rw [isolatedCount_deleteVertex hconn hbip hw, hV1]
    have hf : ({0, 2} : Finset (Fin 4)).filter (fun v ↦ G.degree v = 1) = {0} := by
      ext v; fin_cases v <;> simp [hd0, hd2]
    rw [hf, Finset.card_singleton]
  have hsah_del : sahUpperWithIso (G.deleteVertex w) = 6 := by
    rw [← bigraphUpperWithIso_same (isBipartiteWith_deleteVertex hbip w)
        (preimage_val_union_eq_univ hcov _),
      bigraphUpperWithIso_deleteVertex_eq_layer_prod hconn hbip hw, hI1, hE2p, htail3]
    simp only [Finset.card_singleton, Finset.prod_singleton, Finset.prod_empty, mul_one,
      hnc, hd2, hd3]
    norm_num
  have h414 : lit414 = 2 * (5 : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [lit414]
    rw [hiso_del, hE2p, htail3]
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, hd2, hd3,
      merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced]
    norm_num
  have h414_lt : lit414 < sahUpperWithIso (G.deleteVertex w) := by
    rw [h414, hsah_del]
    have hsq : (2 * (5 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < 6 ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((5 : ℝ) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [sq_nonneg (2 * (5 : ℝ) ^ (1 / 2 : ℝ))]
  have h435L : lit435LHS = 12 := by
    dsimp only [lit435LHS]
    rw [hI1, hI2, hE2p, hE3p]
    simp only [Finset.card_singleton, Finset.prod_singleton, Finset.prod_empty, hd2, hd3,
      merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced]
    norm_num
  have hE12 : layerEdgeFinset G w 1 ∪ layerEdgeFinset G w 2 =
      {s((1 : Fin 4), 0), s(1, 2), s(2, 3)} := by
    ext e
    simp only [Finset.mem_union, mem_layerEdgeFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hadj : e ∈ G.edgeSet := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      induction e with | h u v =>
      have hadj' : G.Adj u v := hadj
      fin_cases u <;> fin_cases v <;> revert hadj' <;> decide
    · rcases h with rfl | rfl | rfl
      · exact Or.inl ⟨(by decide : G.Adj 1 0),
          by rw [edgeMinDist_mk, hw1, hdist1, hdist0]; omega⟩
      · exact Or.inl ⟨(by decide : G.Adj 1 2),
          by rw [edgeMinDist_mk, hw1, hdist1, hdist2]; omega⟩
      · exact Or.inr ⟨(by decide : G.Adj 2 3),
          by rw [edgeMinDist_mk, hw1, hdist2, hdist3]; omega⟩
  have h435R : lit435RHS = 5 * (7 : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [lit435RHS]
    have hne1 : s((1 : Fin 4), 0) ∉ ({s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := by decide
    have hne2 : s((1 : Fin 4), 2) ≠ s(2, 3) := by decide
    rw [hE12, Finset.prod_insert hne1, Finset.prod_pair hne2]
    simp only [Sym2.lift_mk, hd0, hd1, hd2, hd3,
      merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced, Nat.cast_ofNat]
    have hpow5 : ((2 ^ 2 + 2 ^ 1 - 1 : ℕ) : ℝ) = 5 := by norm_num
    have hpow7 : ((2 ^ 2 + 2 ^ 2 - 1 : ℕ) : ℝ) = 7 := by norm_num
    rw [hpow5, hpow7]
    norm_num
    have h5 : (5 : ℝ) ^ (1 / 2 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]; norm_num
    calc (5 : ℝ) ^ (1 / 2 : ℝ) * ((7 : ℝ) ^ (1 / 4 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ))
        = ((5 : ℝ) ^ (1 / 2 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ)) * (7 : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ = 5 * (7 : ℝ) ^ (1 / 4 : ℝ) := by rw [h5]
  have h435_lt : lit435RHS < lit435LHS := by
    rw [h435R, h435L]
    have h7_lt : (7 : ℝ) ^ (1 / 4 : ℝ) < 2 := by
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)).trans_eq h16
    linarith
  exact ⟨hconn, hbip, hcov, hw, hmax, hsah_del, h414, h414_lt, h435L, h435R, h435_lt⟩

/-- Counterexample to `main.tex:415` (`arXiv:2405.18815v2`): on $P_6$ with maximum-degree root
$w = 1$ (degree $2$), $j(P_6 - 1 - N(1)) = j(P_3) = 5$, whereas the literal expression at
`main.tex:415` (placing `+` on $d_u$ for $u \in V_3$ and omitting `+` in the denominator
$d_u d_v$) evaluates to $5^{1/4} \cdot 5^{1/2} = 5^{3/4} < 5$ even though $d_4^+ = 1 > 0$. -/
theorem errata_main_tex_415_counterexample :
    let G := pathGraph 6
    let w : Fin 6 := 1
    let A : Set (Fin 6) := {v | v.1 % 2 = 1}
    let B : Set (Fin 6) := {v | v.1 % 2 = 0}
    G.Connected ∧ G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧ w ∈ A ∧
      (∀ v : Fin 6, G.degree v ≤ G.degree w) ∧
      0 < fwdDegree G w 4 ∧
      ∀ [Fintype {x : Fin 6 // x ∉ G.closedNeighborSet w}],
        let lit415 : ℝ :=
          (2 : ℝ) ^ isolatedCount (G.deleteClosedNeighborhood w) *
            (∏ p ∈ layerAdjPairs G w 3 2,
              ((completeBipartiteGraph (Fin (fwdDegree G w p.1))
                  (Fin (G.degree p.2))).merrifieldSimmonsIndex : ℝ) ^
                (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))) *
            (∏ e ∈ tailEdgeFinset G w 4,
              Sym2.lift ⟨fun u v ↦
                ((completeBipartiteGraph (Fin (G.degree u))
                    (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
                  (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
                sahEdgeFactor_one_symm G⟩ e)
        sahUpperWithIso (G.deleteClosedNeighborhood w) = 5 ∧
          lit415 = (5 : ℝ) ^ (3 / 4 : ℝ) ∧
          lit415 < sahUpperWithIso (G.deleteClosedNeighborhood w) := by
  intro G w A B
  have hconn : G.Connected := connected_pathGraph_add_one 5
  have hbip : G.IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr fun v hvA hvB ↦ ?_, fun {u v} hadj ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, A, B] at hvA hvB; omega
    · simp only [G, pathGraph_adj] at hadj
      fin_cases u <;> fin_cases v <;> simp_all [A, B]
  have hcov : A ∪ B = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A, B]
    omega
  have hw : w ∈ A := by simp [A, w]
  have hw1 : w = 1 := rfl
  have hfin6 : ∀ v : Fin 6, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := fun v ↦ by
    fin_cases v <;> decide
  have hd0 : G.degree 0 = 1 := by decide
  have hd1 : G.degree 1 = 2 := by decide
  have hd2 : G.degree 2 = 2 := by decide
  have hd3 : G.degree 3 = 2 := by decide
  have hd4 : G.degree 4 = 2 := by decide
  have hd5 : G.degree 5 = 1 := by decide
  have hmax : ∀ v : Fin 6, G.degree v ≤ G.degree w := fun v ↦ by
    fin_cases v <;> simp [w, hd0, hd1, hd2, hd3, hd4, hd5]
  have hdist0 : G.dist 1 0 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hdist1 : G.dist 1 1 = 0 := SimpleGraph.dist_self
  have hdist2 : G.dist 1 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hdist3 : G.dist 1 3 = 2 := by
    let p : G.Walk 1 3 := Walk.cons (by decide : G.Adj 1 2) (Walk.cons (by decide : G.Adj 2 3) .nil)
    have hle : G.dist 1 3 ≤ 2 := (SimpleGraph.dist_le p).trans (by simp [p])
    have hgt : 1 < G.dist 1 3 := hconn.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    omega
  have hdist4 : G.dist 1 4 = 3 := by
    let p : G.Walk 1 4 := Walk.cons (by decide : G.Adj 1 2)
      (Walk.cons (by decide : G.Adj 2 3) (Walk.cons (by decide : G.Adj 3 4) .nil))
    have hle : G.dist 1 4 ≤ 3 := (SimpleGraph.dist_le p).trans (by simp [p])
    have hmod : G.dist 1 4 % 2 = 1 := (dist_mod_two_eq_one_iff hconn hbip hw 4).mpr (by simp [B])
    have hne1 : G.dist 1 4 ≠ 1 := fun h ↦ by
      have hadj : G.Adj 1 4 := SimpleGraph.dist_eq_one_iff_adj.mp h
      revert hadj; decide
    omega
  have hdist5 : G.dist 1 5 = 4 := by
    let p : G.Walk 1 5 := Walk.cons (by decide : G.Adj 1 2)
      (Walk.cons (by decide : G.Adj 2 3)
        (Walk.cons (by decide : G.Adj 3 4) (Walk.cons (by decide : G.Adj 4 5) .nil)))
    have hle : G.dist 1 5 ≤ 4 := (SimpleGraph.dist_le p).trans (by simp [p])
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist 5 1
    cases q with
    | @cons _ z _ hadj r =>
      have hz : z = 4 := by
        fin_cases z <;> first | rfl | exact absurd hadj (by decide)
      subst hz
      have hr : G.dist 4 1 ≤ r.length := SimpleGraph.dist_le r
      have h51 : G.dist 1 5 = G.dist 5 1 := SimpleGraph.dist_comm
      have h41 : G.dist 1 4 = G.dist 4 1 := SimpleGraph.dist_comm
      rw [Walk.length_cons] at hq
      omega
  have hnc : ∀ v : Fin 6, Nat.card (G.neighborSet v) = G.degree v := fun v ↦ by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  have hf3 : fwdDegree G w 3 = 1 := by
    rw [fwdDegree_def, Finset.card_eq_one]
    refine ⟨4, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hdeq⟩ ↦ ?_, ?_⟩
    · have hz24 : z = 2 ∨ z = 4 := by fin_cases z <;> revert hadj <;> decide
      rcases hz24 with rfl | rfl
      · exfalso; rw [hw1, hdist2, hdist3] at hdeq; omega
      · rfl
    · rintro rfl; exact ⟨by decide, by rw [hw1, hdist3, hdist4]⟩
  have hf4 : fwdDegree G w 4 = 1 := by
    rw [fwdDegree_def, Finset.card_eq_one]
    refine ⟨5, ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hdeq⟩ ↦ ?_, ?_⟩
    · have hz35 : z = 3 ∨ z = 5 := by fin_cases z <;> revert hadj <;> decide
      rcases hz35 with rfl | rfl
      · exfalso; rw [hw1, hdist3, hdist4] at hdeq; omega
      · rfl
    · rintro rfl; exact ⟨by decide, by rw [hw1, hdist4, hdist5]⟩
  have hI2 : layerDeadVertices G w 2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; rw [mem_layerDeadVertices] at hv
    fin_cases v <;> simp [w, hdist0, hdist2, hdist3, hdist4, hdist5, hf3] at hv
  have hE23 : layerAdjPairs G w 2 3 = {(3, 4)} := by
    ext p; rcases p with ⟨a, b⟩
    simp only [mem_layerAdjPairs, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨ha, hb, _⟩ ↦ ⟨?_, ?_⟩, ?_⟩
    · rcases hfin6 a with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ha (by rw [hw1, hdist0]; decide)
      · exact absurd ha (by rw [hw1, hdist1]; decide)
      · exact absurd ha (by rw [hw1, hdist2]; decide)
      · rfl
      · exact absurd ha (by rw [hw1, hdist4]; decide)
      · exact absurd ha (by rw [hw1, hdist5]; decide)
    · rcases hfin6 b with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hb (by rw [hw1, hdist0]; decide)
      · exact absurd hb (by rw [hw1, hdist1]; decide)
      · exact absurd hb (by rw [hw1, hdist2]; decide)
      · exact absurd hb (by rw [hw1, hdist3]; decide)
      · rfl
      · exact absurd hb (by rw [hw1, hdist5]; decide)
    · rintro ⟨rfl, rfl⟩; exact ⟨hdist3, hdist4, by decide⟩
  have hE32 : layerAdjPairs G w 3 2 = {(4, 3)} := by
    ext p; rcases p with ⟨a, b⟩
    simp only [mem_layerAdjPairs, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨ha, hb, _⟩ ↦ ⟨?_, ?_⟩, ?_⟩
    · rcases hfin6 a with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ha (by rw [hw1, hdist0]; decide)
      · exact absurd ha (by rw [hw1, hdist1]; decide)
      · exact absurd ha (by rw [hw1, hdist2]; decide)
      · exact absurd ha (by rw [hw1, hdist3]; decide)
      · rfl
      · exact absurd ha (by rw [hw1, hdist5]; decide)
    · rcases hfin6 b with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hb (by rw [hw1, hdist0]; decide)
      · exact absurd hb (by rw [hw1, hdist1]; decide)
      · exact absurd hb (by rw [hw1, hdist2]; decide)
      · rfl
      · exact absurd hb (by rw [hw1, hdist4]; decide)
      · exact absurd hb (by rw [hw1, hdist5]; decide)
    · rintro ⟨rfl, rfl⟩; exact ⟨hdist4, hdist3, by decide⟩
  have htail4 : tailEdgeFinset G w 4 = {s(4, 5)} := by
    ext e
    simp only [mem_tailEdgeFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hmin⟩ ↦ ?_, ?_⟩
    · have hed : e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 4) ∨ e = s(4, 5) := by
        induction e with | h u v =>
        have hadj' : G.Adj u v := hadj
        fin_cases u <;> fin_cases v <;> revert hadj' <;> decide
      rcases hed with rfl | rfl | rfl | rfl | rfl
      · exfalso; rw [edgeMinDist_mk, hw1, hdist0, hdist1] at hmin; omega
      · exfalso; rw [edgeMinDist_mk, hw1, hdist1, hdist2] at hmin; omega
      · exfalso; rw [edgeMinDist_mk, hw1, hdist2, hdist3] at hmin; omega
      · exfalso; rw [edgeMinDist_mk, hw1, hdist3, hdist4] at hmin; omega
      · rfl
    · rintro rfl
      exact ⟨(by decide : G.Adj 4 5),
        by rw [edgeMinDist_mk, hw1, hdist4, hdist5]; omega⟩
  refine ⟨hconn, hbip, hcov, hw, hmax, by omega, ?_⟩
  intro _
  dsimp only
  have hiso_del : isolatedCount (G.deleteClosedNeighborhood w) = 0 := by
    rw [isolatedCount_deleteClosedNeighborhood hconn hbip hw, hI2, Finset.card_empty]
  have hsah_del : sahUpperWithIso (G.deleteClosedNeighborhood w) = 5 := by
    rw [← bigraphUpperWithIso_same (isBipartiteWith_deleteClosedNeighborhood hbip w)
        (preimage_val_union_eq_univ hcov _),
      bigraphUpperWithIso_deleteClosedNeighborhood_eq_layer_prod hconn hbip hw, hI2, hE23,
      Finset.card_empty, pow_zero, one_mul, Finset.prod_singleton, hf3, hnc, hd4]
    have htail4_edge :
        ∏ e ∈ tailEdgeFinset G w 4, bigraphEdgeWeight G A B 1 1 e =
          (5 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [htail4, Finset.prod_singleton]
      have h4B : (4 : Fin 6) ∈ B := by simp [B]
      have h5A : (5 : Fin 6) ∈ A := by simp [A]
      rw [bigraphEdgeWeight_def, Sym2.lift_mk]
      dsimp only
      have hnot : ¬ ((4 : Fin 6) ∈ A ∧ (5 : Fin 6) ∈ B) := fun h ↦ by simp [A] at h
      rw [bigraphPairFactor_def]
      simp only [h4B, h5A, hnot, and_self, not_false_eq_true, ↓reduceIte, hnc, hd4, hd5]
      norm_num
    rw [htail4_edge]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have h5 : (5 : ℝ) ^ (1 / 2 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ) = 5 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]; norm_num
    calc ((1 + 1 : ℝ) ^ 2 + (1 + 1 : ℝ) ^ 1 - 1) ^ (1 / ((1 : ℝ) * (2 : ℝ))) *
          (5 : ℝ) ^ (1 / 2 : ℝ)
        = (5 : ℝ) ^ (1 / 2 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      _ = 5 := h5
  have h415 :
      (2 : ℝ) ^ isolatedCount (G.deleteClosedNeighborhood w) *
          (∏ p ∈ layerAdjPairs G w 3 2,
            ((completeBipartiteGraph (Fin (fwdDegree G w p.1))
                (Fin (G.degree p.2))).merrifieldSimmonsIndex : ℝ) ^
              (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))) *
          (∏ e ∈ tailEdgeFinset G w 4,
            Sym2.lift ⟨fun u v ↦
              ((completeBipartiteGraph (Fin (G.degree u))
                  (Fin (G.degree v))).merrifieldSimmonsIndex : ℝ) ^
                (1 / ((G.degree u : ℝ) * (G.degree v : ℝ))),
              sahEdgeFactor_one_symm G⟩ e) = (5 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hiso_del, pow_zero, one_mul, hE32, htail4, Finset.prod_singleton, Finset.prod_singleton,
      Sym2.lift_mk]
    dsimp only
    rw [hf4, hd3, hd4, hd5, merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced,
      merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced]
    have hpow5 : ((2 ^ 1 + 2 ^ 2 - 1 : ℕ) : ℝ) = 5 := by norm_num
    have hpow5' : ((2 ^ 2 + 2 ^ 1 - 1 : ℕ) : ℝ) = 5 := by norm_num
    simp only [Nat.cast_ofNat]
    rw [hpow5, hpow5']
    norm_num
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]
    norm_num
  have h415_lt : (5 : ℝ) ^ (3 / 4 : ℝ) < sahUpperWithIso (G.deleteClosedNeighborhood w) := by
    rw [hsah_del]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 5) (by norm_num)).trans_eq
      (Real.rpow_one 5)
  exact ⟨hsah_del, h415, by rw [h415]; exact h415_lt⟩

/-- Counterexample to `main.tex:507` (`arXiv:2405.18815v2`): `main.tex:507` states that
`thm:sah-general` extends to all bigraphs via a factor of $2^{\mathrm{iso}(G)}$. On the bigraph
$G = K_{1,2} \oplus K_1$ with the isolated vertex in part $A$ and fugacities
$(\lambda, \mu) = (2, 1)$, $\mathrm{iso}(G) = 1$, $P_G(2, 1) = 18$, and the edge product is $6$,
so the literal $2^{\mathrm{iso}(G)}$ bound gives $12 < 18$, whereas the sharp repaired factor
$(1 + \lambda)^{\mathrm{iso}_A(G)} (1 + \mu)^{\mathrm{iso}_B(G)}$ in `thm_sah_general_with_iso`
recovers $18 = 18$. -/
theorem errata_main_tex_507_counterexample :
    let G := completeBipartiteGraph (Fin 1) (Fin 2) ⊕g (⊤ : SimpleGraph (Fin 1))
    let A : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) :=
      {x | match x with | .inl (.inl _) => True | .inl (.inr _) => False | .inr _ => True}
    let B : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) :=
      {x | match x with | .inl (.inl _) => False | .inl (.inr _) => True | .inr _ => False}
    G.IsBipartiteWith A B ∧ A ∪ B = Set.univ ∧ isolatedCount G = 1 ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧
      biweightedIndepSum G A B 2 1 = 18 ∧
      bigraphUpperProd G A B 2 1 = 6 ∧
      bigraphUpperWithIso G A B 2 1 = 18 ∧
      (2 : ℝ) ^ isolatedCount G * bigraphUpperProd G A B 2 1 = 12 ∧
      (2 : ℝ) ^ isolatedCount G * bigraphUpperProd G A B 2 1 <
        biweightedIndepSum G A B 2 1 ∧
      ∀ [G.LocallyFinite],
        (2 : ℝ) ^ isolatedCount G *
            (by
              classical
              exact ∏ p ∈ (Finset.univ : Finset (((Fin 1 ⊕ Fin 2) ⊕ Fin 1) ×
                    ((Fin 1 ⊕ Fin 2) ⊕ Fin 1))).filter
                  (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2),
                ((1 + (2 : ℝ)) ^ G.degree p.2 + (1 + (1 : ℝ)) ^ G.degree p.1 - 1) ^
                  (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))) = 12 := by
  intro G A B
  classical
  have hbip : G.IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun {u v} hadj ↦ ?_⟩
    · rcases x with (i | j) | k <;> simp_all [A, B]
    · rcases u with (i | j) | k <;> rcases v with (i' | j') | k'
      · exact False.elim (by simp [G] at hadj)
      · exact Or.inl ⟨by simp [A], by simp [B]⟩
      · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
          (H := (⊤ : SimpleGraph (Fin 1))) (.inl i) k' hadj)
      · exact Or.inr ⟨by simp [B], by simp [A]⟩
      · exact False.elim (by simp [G] at hadj)
      · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
          (H := (⊤ : SimpleGraph (Fin 1))) (.inr j) k' hadj)
      · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
          (H := (⊤ : SimpleGraph (Fin 1))) (.inl i') k hadj.symm)
      · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
          (H := (⊤ : SimpleGraph (Fin 1))) (.inr j') k hadj.symm)
      · exact False.elim ((sum_adj_inr.mp hadj) (Subsingleton.elim k k'))
  have hcov : A ∪ B = Set.univ := by
    ext x; rcases x with (i | j) | k <;> simp [A, B]
  have hno_nb : ∀ x : (Fin 1 ⊕ Fin 2) ⊕ Fin 1,
      G.neighborSet x = ∅ ↔ ∃ y : Fin 1, x = Sum.inr y := fun x ↦ by
    rcases x with (i | j) | y
    · simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet, reduceCtorEq, exists_false,
        iff_false, not_forall, not_not]
      exact ⟨Sum.inl (Sum.inr 0), by simp [G]⟩
    · simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet, reduceCtorEq, exists_false,
        iff_false, not_forall, not_not]
      exact ⟨Sum.inl (Sum.inl 0), by simp [G]⟩
    · simp only [Set.eq_empty_iff_forall_notMem, mem_neighborSet]
      refine ⟨fun _ ↦ ⟨y, rfl⟩, fun _ z hadj ↦ ?_⟩
      rcases z with (i | j) | w
      · exact not_adj_sum_inl_inr (Sum.inl i) y hadj.symm
      · exact not_adj_sum_inl_inr (Sum.inr j) y hadj.symm
      · exact (sum_adj_inr.mp hadj) (Subsingleton.elim y w)
  have hisoA : isolatedCountIn G A = 1 := by
    rw [isolatedCountIn_def]
    have hf : Finset.univ.filter (fun x : (Fin 1 ⊕ Fin 2) ⊕ Fin 1 ↦
        G.neighborSet x = ∅ ∧ x ∈ A) = {Sum.inr 0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hno_nb]
      refine ⟨fun ⟨⟨y, hy⟩, _⟩ ↦ hy ▸ congrArg Sum.inr (Subsingleton.elim y 0), ?_⟩
      rintro rfl; exact ⟨⟨0, rfl⟩, by simp [A]⟩
    rw [hf, Finset.card_singleton]
  have hisoB : isolatedCountIn G B = 0 := by
    rw [isolatedCountIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x _ ⟨hx, hxB⟩
    obtain ⟨y, rfl⟩ := (hno_nb x).mp hx
    simp [B] at hxB
  have hadj : ∀ e : Sym2 ((Fin 1 ⊕ Fin 2) ⊕ Fin 1), e ∈ G.edgeSet →
      ∃ u v, e = s(Sum.inl u, Sum.inl v) ∧ (completeBipartiteGraph (Fin 1) (Fin 2)).Adj u v :=
    fun e he ↦ by
      induction e with | h x y =>
      have hxy : G.Adj x y := he
      rcases x with x | x <;> rcases y with y | y
      · exact ⟨x, y, rfl, sum_adj_inl.mp hxy⟩
      · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
          (H := (⊤ : SimpleGraph (Fin 1))) x y hxy)
      · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
          (H := (⊤ : SimpleGraph (Fin 1))) y x hxy.symm)
      · exact False.elim ((sum_adj_inr.mp hxy) (Subsingleton.elim x y))
  have hdegG : ∀ u : Fin 1 ⊕ Fin 2,
      Nat.card (G.neighborSet (Sum.inl u)) =
        Nat.card ((completeBipartiteGraph (Fin 1) (Fin 2)).neighborSet u) := fun u ↦
    Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | .inl v, hv => ⟨v, sum_adj_inl.mp (show G.Adj (.inl u) (.inl v) from hv)⟩
          | .inr v, hv => False.elim (not_adj_sum_inl_inr
              (G := completeBipartiteGraph (Fin 1) (Fin 2)) (H := (⊤ : SimpleGraph (Fin 1)))
              u v hv)
        invFun := fun ⟨v, hv⟩ ↦
          ⟨.inl v, (G.mem_neighborSet _ _).mpr (sum_adj_inl.mpr hv)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with v | v
          · rfl
          · exact False.elim (not_adj_sum_inl_inr (G := completeBipartiteGraph (Fin 1) (Fin 2))
              (H := (⊤ : SimpleGraph (Fin 1))) u v hx)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hfactor : ∀ u v : Fin 1 ⊕ Fin 2,
      bigraphPairFactor A B 2 1 (Nat.card (G.neighborSet (.inl u)))
          (Nat.card (G.neighborSet (.inl v))) (.inl u) (.inl v) =
        bigraphPairFactor (Set.range Sum.inl) (Set.range Sum.inr) 2 1
          (Nat.card ((completeBipartiteGraph (Fin 1) (Fin 2)).neighborSet u))
          (Nat.card ((completeBipartiteGraph (Fin 1) (Fin 2)).neighborSet v)) u v := fun u v ↦ by
    rw [hdegG u, hdegG v, bigraphPairFactor_def, bigraphPairFactor_def]
    rcases u with i | j <;> rcases v with i' | j' <;> simp [A, B]
  have hprod : bigraphUpperProd G A B 2 1 = 6 := by
    have hmem : ∀ (inst : Fintype G.edgeSet) (e : Sym2 ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)),
        e ∈ @SimpleGraph.edgeFinset _ G inst → e ∈ G.edgeSet := fun inst e h ↦
      (@Set.mem_toFinset _ G.edgeSet inst e).mp h
    have hmem_mpr : ∀ (inst : Fintype G.edgeSet) {x y : (Fin 1 ⊕ Fin 2) ⊕ Fin 1},
        G.Adj x y → s(x, y) ∈ @SimpleGraph.edgeFinset _ G inst := fun inst _ _ h ↦
      (@Set.mem_toFinset _ G.edgeSet inst _).mpr h
    have hK12 : bigraphUpperProd (completeBipartiteGraph (Fin 1) (Fin 2))
        (Set.range Sum.inl) (Set.range Sum.inr) 2 1 = 6 := by
      rw [bigraphUpperProd_completeBipartiteGraph (by decide) (by decide) 2 1 (by norm_num)
        zero_le_one]
      norm_num
    rw [← hK12, bigraphUpperProd_def, bigraphUpperProd_def]
    refine Finset.prod_bij (fun e _ ↦ Sym2.map (Sum.elim id (fun _ ↦ Sum.inl 0)) e)
      ?_ ?_ ?_ ?_
    · intro e he
      rcases hadj e (hmem _ e he) with ⟨u, v, rfl, huv⟩
      exact Set.mem_toFinset.mpr huv
    · intro e₁ he₁ e₂ he₂ heq
      rcases hadj e₁ (hmem _ e₁ he₁) with ⟨u₁, v₁, rfl, _⟩
      rcases hadj e₂ (hmem _ e₂ he₂) with ⟨u₂, v₂, rfl, _⟩
      simp only [Sym2.map_mk, Sum.elim_inl, id_eq] at heq
      simpa only [Sym2.map_mk] using congrArg (Sym2.map Sum.inl) heq
    · intro e he
      induction e with | h u v =>
      have huv : (completeBipartiteGraph (Fin 1) (Fin 2)).Adj u v := Set.mem_toFinset.mp he
      exact ⟨s(Sum.inl u, Sum.inl v),
        hmem_mpr _ (show G.Adj (Sum.inl u) (Sum.inl v) from sum_adj_inl.mpr huv), rfl⟩
    · intro e he
      rcases hadj e (hmem _ e he) with ⟨u, v, rfl, _⟩
      exact hfactor u v
  have hiso : isolatedCount G = 1 := witness_with_isolated_k12_sum_k1.1
  have hwith : bigraphUpperWithIso G A B 2 1 = 18 := by
    rw [bigraphUpperWithIso_def, hisoA, hisoB, hprod]; norm_num
  have hbw : biweightedIndepSum G A B 2 1 = 18 := by
    rw [(thm_sah_general_with_iso hbip hcov (by norm_num) zero_lt_one).2.mpr
      witness_with_isolated_k12_sum_k1.2.2.2.1, hwith]
  have hlit : (2 : ℝ) ^ isolatedCount G * bigraphUpperProd G A B 2 1 = 12 := by
    rw [hiso, hprod]; norm_num
  refine ⟨hbip, hcov, hiso, by norm_num, zero_lt_one, hbw, hprod, hwith, hlit,
    by rw [hlit, hbw]; norm_num, ?_⟩
  intro _
  have hdir :
      (∏ p ∈ (Finset.univ : Finset (((Fin 1 ⊕ Fin 2) ⊕ Fin 1) ×
            ((Fin 1 ⊕ Fin 2) ⊕ Fin 1))).filter
          (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2),
        ((1 + (2 : ℝ)) ^ G.degree p.2 + (1 + (1 : ℝ)) ^ G.degree p.1 - 1) ^
          (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)))) =
        bigraphUpperProd G A B 2 1 := by
    rw [bigraphUpperProd_eq_prod_directed hbip 2 1]
    refine Finset.prod_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hdir, hiso, hprod]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2405_18815
