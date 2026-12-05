module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05046.Basic
public import Papers.arxiv_2401_05046.FreeAbelian
public import Papers.arxiv_2401_05046.VirtuallyAbelianCosets
public import Papers.arxiv_2401_05046.VirtuallyAbelian
public import Papers.arxiv_2401_05046.ClassGrowth
public import Papers.arxiv_2401_05046.LatticeIndex
public import Papers.arxiv_2401_05046.QuotientGrowth
public import Papers.arxiv_2401_05046.Examples

/-!
# The Twisted Conjugacy Growth of Virtually Abelian Groups (`arXiv:2401.05046`)

Formalization of Karel Dekimpe and Maarten Lathouwers,
*The twisted conjugacy growth of virtually abelian groups*
(`arXiv:2401.05046`, Journal of Algebra, DOI `10.1016/j.jalgebra.2025.03.025`),
under standard Lean axioms.

## Overview and Main Theorems (Theorems A–E)

- `theoremA_twistedConjGrowth_freeAbelian`:
  for any finite generating set $S$ of $\mathbb{Z}^n$ and $\varphi \in \mathrm{End}(\mathbb{Z}^n)$,
  $f_R^S(r) = \Theta(r^{n - \mathrm{rank}(\mathrm{Id}_{\mathbb{Z}^n} - \varphi)})$.
- `theoremB_twistedConjGrowth_virtuallyAbelian`:
  for a finitely generated virtually abelian group $G$ with $N \trianglelefteq_{\mathrm{fin}} G$
  torsion-free abelian and $\varphi \in \mathrm{End}(G)$ with $\varphi(N) \subseteq N$,
  $f_R^S(r) = \Theta(r^{\mathrm{rank}(N) - \min_{gN \in G/N}
    \mathrm{rank}(\mathrm{Id}_N - \tau_g \circ \varphi|_N)})$ and
  $\# B_G^S(r) = \Theta(r^{\mathrm{rank}(N)})$.
- `theoremC_twistedConjClassGrowth_virtuallyAbelian`:
  for any $g_0 \in G$,
  $\beta_{[g_0]_\varphi \subset G}^S(r) = \Theta(r^k)$ where
  $k = \max\{\mathrm{rank}(\mathrm{Id}_N - \tau_g \circ \varphi|_N) \mid
    gN \in G/N,\,[g_0]_\varphi \cap gN \neq \emptyset\}$.
- `theoremD_quotientGrowth_virtuallyAbelian`:
  $f_Q(k) = \Theta(f_R^S(k)) = \Theta(k^{\mathrm{rank}(N) - \min_{gN \in G/N}
    \mathrm{rank}(\mathrm{Id}_N - \tau_g \circ \varphi|_N)})$.
- `theoremE_twistedConjClassGrowth_quotientAbelian_id`:
  when $G/N$ is abelian and $\overline{\varphi} = \mathrm{Id}_{G/N}$,
  $\beta_{[g_0]_\varphi \subset G}^S(r) =
    \Theta(r^{\mathrm{rank}(\mathrm{Id}_N - \tau_{g_0} \circ \varphi|_N)})$.

## Source correspondence

- `Papers/arxiv_2401_05046/Basic.lean`: Section 1 (Reidemeister invariants, Cayley balls, word
  growth, twisted conjugacy growth $f_R^S$, $\xi_G^S(\varphi)$, $\prec$, $\sim$, $\Theta$,
  Lemma 1.6, Remark 1.7, Lemma 1.8, Corollaries 1.9–1.10).
- `Papers/arxiv_2401_05046/FreeAbelian.lean`: Section 2 (Lemma 2.1, Theorem 2.2 / Theorem A).
- `Papers/arxiv_2401_05046/VirtuallyAbelianCosets.lean`: Section 3 (Lemmas 3.1, 3.2, 3.5,
  Remarks 3.3 and 3.6, Notation 3.4, coset quasi-isometry, $\tau_g \circ \varphi|_N$, $E^a$).
- `Papers/arxiv_2401_05046/VirtuallyAbelian.lean`: Section 3 (Theorem 3.7 / Theorem B,
  twisted conjugacy growth $\xi_G^S(\varphi)$ formula).
- `Papers/arxiv_2401_05046/ClassGrowth.lean`: Section 4 (subset growth, Theorem 4.1 / Theorem C).
- `Papers/arxiv_2401_05046/LatticeIndex.lean`: Section 5 (isolator finiteness, Lemma 5.2,
  Theorem 5.3 on $[\mathbb{Z}^n : H + (k\mathbb{Z})^n]$).
- `Papers/arxiv_2401_05046/QuotientGrowth.lean`: Section 5 ($f_Q$, Lemma 5.1, Theorem 5.4,
  Corollary 5.5 / Theorem D).
- `Papers/arxiv_2401_05046/Examples.lean`: Section 6 (Lemma 6.1, Theorem 6.2 / Theorem E,
  Example 6.3 on $\mathbb{Z}^2 \rtimes \mathbb{Z}/2\mathbb{Z}$).
- `Papers/arxiv_2401_05046.lean`: Umbrella export and Introduction Theorems A–E.

## Formalization Notes

- In Lemma 1.6 (`\label{lem:asymptotics growth independent}`,
  `main.tex`, lines 233–255), the converse claims without side
  condition that every non-decreasing function $f : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$
  with $f \sim (r \mapsto r^k)$ satisfies $f(r) = \Theta(r^k)$. This fails for $k = 0$ and
  $f \equiv 0$ (counterexample `zero_quasiEquiv_pow_zero_and_not_bigTheta` in `Basic.lean`), and
  is sharply repaired in `bigTheta_pow_of_quasiEquiv` via `0 < k ∨ ∃ r₀ ≥ 0, 0 < f r₀`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_05046

/-- Let `S` be any finite generating set of `Fin n → Multiplicative ℤ` and `φ` an endomorphism of
`Fin n → Multiplicative ℤ`. Then `f_R^S(r) = Θ(r ^ (n - endRank (Id - φ)))`. -/
theorem theoremA_twistedConjGrowth_freeAbelian {n : ℕ}
    {S : Finset (Fin n → Multiplicative ℤ)}
    (hS : Subgroup.closure (S : Set (Fin n → Multiplicative ℤ)) = ⊤)
    (φ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ)) :
    BigTheta (twistedConjGrowthFn φ S) (fun r ↦ r ^ (n - endRank (MonoidHom.commLangHom φ))) := by
  rw [endRank_commLangHom]
  exact twistedConjGrowthFn_freeAbelian_bigTheta φ hS

/-- Let `S` be any finite generating set of a finitely generated virtually abelian group `G`,
`N ⊴ G` a normal finite-index torsion-free abelian subgroup, and `φ : G →* G` an endomorphism with
`N.map φ ≤ N`. Then `f_R^S(r) = Θ(r ^ (abelianRank N - minLangEndRank N φ hφ))` and
`β_G^S(r) = Θ(r ^ abelianRank N)`. -/
theorem theoremB_twistedConjGrowth_virtuallyAbelian {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [IsMulCommutative N] [IsMulTorsionFree N] (φ : G →* G) (hφ : N.map φ ≤ N) :
    BigTheta (twistedConjGrowthFn φ S) (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) ∧
      BigTheta (wordGrowthFn S) (fun r ↦ r ^ abelianRank N) := by
  have hG_fg : Group.FG G := Group.fg_iff.mpr ⟨(S : Set G), hS, S.finite_toSet⟩
  exact ⟨twistedConjGrowthFn_virtuallyAbelian_bigTheta N φ hφ hS,
    wordGrowthFn_virtuallyAbelian_bigTheta N hS⟩

/-- Let `S` be any finite generating set of a finitely generated virtually abelian group `G`,
`N ⊴ G` a normal finite-index torsion-free abelian subgroup, and `φ : G →* G` an endomorphism with
`N.map φ ≤ N`. Then for any `g₀ : G`,
`β_{[g₀]_φ ⊂ G}^S(r) = Θ(r ^ maxClassLangEndRank N φ hφ g₀)`. -/
theorem theoremC_twistedConjClassGrowth_virtuallyAbelian {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [IsMulCommutative N] [IsMulTorsionFree N] (φ : G →* G) (hφ : N.map φ ≤ N) (g₀ : G) :
    BigTheta (twistedConjClassGrowthFn φ g₀ S)
      (fun r ↦ r ^ maxClassLangEndRank N φ hφ g₀) :=
  twistedConjClassGrowth_virtuallyAbelian hS N φ hφ g₀

/-- Let `S` be any finite generating set of a finitely generated virtually abelian group `G`,
`N ⊴ G` a normal finite-index torsion-free abelian subgroup, and `φ : G →* G` an endomorphism with
`N.map φ ≤ N`. Then `f_Q ~ f_R^S`, `f_Q = Θ(f_R^S)`, and both grow as
`Θ(r ^ (abelianRank N - minLangEndRank N φ hφ))`. -/
theorem theoremD_quotientGrowth_virtuallyAbelian {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [IsMulCommutative N] [IsMulTorsionFree N] (φ : G →* G) (hφ : N.map φ ≤ N) :
    QuasiEquiv (twistedConjGrowthFn φ S) (quotientTwistedConjGrowthFn N φ hφ) ∧
      BigTheta (quotientTwistedConjGrowthFn N φ hφ) (twistedConjGrowthFn φ S) ∧
      BigTheta (quotientTwistedConjGrowthFn N φ hφ)
        (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) ∧
      BigTheta (twistedConjGrowthFn φ S)
        (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) :=
  let h := twistedConjGrowthFn_quasiEquiv_quotientGrowth hS N φ hφ
  ⟨h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩

/-- Let `S` be any finite generating set of a finitely generated virtually abelian group `G`,
`N ⊴ G` a normal finite-index torsion-free abelian subgroup with `G / N` abelian, and `φ : G →* G`
an endomorphism with `N.map φ ≤ N` inducing the identity on `G / N`. Then for any `g₀ : G`,
`β_{[g₀]_φ ⊂ G}^S(r) = Θ(r ^ langEndRank N φ hφ g₀)`. -/
theorem theoremE_twistedConjClassGrowth_quotientAbelian_id {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    [IsMulCommutative N] [IsMulCommutative (G ⧸ N)] [IsMulTorsionFree N]
    (φ : G →* G) (hφ : N.map φ ≤ N)
    (hφ_id : ∀ g : G, QuotientGroup.mk' N (φ g) = QuotientGroup.mk' N g) (g₀ : G) :
    BigTheta (twistedConjClassGrowthFn φ g₀ S)
      (fun r ↦ r ^ langEndRank N φ hφ g₀) :=
  twistedConjClassGrowth_of_quotientAbelian_id hS N φ hφ hφ_id g₀

end Papers.arxiv_2401_05046

end
