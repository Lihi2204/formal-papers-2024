module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.GeneralizedCoverFree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2404_03472.YaoPrinciple

import PaperLib.Combinatorics.SetFamily.CoverFreeBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Open Problems in MIS Graph Reconstruction and Cover-Free Families

This module formalizes the three open problems posed in Section 5 of Lukas Michel and Alex Scott,
*Lower bounds for graph reconstruction with maximal independent set queries* (`arXiv:2404.03472v1`,
`main.tex`), together with structural equivalences,
universe-polymorphic transfers, and conditional/unconditional implications:

1. **Problem 5.1 (`CoverFreeOneTightUpperProblem`)**: existence of $(1, r)$-cover-free families
   $\mathcal{F} \subseteq \mathcal{P}(t)$ with $t = O(r^2 \log |\mathcal{F}| / \log r)$ for
   $n \ge 2$ and $r \ge 2$; shown equivalent to the `Finset.coverFreeLength n 1 r` formulation,
   established unconditionally in the small-$n$ regime $2 \le n \le 2 r^2$, and combined with
   Füredi's lower bound to yield exact $\Theta(r^2 \log n / \log r)$ asymptotics for
   $n \ge 4 r^2$.
2. **Problem 5.2 (`RandNonAdaptiveTightUpperProblem`)**: existence of a randomized non-adaptive
   MIS reconstruction algorithm using $O(\Delta^2 \log(n / \Delta))$ queries with success
   probability at least $1 - 1 / n$ for $1 \le \Delta$ and $2 \Delta \le n$; shown to transfer
   across arbitrary finite vertex types `V` (`RandNonAdaptiveTightUpperProblem.exists_pmf`),
   improve on the $O(\Delta^2 \log n)$ upper-bound form (`implies_log_n`), and hold
   unconditionally with $O(\Delta^2)$ deterministic queries when $1 \le n < 2 \Delta$.
3. **Problem 5.3 (`DetAdaptiveSubcubicProblem`)**: existence of a deterministic adaptive MIS
   reconstruction algorithm using $o(\Delta^3 \log(n / \Delta))$ queries (as $\Delta \to \infty$
   uniformly over $n \ge 2 \Delta$); shown equivalent to the large-ratio form $n \ge K \Delta$ via
   conversion of non-adaptive query schemes to adaptive strategies, transferable to arbitrary
   finite vertex types `V` (`DetAdaptiveSubcubicProblem.exists_strategy`), and strictly improving
   on $O(\Delta^3 \log n)$ (`implies_subcubic_log_n`).

## Main declarations

- `CoverFreeOneTightUpperProblem`, `coverFreeOneTightUpperProblem_def`,
  `coverFreeOneTightUpperProblem_iff_coverFreeLength`,
  `coverFreeLength_one_le_two_mul_of_le_two_mul_sq`,
  `coverFreeOneTightUpperProblem_theta`.
- `MisNonAdaptiveStrategy.mapEquiv`, `MisNonAdaptiveStrategy.card_queries_mapEquiv`,
  `RandNonAdaptiveTightUpperProblem`, `randNonAdaptiveTightUpperProblem_def`,
  `RandNonAdaptiveTightUpperProblem.exists_pmf`,
  `RandNonAdaptiveTightUpperProblem.implies_log_n`,
  `exists_reconstructsWithProb_one_le_two_mul_sq`.
- `MisAdaptiveStrategy.weaken`, `MisAdaptiveStrategy.eval_weaken`,
  `MisAdaptiveStrategy.mapEquiv`, `MisAdaptiveStrategy.eval_mapEquiv`,
  `exists_misAdaptiveStrategy_of_isMisQueryScheme`,
  `DetAdaptiveSubcubicProblem`, `detAdaptiveSubcubicProblem_def`,
  `detAdaptiveSubcubicProblem_iff_large_ratio`,
  `DetAdaptiveSubcubicProblem.exists_strategy`,
  `DetAdaptiveSubcubicProblem.implies_subcubic_log_n`.

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`, Section 5):

- Problem 5.1 (L505–507): `CoverFreeOneTightUpperProblem`.
- Problem 5.2 (L511–513): `RandNonAdaptiveTightUpperProblem`.
- Problem 5.3 (L517–519): `DetAdaptiveSubcubicProblem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03472

open SimpleGraph

/-! ### 1. Tight Upper Bound for $(1, r)$-Cover-Free Families -/

section CoverFreeOneProblem

/-- Tight upper bound problem for `(1, r)`-cover-free families: does there exist a constant
`C > 0` such that for all `2 ≤ n` and `2 ≤ r`, there exists a `(1, r)`-cover-free family of
cardinality `n` over a ground set of size `t ≤ C * (r ^ 2 * Real.log n / Real.log r)`? -/
@[expose]
def CoverFreeOneTightUpperProblem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, 2 ≤ n → 2 ≤ r →
    ∃ t : ℕ, (t : ℝ) ≤ C * ((r : ℝ) ^ 2 * Real.log n / Real.log r) ∧
      ∃ ℱ : Finset (Finset (Fin t)), ℱ.card = n ∧ ℱ.IsGenCoverFree 1 r

/-- Definitional unfolding of `CoverFreeOneTightUpperProblem`. -/
theorem coverFreeOneTightUpperProblem_def :
    CoverFreeOneTightUpperProblem ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, 2 ≤ n → 2 ≤ r →
        ∃ t : ℕ, (t : ℝ) ≤ C * ((r : ℝ) ^ 2 * Real.log n / Real.log r) ∧
          ∃ ℱ : Finset (Finset (Fin t)), ℱ.card = n ∧ ℱ.IsGenCoverFree 1 r :=
  Iff.rfl

/-- Characterization of `CoverFreeOneTightUpperProblem` in terms of `Finset.coverFreeLength`. -/
theorem coverFreeOneTightUpperProblem_iff_coverFreeLength :
    CoverFreeOneTightUpperProblem ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, 2 ≤ n → 2 ≤ r →
        (Finset.coverFreeLength n 1 r : ℝ) ≤
          C * ((r : ℝ) ^ 2 * Real.log n / Real.log r) := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun n r hn hr ↦ ?_⟩
    obtain ⟨t, ht, ℱ, hcard, hcf⟩ := hbound n r hn hr
    have hle : (Finset.coverFreeLength n 1 r : ℝ) ≤ t := by
      exact_mod_cast Finset.coverFreeLength_le_of_exists ⟨ℱ, hcard, hcf⟩
    exact hle.trans ht
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun n r hn hr ↦ ?_⟩
    obtain ⟨ℱ, hcard, hcf⟩ := Finset.exists_isGenCoverFree_card_eq_coverFreeLength n 1 r
    exact ⟨Finset.coverFreeLength n 1 r, hbound n r hn hr, ℱ, hcard, hcf⟩

/-- Unconditional small-`n` sanity bound: whenever `2 ≤ r` and `2 ≤ n ≤ 2 * r ^ 2`, singleton
sets already yield `(Finset.coverFreeLength n 1 r : ℝ) ≤ 2 * (r ^ 2 * log n / log r)`. -/
theorem coverFreeLength_one_le_two_mul_of_le_two_mul_sq {n r : ℕ}
    (hn : 2 ≤ n) (hr : 2 ≤ r) (hle : n ≤ 2 * r ^ 2) :
    (Finset.coverFreeLength n 1 r : ℝ) ≤
      2 * ((r : ℝ) ^ 2 * Real.log n / Real.log r) := by
  have hsing : Finset.coverFreeLength n 1 r ≤ n := by
    refine Finset.coverFreeLength_le_of_exists
      ⟨(Finset.univ : Finset (Fin n)).image singleton, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
        Fintype.card_fin]
    · exact Finset.isGenCoverFree_one_iff.mpr (Finset.isCoverFree_singletons r _)
  have hn_cast : (Finset.coverFreeLength n 1 r : ℝ) ≤ n := by exact_mod_cast hsing
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlogr_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr)
  have hlogn_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  by_cases hnr : n < r
  · have hlogr_le : Real.log r ≤ r :=
      (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul : (n : ℝ) * Real.log r ≤ (r : ℝ) * (2 * (r : ℝ) * Real.log n) := by
      have hn_le_r : (n : ℝ) ≤ r := by exact_mod_cast hnr.le
      have h1 : (n : ℝ) * Real.log r ≤ (r : ℝ) * (r : ℝ) := mul_le_mul hn_le_r hlogr_le
        hlogr_pos.le hr_pos.le
      have h2 : (1 : ℝ) ≤ 2 * Real.log n := by linarith
      have h3 : (r : ℝ) * (r : ℝ) * 1 ≤ (r : ℝ) * (r : ℝ) * (2 * Real.log n) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hdiv : (n : ℝ) ≤ 2 * ((r : ℝ) ^ 2 * Real.log n / Real.log r) := by
      rw [← mul_div_assoc, le_div_iff₀' hlogr_pos]
      calc
        2 * ((r : ℝ) ^ 2 * Real.log n) = (r : ℝ) * (2 * (r : ℝ) * Real.log n) := by ring
        _ ≥ (n : ℝ) * Real.log r := hmul
        _ = Real.log r * (n : ℝ) := by ring
    exact hn_cast.trans (by linarith)
  · have hrn : r ≤ n := Nat.le_of_not_lt hnr
    have hlog_ratio : 1 ≤ Real.log n / Real.log r :=
      (one_le_div hlogr_pos).mpr (Real.log_le_log hr_pos (by exact_mod_cast hrn))
    have hsq : (n : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by exact_mod_cast hle
    calc
      (Finset.coverFreeLength n 1 r : ℝ) ≤ n := hn_cast
      _ ≤ 2 * (r : ℝ) ^ 2 := hsq
      _ = 2 * ((r : ℝ) ^ 2 * 1) := by ring
      _ ≤ 2 * ((r : ℝ) ^ 2 * (Real.log n / Real.log r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ratio (sq_nonneg _))
            (by norm_num)
      _ = 2 * ((r : ℝ) ^ 2 * Real.log n / Real.log r) := by ring

/-- Conditional on `CoverFreeOneTightUpperProblem`, combining with Füredi's lower bound yields the
exact `Θ(r ^ 2 * log n / log r)` characterization of `coverFreeLength n 1 r` for all `2 ≤ r` and
`4 * r ^ 2 ≤ n`. -/
theorem coverFreeOneTightUpperProblem_theta (h : CoverFreeOneTightUpperProblem) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 2 ≤ r → 4 * r ^ 2 ≤ n →
      c * ((r : ℝ) ^ 2 * Real.log n / Real.log r) ≤ Finset.coverFreeLength n 1 r ∧
        (Finset.coverFreeLength n 1 r : ℝ) ≤ C * ((r : ℝ) ^ 2 * Real.log n / Real.log r) := by
  obtain ⟨C, hC, hup⟩ := coverFreeOneTightUpperProblem_iff_coverFreeLength.mp h
  refine ⟨1 / 27, C, by norm_num, hC, fun n r hr h4 ↦ ?_⟩
  have h2r : r < n := by nlinarith
  have hn2 : 2 ≤ n := by nlinarith
  have hlow := PaperLib.Finset.coverFreeLength_one_ge_of_lt hr h2r
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlogr_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr)
  have h4r2_pos : (0 : ℝ) < 4 * (r : ℝ) ^ 2 := by positivity
  let x : ℝ := (n : ℝ) / (4 * (r : ℝ) ^ 2)
  have hx1 : 1 ≤ x := (one_le_div h4r2_pos).mpr (by exact_mod_cast h4)
  have hx_pos : 0 < x := by linarith
  have hn_eq : (n : ℝ) = x * (4 * (r : ℝ) ^ 2) := by
    simp only [x]
    field_simp
  have h4r2_le_r4 : 4 * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
    have : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 4 ≤ r ^ 2)
    nlinarith [sq_nonneg (r : ℝ)]
  have hlog4r2 : Real.log (4 * (r : ℝ) ^ 2) ≤ 4 * Real.log r := by
    have h1 : Real.log (4 * (r : ℝ) ^ 2) ≤ Real.log ((r : ℝ) ^ 4) :=
      Real.log_le_log h4r2_pos h4r2_le_r4
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogn_le : Real.log n ≤ (x - 1) + 4 * Real.log r := by
    rw [hn_eq, Real.log_mul hx_pos.ne' h4r2_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h4logr : 1 ≤ 4 * Real.log r := by
    have : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr)
    linarith
  have hlogn_mul : Real.log n ≤ 4 * x * Real.log r := by
    have h0 : 0 ≤ (x - 1) * (4 * Real.log r - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hratio_le_n : (r : ℝ) ^ 2 * Real.log n / Real.log r ≤ n := by
    rw [div_le_iff₀ hlogr_pos]
    calc
      (r : ℝ) ^ 2 * Real.log n ≤ (r : ℝ) ^ 2 * (4 * x * Real.log r) :=
        mul_le_mul_of_nonneg_left hlogn_mul (sq_nonneg _)
      _ = (x * (4 * (r : ℝ) ^ 2)) * Real.log r := by ring
      _ = (n : ℝ) * Real.log r := by rw [hn_eq]
  rw [min_eq_right hratio_le_n] at hlow
  exact ⟨hlow, hup n r hn2 hr⟩

end CoverFreeOneProblem

/-! ### 2. Tight Upper Bound for Randomized Non-Adaptive Algorithms -/

section RandNonAdaptiveProblem

/-- Transport a non-adaptive MIS strategy along a vertex equivalence `e : V₁ ≃ V₂`. -/
def MisNonAdaptiveStrategy.mapEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (S : MisNonAdaptiveStrategy V₁) : MisNonAdaptiveStrategy V₂ where
  queries := S.queries.map (Finset.mapEmbedding e.toEmbedding).toEmbedding
  reconstruct ans :=
    (S.reconstruct fun Q₁ ↦ (ans (Q₁.map e.toEmbedding)).map e.symm.toEmbedding).comap e.symm

/-- Cardinality of queries is preserved by `MisNonAdaptiveStrategy.mapEquiv`. -/
@[simp, grind =]
theorem MisNonAdaptiveStrategy.card_queries_mapEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (S : MisNonAdaptiveStrategy V₁) :
    (S.mapEquiv e).queries.card = S.queries.card :=
  Finset.card_map _

private lemma isMisOracle_comap_equiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) {G : SimpleGraph V₂}
    {oracle : Finset V₂ → Finset V₂} (horacle : IsMisOracle G oracle) :
    IsMisOracle (G.comap e) fun Q₁ ↦ (oracle (Q₁.map e.toEmbedding)).map e.symm.toEmbedding := by
  rw [isMisOracle_def] at horacle ⊢
  intro Q₁
  have hmax := horacle (Q₁.map e.toEmbedding)
  rw [isMaximalIndepOn_def] at hmax ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyQ := hmax.1 (Finset.mem_coe.mpr hy)
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hyQ
    obtain ⟨z, hz, hzEq⟩ := hyQ
    simpa [e.symm_apply_eq.mpr hzEq.symm] using hz
  · intro a ha b hb hab hadj
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact hmax.2.1 ha' hb' (fun h ↦ hab (congrArg e.symm h)) (by simpa using hadj)
  · intro x hxQ hxI
    have hexQ : e x ∈ ((Q₁.map e.toEmbedding : Finset V₂) : Set V₂) := by
      simp [Finset.mem_coe.mp hxQ]
    have hexI : e x ∉ ((oracle (Q₁.map e.toEmbedding) : Finset V₂) : Set V₂) := by
      intro hmem
      apply hxI
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
      exact ⟨e x, hmem, e.symm_apply_apply x⟩
    obtain ⟨y, hyO, hyAdj⟩ := hmax.2.2 (e x) hexQ hexI
    refine ⟨e.symm y, ?_, ?_⟩
    · simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
      exact ⟨y, hyO, rfl⟩
    · simpa using hyAdj

private lemma eval_mapEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (S : MisNonAdaptiveStrategy V₁)
    (oracle : Finset V₂ → Finset V₂) :
    (S.mapEquiv e).eval oracle =
      (S.eval fun Q₁ ↦ (oracle (Q₁.map e.toEmbedding)).map e.symm.toEmbedding).comap e.symm := by
  classical
  rw [MisNonAdaptiveStrategy.eval_def, MisNonAdaptiveStrategy.eval_def]
  dsimp only [MisNonAdaptiveStrategy.mapEquiv]
  congr 1
  congr 1
  ext Q₁
  by_cases hQ₁ : Q₁ ∈ S.queries
  · have hmem : Q₁.map e.toEmbedding ∈
        S.queries.map (Finset.mapEmbedding e.toEmbedding).toEmbedding :=
      Finset.mem_map.mpr ⟨Q₁, hQ₁, rfl⟩
    simp [hQ₁, hmem]
  · have hnmem : Q₁.map e.toEmbedding ∉
        S.queries.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
      intro hmem
      obtain ⟨Q', hQ', hEq⟩ := Finset.mem_map.mp hmem
      exact hQ₁ ((Finset.mapEmbedding e.toEmbedding).injective hEq ▸ hQ')
    simp [hQ₁, hnmem]

private lemma ncard_neighborSet_comap_equiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (G : SimpleGraph V₂) (v : V₁) :
    ((G.comap e).neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
  have himg : e '' ((G.comap e).neighborSet v) = G.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, comap_adj]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ hw ▸ hu, fun hw ↦ ⟨e.symm w, by simpa using hw, e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Tight upper bound problem for randomized non-adaptive MIS graph reconstruction: does there
exist a constant `C > 0` such that for all `1 ≤ Δ` and `2 * Δ ≤ n`, there is a randomized
non-adaptive algorithm on `Fin n` using at most `C * (Δ ^ 2 * log (n / Δ))` queries and
reconstructing every graph of maximum degree at most `Δ` with probability at least `1 - 1 / n`? -/
@[expose]
def RandNonAdaptiveTightUpperProblem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n Δ : ℕ, 1 ≤ Δ → 2 * Δ ≤ n →
    ∃ 𝒜 : PMF (MisNonAdaptiveStrategy (Fin n)),
      ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ (1 - 1 / (n : ℝ)) ∧
      ∀ S ∈ 𝒜.support,
        (S.queries.card : ℝ) ≤ C * ((Δ : ℝ) ^ 2 * Real.log ((n : ℝ) / Δ))

/-- Definitional unfolding of `RandNonAdaptiveTightUpperProblem`. -/
theorem randNonAdaptiveTightUpperProblem_def :
    RandNonAdaptiveTightUpperProblem ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n Δ : ℕ, 1 ≤ Δ → 2 * Δ ≤ n →
        ∃ 𝒜 : PMF (MisNonAdaptiveStrategy (Fin n)),
          ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ (1 - 1 / (n : ℝ)) ∧
          ∀ S ∈ 𝒜.support,
            (S.queries.card : ℝ) ≤ C * ((Δ : ℝ) ^ 2 * Real.log ((n : ℝ) / Δ)) :=
  Iff.rfl

/-- Universe-polymorphic elimination of `RandNonAdaptiveTightUpperProblem` to any finite vertex
type `V`. -/
theorem RandNonAdaptiveTightUpperProblem.exists_pmf.{u} (h : RandNonAdaptiveTightUpperProblem) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type u) [Fintype V] (Δ : ℕ),
      1 ≤ Δ → 2 * Δ ≤ Fintype.card V →
      ∃ 𝒜 : PMF (MisNonAdaptiveStrategy V),
        ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ (1 - 1 / (Fintype.card V : ℝ)) ∧
        ∀ S ∈ 𝒜.support,
          (S.queries.card : ℝ) ≤
            C * ((Δ : ℝ) ^ 2 * Real.log ((Fintype.card V : ℝ) / Δ)) := by
  obtain ⟨C, hC, hmain⟩ := h
  refine ⟨C, hC, fun V _ Δ hΔ h2Δ ↦ ?_⟩
  obtain ⟨𝒜, hrec, hq⟩ := hmain (Fintype.card V) Δ hΔ h2Δ
  rw [reconstructsWithProb_def] at hrec
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let 𝒜' : PMF (MisNonAdaptiveStrategy V) := 𝒜.map (MisNonAdaptiveStrategy.mapEquiv e)
  refine ⟨𝒜', ?_, fun S' hS' ↦ ?_⟩
  · rw [reconstructsWithProb_def]
    intro G hG oracle horacle
    have hdeg : ∀ v : Fin (Fintype.card V), ((G.comap e).neighborSet v).ncard ≤ Δ := fun v ↦ by
      rw [ncard_neighborSet_comap_equiv]
      exact hG (e v)
    let oracle₁ : Finset (Fin (Fintype.card V)) → Finset (Fin (Fintype.card V)) :=
      fun Q₁ ↦ (oracle (Q₁.map e.toEmbedding)).map e.symm.toEmbedding
    have ho₁ : IsMisOracle (G.comap e) oracle₁ := isMisOracle_comap_equiv e horacle
    have hprob := hrec hdeg oracle₁ ho₁
    have hsub : {S : MisNonAdaptiveStrategy (Fin (Fintype.card V)) | S.eval oracle₁ = G.comap e} ⊆
        MisNonAdaptiveStrategy.mapEquiv e ⁻¹'
          {S' : MisNonAdaptiveStrategy V | S'.eval oracle = G} := by
      intro S hS
      change (S.mapEquiv e).eval oracle = G
      rw [eval_mapEquiv, hS]
      ext u v
      simp [e]
    have hmeas : 𝒜.toOuterMeasure
          {S : MisNonAdaptiveStrategy (Fin (Fintype.card V)) | S.eval oracle₁ = G.comap e} ≤
        𝒜'.toOuterMeasure {S' : MisNonAdaptiveStrategy V | S'.eval oracle = G} := by
      dsimp only [𝒜']
      rw [PMF.toOuterMeasure_map_apply]
      exact 𝒜.toOuterMeasure.mono hsub
    have hne : 𝒜'.toOuterMeasure {S' : MisNonAdaptiveStrategy V | S'.eval oracle = G} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((𝒜'.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
          ((𝒜'.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)))
    exact hprob.trans (by simpa [reconstructProb_def] using ENNReal.toReal_mono hne hmeas)
  · rw [PMF.mem_support_map_iff] at hS'
    obtain ⟨S, hS, rfl⟩ := hS'
    simpa using hq S hS

/-- Any solution to `RandNonAdaptiveTightUpperProblem` yields an `O(Δ ^ 2 * log n)` randomized
non-adaptive upper bound as well (strictly improving `log n` to `log (n / Δ)`). -/
theorem RandNonAdaptiveTightUpperProblem.implies_log_n (h : RandNonAdaptiveTightUpperProblem) :
    ∃ C : ℝ, 0 < C ∧ ∀ n Δ : ℕ, 1 ≤ Δ → 2 * Δ ≤ n →
      ∃ 𝒜 : PMF (MisNonAdaptiveStrategy (Fin n)),
        ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ (1 - 1 / (n : ℝ)) ∧
        ∀ S ∈ 𝒜.support, (S.queries.card : ℝ) ≤ C * ((Δ : ℝ) ^ 2 * Real.log n) := by
  obtain ⟨C, hC, hmain⟩ := h
  refine ⟨C, hC, fun n Δ hΔ h2Δ ↦ ?_⟩
  obtain ⟨𝒜, hrec, hq⟩ := hmain n Δ hΔ h2Δ
  refine ⟨𝒜, hrec, fun S hS ↦ (hq S hS).trans ?_⟩
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv_le : (n : ℝ) / Δ ≤ n := div_le_self hn_pos.le hΔ_ge1
  have hlog_le : Real.log ((n : ℝ) / Δ) ≤ Real.log n :=
    Real.log_le_log (by positivity) hdiv_le
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)) hC.le

/-- In the complementary regime `n < 2 * Δ`, deterministic pair queries already achieve
exact reconstruction (`ReconstructsWithProb ... 1`) using at most `2 * Δ ^ 2` queries. -/
theorem exists_reconstructsWithProb_one_le_two_mul_sq {n Δ : ℕ} (hn : n < 2 * Δ) :
    ∃ 𝒜 : PMF (MisNonAdaptiveStrategy (Fin n)),
      ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ 1 ∧
      ∀ S ∈ 𝒜.support, S.queries.card ≤ 2 * Δ ^ 2 := by
  classical
  have hex := (exists_misNonAdaptiveStrategy_iff_exists_isMisQueryScheme Δ
    ((Finset.univ : Finset (Fin n)).powersetCard 2).card).mpr
    ⟨_, le_rfl, exists_isMisQueryScheme_powersetCard_two Δ⟩
  obtain ⟨S, hScard, hSrec⟩ := hex
  rw [MisNonAdaptiveStrategy.reconstructsWithin_def] at hSrec
  refine ⟨PMF.pure S, ?_, fun S' hS' ↦ ?_⟩
  · rw [reconstructsWithProb_def]
    intro G hG oracle horacle
    rw [reconstructProb_pure_of_eq (hSrec hG oracle horacle)]
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hS'
    subst hS'
    have hchoose : ((Finset.univ : Finset (Fin n)).powersetCard 2).card ≤ 2 * Δ ^ 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
      have h1 : n * (n - 1) ≤ (2 * Δ) * (2 * Δ) := Nat.mul_le_mul hn.le (by omega)
      have h2 : (2 * Δ) * (2 * Δ) / 2 = 2 * Δ ^ 2 := by
        rw [show (2 * Δ) * (2 * Δ) = 2 * (2 * Δ ^ 2) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      exact (Nat.div_le_div_right h1).trans_eq h2
    exact hScard.trans hchoose

end RandNonAdaptiveProblem

/-! ### 3. Subcubic Deterministic Adaptive Algorithms -/

section DetAdaptiveProblem

/-- Weaken the depth bound of a deterministic adaptive MIS strategy without changing its
evaluation. -/
@[expose]
def MisAdaptiveStrategy.weaken {V : Type*} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    MisAdaptiveStrategy V t₁ → MisAdaptiveStrategy V t₂
  | .done G => .done G
  | .query Q next =>
      match t₂, h with
      | 0, h0 => absurd h0 (Nat.not_succ_le_zero _)
      | _ + 1, h' => .query Q fun r ↦ (next r).weaken (Nat.le_of_succ_le_succ h')

/-- Weakening depth preserves `MisAdaptiveStrategy.eval`. -/
@[simp, grind =]
theorem MisAdaptiveStrategy.eval_weaken {V : Type*} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (S : MisAdaptiveStrategy V t₁) (oracle : Finset V → Finset V) :
    (S.weaken h).eval oracle = S.eval oracle := by
  induction S generalizing t₂ with
  | done G => simp [MisAdaptiveStrategy.weaken]
  | query Q next ih =>
    cases t₂ with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ t₂' => exact ih _ (Nat.le_of_succ_le_succ h)

private def adaptiveOfList {V : Type*} [DecidableEq V]
    (rec : (Finset V → Finset V) → SimpleGraph V) :
    (qs : List (Finset V)) → (Finset V → Finset V) → MisAdaptiveStrategy V qs.length
  | [], acc => .done (rec acc)
  | Q :: qs, acc =>
      .query Q fun resp ↦
        adaptiveOfList rec qs (fun Q' ↦ if Q' = Q then resp else acc Q')

private lemma eval_adaptiveOfList {V : Type*} [DecidableEq V]
    (rec : (Finset V → Finset V) → SimpleGraph V) :
    ∀ (qs : List (Finset V)) (acc oracle : Finset V → Finset V),
      (adaptiveOfList rec qs acc).eval oracle =
        rec (fun Q' ↦ if Q' ∈ qs then oracle Q' else acc Q')
  | [], acc, oracle => by simp [adaptiveOfList]
  | Q :: qs, acc, oracle => by
      dsimp only [adaptiveOfList, MisAdaptiveStrategy.eval_query]
      rw [eval_adaptiveOfList rec qs _ oracle]
      congr 1
      ext Q'
      by_cases hmem : Q' ∈ qs <;> by_cases hEq : Q' = Q <;> simp [hmem, hEq]

/-- Every query scheme `𝒬` for maximum degree `Δ` induces a deterministic adaptive strategy of
depth `𝒬.card` reconstructing all graphs of maximum degree at most `Δ`. -/
theorem exists_misAdaptiveStrategy_of_isMisQueryScheme {V : Type*} [Finite V] {Δ : ℕ}
    {𝒬 : Finset (Finset V)} (h𝒬 : IsMisQueryScheme Δ 𝒬) :
    ∃ S : MisAdaptiveStrategy V 𝒬.card, S.ReconstructsWithin Δ := by
  classical
  obtain ⟨S₀, hScard, hSrec⟩ :=
    (exists_misNonAdaptiveStrategy_iff_exists_isMisQueryScheme Δ 𝒬.card).mpr ⟨𝒬, le_rfl, h𝒬⟩
  rw [MisNonAdaptiveStrategy.reconstructsWithin_def] at hSrec
  let S₁ : MisAdaptiveStrategy V S₀.queries.toList.length :=
    adaptiveOfList S₀.reconstruct S₀.queries.toList (fun _ ↦ ∅)
  have hlen : S₀.queries.toList.length ≤ 𝒬.card := by simpa [Finset.length_toList] using hScard
  refine ⟨S₁.weaken hlen, ?_⟩
  rw [MisAdaptiveStrategy.reconstructsWithin_def]
  intro G hG oracle horacle
  rw [MisAdaptiveStrategy.eval_weaken]
  have hev : S₁.eval oracle = S₀.eval oracle := by
    dsimp only [S₁]
    rw [eval_adaptiveOfList, MisNonAdaptiveStrategy.eval_def]
    congr 1
    ext Q'
    by_cases hmem : Q' ∈ S₀.queries <;> simp [hmem]
  rw [hev]
  exact hSrec hG oracle horacle

/-- Transport a deterministic adaptive MIS strategy along a vertex equivalence `e : V₁ ≃ V₂`. -/
@[expose]
def MisAdaptiveStrategy.mapEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) :
    ∀ {t : ℕ}, MisAdaptiveStrategy V₁ t → MisAdaptiveStrategy V₂ t
  | _, .done G => .done (G.comap e.symm)
  | _, .query Q next =>
      .query (Q.map e.toEmbedding) fun resp ↦
        (next (resp.map e.symm.toEmbedding)).mapEquiv e

/-- Evaluation law for `MisAdaptiveStrategy.mapEquiv`. -/
@[simp, grind =]
theorem MisAdaptiveStrategy.eval_mapEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) :
    ∀ {t : ℕ} (S : MisAdaptiveStrategy V₁ t) (oracle : Finset V₂ → Finset V₂),
      (S.mapEquiv e).eval oracle =
        (S.eval fun Q₁ ↦ (oracle (Q₁.map e.toEmbedding)).map e.symm.toEmbedding).comap e.symm
  | _, .done _, _ => rfl
  | _, .query Q next, oracle =>
      MisAdaptiveStrategy.eval_mapEquiv e
        (next ((oracle (Q.map e.toEmbedding)).map e.symm.toEmbedding)) oracle

/-- Subcubic upper bound problem for deterministic adaptive MIS graph reconstruction: does there
exist a deterministic adaptive algorithm using `o(Δ ^ 3 * log (n / Δ))` queries (uniformly for
sufficiently large `Δ` and `2 * Δ ≤ n`) to reconstruct every graph of maximum degree at most
`Δ`? -/
@[expose]
def DetAdaptiveSubcubicProblem : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, 1 ≤ Δ₀ ∧ ∀ n Δ : ℕ, Δ₀ ≤ Δ → 2 * Δ ≤ n →
    ∃ t : ℕ, (t : ℝ) ≤ ε * ((Δ : ℝ) ^ 3 * Real.log ((n : ℝ) / Δ)) ∧
      ∃ S : MisAdaptiveStrategy (Fin n) t, S.ReconstructsWithin Δ

/-- Definitional unfolding of `DetAdaptiveSubcubicProblem`. -/
theorem detAdaptiveSubcubicProblem_def :
    DetAdaptiveSubcubicProblem ↔
      ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, 1 ≤ Δ₀ ∧ ∀ n Δ : ℕ, Δ₀ ≤ Δ → 2 * Δ ≤ n →
        ∃ t : ℕ, (t : ℝ) ≤ ε * ((Δ : ℝ) ^ 3 * Real.log ((n : ℝ) / Δ)) ∧
          ∃ S : MisAdaptiveStrategy (Fin n) t, S.ReconstructsWithin Δ :=
  Iff.rfl

/-- Equivalence between `DetAdaptiveSubcubicProblem` (`2 * Δ ≤ n`) and its large-ratio variant
(`∃ K ≥ 2, K * Δ ≤ n`), since for `2 * Δ ≤ n < K * Δ` all `(n.choose 2)` pair queries give a
deterministic adaptive strategy of depth `O_K(Δ ^ 2) = o(Δ ^ 3)`. -/
theorem detAdaptiveSubcubicProblem_iff_large_ratio :
    DetAdaptiveSubcubicProblem ↔
      ∀ ε : ℝ, 0 < ε → ∃ Δ₀ K : ℕ, 1 ≤ Δ₀ ∧ 2 ≤ K ∧ ∀ n Δ : ℕ, Δ₀ ≤ Δ → K * Δ ≤ n →
        ∃ t : ℕ, (t : ℝ) ≤ ε * ((Δ : ℝ) ^ 3 * Real.log ((n : ℝ) / Δ)) ∧
          ∃ S : MisAdaptiveStrategy (Fin n) t, S.ReconstructsWithin Δ := by
  constructor
  · intro h ε hε
    obtain ⟨Δ₀, hΔ₀, hmain⟩ := h ε hε
    exact ⟨Δ₀, 2, hΔ₀, le_rfl, fun n Δ hΔ h2 ↦ hmain n Δ hΔ h2⟩
  · intro h ε hε
    obtain ⟨Δ₁, K, hΔ₁, hK2, hmain⟩ := h ε hε
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    let Δ₀ : ℕ := max Δ₁ (Nat.ceil ((K : ℝ) ^ 2 / ε) + 1)
    refine ⟨Δ₀, le_trans hΔ₁ (le_max_left _ _), fun n Δ hΔ h2Δ ↦ ?_⟩
    by_cases hlarge : K * Δ ≤ n
    · exact hmain n Δ ((le_max_left _ _).trans hΔ) hlarge
    · have hlt : n < K * Δ := Nat.lt_of_not_ge hlarge
      obtain ⟨S, hS⟩ := exists_misAdaptiveStrategy_of_isMisQueryScheme
        (exists_isMisQueryScheme_powersetCard_two (V := Fin n) Δ)
      refine ⟨((Finset.univ : Finset (Fin n)).powersetCard 2).card, ?_, S, hS⟩
      have hcard_le : (((Finset.univ : Finset (Fin n)).powersetCard 2).card : ℝ) ≤
          ((K : ℝ) ^ 2 / 2) * (Δ : ℝ) ^ 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
        have hnK : (n : ℝ) ≤ K * Δ := by exact_mod_cast hlt.le
        have h1 : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) / 2 := by
          have hdiv : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast Nat.div_mul_le_self (n * (n - 1)) 2
          have hsub : ((n * (n - 1) : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left n (Nat.sub_le n 1)
          linarith
        have h2 : (n : ℝ) * (n : ℝ) / 2 ≤ ((K : ℝ) ^ 2 / 2) * (Δ : ℝ) ^ 2 := by
          have : (n : ℝ) * (n : ℝ) ≤ (K * (Δ : ℝ)) * (K * (Δ : ℝ)) :=
            mul_le_mul hnK hnK (Nat.cast_nonneg n) (by positivity)
          linarith
        exact h1.trans h2
      have hΔ_ge : (K : ℝ) ^ 2 / ε ≤ (Δ : ℝ) := by
        have hceil : Nat.ceil ((K : ℝ) ^ 2 / ε) ≤ Δ :=
          le_trans (by omega) ((le_max_right _ _).trans hΔ)
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
      have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
      have hlog_ge : 1 / 2 ≤ Real.log ((n : ℝ) / Δ) := by
        have hdiv2 : (2 : ℝ) ≤ (n : ℝ) / Δ := (le_div_iff₀ hΔ_pos).mpr (by exact_mod_cast h2Δ)
        exact hlog2.le.trans (Real.log_le_log (by norm_num) hdiv2)
      have hεK : ((K : ℝ) ^ 2 / 2) * (Δ : ℝ) ^ 2 ≤ ε * ((Δ : ℝ) ^ 3 * (1 / 2)) := by
        have hK_le : (K : ℝ) ^ 2 ≤ ε * (Δ : ℝ) := (div_le_iff₀' hε).mp hΔ_ge
        nlinarith [sq_nonneg (Δ : ℝ)]
      have hεlog : ε * ((Δ : ℝ) ^ 3 * (1 / 2)) ≤ ε * ((Δ : ℝ) ^ 3 * Real.log ((n : ℝ) / Δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ge (by positivity)) hε.le
      exact hcard_le.trans (hεK.trans hεlog)

/-- Universe-polymorphic elimination of `DetAdaptiveSubcubicProblem` to any finite vertex type
`V`. -/
theorem DetAdaptiveSubcubicProblem.exists_strategy.{u} (h : DetAdaptiveSubcubicProblem) :
    ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, 1 ≤ Δ₀ ∧ ∀ (V : Type u) [Fintype V] (Δ : ℕ),
      Δ₀ ≤ Δ → 2 * Δ ≤ Fintype.card V →
      ∃ t : ℕ, (t : ℝ) ≤ ε * ((Δ : ℝ) ^ 3 * Real.log ((Fintype.card V : ℝ) / Δ)) ∧
        ∃ S : MisAdaptiveStrategy V t, S.ReconstructsWithin Δ := by
  intro ε hε
  obtain ⟨Δ₀, hΔ₀, hmain⟩ := h ε hε
  refine ⟨Δ₀, hΔ₀, fun V _ Δ hΔ h2Δ ↦ ?_⟩
  obtain ⟨t, ht, S, hS⟩ := hmain (Fintype.card V) Δ hΔ h2Δ
  rw [MisAdaptiveStrategy.reconstructsWithin_def] at hS
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨t, ht, S.mapEquiv e, ?_⟩
  rw [MisAdaptiveStrategy.reconstructsWithin_def]
  intro G hG oracle horacle
  have hdeg : ∀ v : Fin (Fintype.card V), ((G.comap e).neighborSet v).ncard ≤ Δ := fun v ↦ by
    rw [ncard_neighborSet_comap_equiv]
    exact hG (e v)
  let oracle₁ : Finset (Fin (Fintype.card V)) → Finset (Fin (Fintype.card V)) :=
    fun Q₁ ↦ (oracle (Q₁.map e.toEmbedding)).map e.symm.toEmbedding
  rw [MisAdaptiveStrategy.eval_mapEquiv, hS hdeg oracle₁ (isMisOracle_comap_equiv e horacle)]
  ext u v
  simp [e]

/-- Any solution to `DetAdaptiveSubcubicProblem` also yields `o(Δ ^ 3 * log n)` deterministic
adaptive query complexity. -/
theorem DetAdaptiveSubcubicProblem.implies_subcubic_log_n (h : DetAdaptiveSubcubicProblem) :
    ∀ ε : ℝ, 0 < ε → ∃ Δ₀ : ℕ, 1 ≤ Δ₀ ∧ ∀ n Δ : ℕ, Δ₀ ≤ Δ → 2 * Δ ≤ n →
      ∃ t : ℕ, (t : ℝ) ≤ ε * ((Δ : ℝ) ^ 3 * Real.log n) ∧
        ∃ S : MisAdaptiveStrategy (Fin n) t, S.ReconstructsWithin Δ := by
  intro ε hε
  obtain ⟨Δ₀, hΔ₀, hmain⟩ := h ε hε
  refine ⟨Δ₀, hΔ₀, fun n Δ hΔ h2Δ ↦ ?_⟩
  obtain ⟨t, ht, S, hS⟩ := hmain n Δ hΔ h2Δ
  refine ⟨t, ht.trans ?_, S, hS⟩
  have hΔ_ge1 : (1 : ℝ) ≤ Δ := by exact_mod_cast (le_trans hΔ₀ hΔ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log ((n : ℝ) / Δ) ≤ Real.log n :=
    Real.log_le_log (by positivity) (div_le_self hn_pos.le hΔ_ge1)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hε.le

end DetAdaptiveProblem

end Papers.arxiv_2404_03472
