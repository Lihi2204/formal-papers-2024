module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.NeighborBounds
public import Papers.arxiv_2405_13914.HallEquipartition
public import Papers.arxiv_2405_13914.Concentration
public import Papers.arxiv_2405_13914.NonConcentration

/-!
# Optimal Coloring Structure Theorem, Concentration, and Non-Concentration of `χ(G(n, p))`

This module combines the neighborhood triangle bounds, the random equipartition Hall argument,
the vertex-exposure martingale concentration bound, and the Heckel–sprinkling non-concentration
couplings to establish the main structural and fluctuation results (`arXiv:2405.13914v2`) for the
chromatic number of very dense random graphs `G(Fin n, p n)` in `n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`:

1. **Optimal coloring structure theorem**:
   superpolynomial decay of `¬ IsGoodRemainderBase` and
   `¬ HasNearPerfectMatching (remainderGraph G)` in `G(Fin n, q n)`
   (`isSuperpolyDecay_not_hasNearPerfectMatching_remainderGraph`), yielding
   `whp_hasNearPerfectMatching_remainderGraph` and resolving the `r = 3` case
   `cliqueMatchingRemainderConjecture_three` of `CliqueMatchingRemainderConjecture`.
2. **Asymptotic `K₄`-freeness, exact `whp` chromatic formulas, and mean error control**:
   `L¹` vanishing of `cliqueNum 4 G` for `q ≪ n^{-2/3}`, `whp_cliqueFree_four`, exact
   high-probability formulas `whp_chromaticNumber_eq_ceil_six`,
   `whp_chromaticNumber_eq_ceil_two`, and `whp_chromaticNum_eq_div_two`, together with a uniform
   `O(1)` bound on the mean approximation error between `𝔼[chromaticNum G]` under `G(Fin n, p n)`
   and `(n - 𝔼[maxTriangleMatchingSize]) / 2`.
3. **Concentration and smooth non-concentration of `χ(G(Fin n, p n))`**:
   uniform-constant `O(n^{3/2} (1 - p)^{3/2})` concentration around `𝔼[χ(G(Fin n, p n))]`
   (`exists_const_chromaticNum_concentration`, `chromaticNum_concentration`) and
   absolute-constant smooth non-concentration along infinitely many `n` on intervals and bounded
   sets of width at most `c n^{3/2} (1 - p)^{3/2}`
   (`exists_abs_const_frequently_chromaticNum_not_concentrated`,
   `frequently_chromaticNum_not_concentrated`,
   `frequently_chromaticNum_not_concentrated_of_diam_le`).

## Main declarations

- `Papers.«arxiv-2405.13914».isSuperpolyDecay_not_hasNearPerfectMatching_remainderGraph`,
  `Papers.«arxiv-2405.13914».whp_hasNearPerfectMatching_remainderGraph`
- `Papers.«arxiv-2405.13914».cliqueMatchingRemainderConjecture_three`
- `Papers.«arxiv-2405.13914».whp_cliqueFree_four`,
  `Papers.«arxiv-2405.13914».whp_cliqueFree_four_and_hasNearPerfectMatching_compl`,
  `Papers.«arxiv-2405.13914».whp_chromaticNumber_eq_ceil_six`,
  `Papers.«arxiv-2405.13914».whp_chromaticNumber_eq_ceil_two`,
  `Papers.«arxiv-2405.13914».whp_chromaticNum_eq_div_two`
- `Papers.«arxiv-2405.13914».eventually_abs_integral_chromaticNum_sub_half_le_one`
- `Papers.«arxiv-2405.13914».exists_const_chromaticNum_concentration`,
  `Papers.«arxiv-2405.13914».chromaticNum_concentration`
- `Papers.«arxiv-2405.13914».exists_abs_const_frequently_chromaticNum_not_concentrated`,
  `Papers.«arxiv-2405.13914».frequently_chromaticNum_not_concentrated`,
  `Papers.«arxiv-2405.13914».frequently_chromaticNum_not_concentrated_of_diam_le`

## Source correspondence

- Section 1 (`\label{structure}`, `\label{chi}`, `\label{main1}`, `\label{main2}`):
  `whp_hasNearPerfectMatching_remainderGraph`, `whp_chromaticNumber_eq_ceil_six`,
  `exists_const_chromaticNum_concentration`, `chromaticNum_concentration`,
  `exists_abs_const_frequently_chromaticNum_not_concentrated`,
  `frequently_chromaticNum_not_concentrated`.
- Section 2 (`\label{chi}`): `whp_chromaticNumber_eq_ceil_two`, `whp_chromaticNum_eq_div_two`.
- Section 8 (`\label{conj:structure}`, case `r = 3`): `cliqueMatchingRemainderConjecture_three`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Optimal coloring structure theorem and `r = 3` remainder conjecture -/

/-- Equivalence between `IsGoodRemainderBase` and regularity plus absence of bad neighborhood
sets of size at most `n / 2`. -/
theorem isGoodRemainderBase_iff_not_isBadNeighborSet {n : ℕ} {q : unitInterval} {ω₀ δ : ℝ}
    {G : SimpleGraph (Fin n)} :
    IsGoodRemainderBase n q ω₀ δ G ↔
      IsRegularGraph n q ω₀ G ∧
        ∀ T : Finset (Fin n), 2 * #T ≤ n → ¬ IsBadNeighborSet δ G T := by
  simp [isGoodRemainderBase_def, not_isBadNeighborSet_iff]

/-- Superpolynomial decay of the probability that `G(Fin n, q n)` fails `IsGoodRemainderBase`
throughout `n⁻¹ log n ≪ q ≪ n^{-2/3}` for any `δ > 0`. -/
theorem isSuperpolyDecay_not_isGoodRemainderBase {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    IsSuperpolyDecay (fun n : ℕ ↦ (G(Fin n, q n)).real
      {G : SimpleGraph (Fin n) | ¬ IsGoodRemainderBase n (q n) (regularScale q n) δ G}) := by
  refine ((isSuperpolyDecay_not_isRegularGraph hlo hhi).add
    (isSuperpolyDecay_exists_isBadNeighborSet hlo hhi hδ)).of_eventually_abs_le
      (Eventually.of_forall fun n ↦ ?_)
  rw [abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
  have hcov : {G : SimpleGraph (Fin n) | ¬ IsGoodRemainderBase n (q n) (regularScale q n) δ G} ⊆
      {G | ¬ IsRegularGraph n (q n) (regularScale q n) G} ∪
        {G | ∃ T : Finset (Fin n), 2 * #T ≤ n ∧ IsBadNeighborSet δ G T} := by
    intro G hG
    rw [Set.mem_ofPred_eq, isGoodRemainderBase_iff_not_isBadNeighborSet, not_and_or] at hG
    rcases hG with hreg | hbad
    · exact Or.inl hreg
    · push Not at hbad
      exact Or.inr hbad
  exact (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- **Superpolynomial failure decay for near-perfect matchings in `G - S(G)`**: for any
`q : ℕ → unitInterval` satisfying `n⁻¹ log n ≪ q ≪ n^{-2/3}`, the probability that
`remainderGraph G` fails to admit a near-perfect matching under `G(Fin n, q n)` decays
faster than every negative power of `n`. -/
theorem isSuperpolyDecay_not_hasNearPerfectMatching_remainderGraph {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    IsSuperpolyDecay (fun n : ℕ ↦ (G(Fin n, q n)).real
      {G : SimpleGraph (Fin n) | ¬ HasNearPerfectMatching (remainderGraph G)}) := by
  refine (isSuperpolyDecay_not_isGoodRemainderBase hlo hhi
    (by norm_num : (0 : ℝ) < 1 / 2)).of_eventually_abs_le ?_
  filter_upwards [eventually_hasNearPerfectMatching_remainderGraph_of_isGoodRemainderBase hlo hhi
    (by norm_num : (1 / 2 : ℝ) < 1)] with n hn
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (fun G hnot hgood ↦ hnot (hn G hgood)) (measure_ne_top _ _)

/-- **Structure Theorem for Optimal Colorings**: for `n⁻¹ log n ≪ q ≪ n^{-2/3}`, with high
probability in `G(Fin n, q n)`, removing the vertices `S(G)` of the canonical largest
triangle-matching leaves an induced subgraph `remainderGraph G` that has a near-perfect
matching. -/
theorem whp_hasNearPerfectMatching_remainderGraph {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    WhpBinomialRandom q (fun _ G ↦ HasNearPerfectMatching (remainderGraph G)) :=
  (whpBinomialRandom_iff_tendsto_compl_zero _ _).mpr
    (isSuperpolyDecay_not_hasNearPerfectMatching_remainderGraph hlo hhi).tendsto_zero

/-- Any near-perfect matching in a finite graph `H` yields a `K₂`-matching of size at least
`Fintype.card V / 2`, leaving at most one uncovered vertex. -/
theorem card_sub_two_mul_maxCliqueMatchingSize_two_le_one {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hH : HasNearPerfectMatching H) :
    Fintype.card V - 2 * maxCliqueMatchingSize 2 H ≤ 1 := by
  classical
  obtain ⟨M, hM⟩ := hH
  obtain ⟨_, hedges⟩ := hM.ncard_verts_and_edgeSet
  let _ : Fintype M.edgeSet := Fintype.ofFinite _
  let edgeVerts : Sym2 V → Finset V := fun e ↦ Finset.univ.filter (· ∈ e)
  have hev_inj : Function.Injective edgeVerts := fun e₁ e₂ heq ↦
    Sym2.ext fun x ↦ by simpa [edgeVerts] using Finset.ext_iff.mp heq x
  let F : Finset (Finset V) := M.edgeSet.toFinset.image edgeVerts
  have hF_match : IsCliqueMatching 2 H F := by
    refine ⟨?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at ht₁ ht₂
      obtain ⟨e₁, he₁, rfl⟩ := ht₁
      obtain ⟨e₂, he₂, rfl⟩ := ht₂
      rw [Set.mem_toFinset] at he₁ he₂
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      induction e₁ using Sym2.ind with | _ a₁ b₁
      induction e₂ using Sym2.ind with | _ a₂ b₂
      have hx₁' : x ∈ (s(a₁, b₁) : Sym2 V) := (Finset.mem_filter.mp hx₁).2
      have hx₂' : x ∈ (s(a₂, b₂) : Sym2 V) := (Finset.mem_filter.mp hx₂).2
      have hadj₁ : M.Adj a₁ b₁ := he₁
      have hadj₂ : M.Adj a₂ b₂ := he₂
      obtain ⟨y₁, hxy₁, he₁_eq⟩ : ∃ y₁, M.Adj x y₁ ∧ (s(a₁, b₁) : Sym2 V) = s(x, y₁) := by
        rcases Sym2.mem_iff.mp hx₁' with rfl | rfl
        · exact ⟨b₁, hadj₁, rfl⟩
        · exact ⟨a₁, hadj₁.symm, Sym2.eq_swap⟩
      obtain ⟨y₂, hxy₂, he₂_eq⟩ : ∃ y₂, M.Adj x y₂ ∧ (s(a₂, b₂) : Sym2 V) = s(x, y₂) := by
        rcases Sym2.mem_iff.mp hx₂' with rfl | rfl
        · exact ⟨b₂, hadj₂, rfl⟩
        · exact ⟨a₂, hadj₂.symm, Sym2.eq_swap⟩
      have hy : y₁ = y₂ := (hM.1 hxy₁.fst_mem).unique hxy₁ hxy₂
      rw [he₁_eq, he₂_eq, hy]
    · intro t ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      rw [Set.mem_toFinset] at he
      induction e using Sym2.ind with | _ u v
      have hadj : M.Adj u v := he
      have huv : u ≠ v := hadj.ne
      have hHuv : H.Adj u v := M.adj_sub hadj
      have hset : edgeVerts s(u, v) = {u, v} := by ext x; simp [edgeVerts, Sym2.mem_iff]
      rw [hset, isNClique_iff, Finset.card_pair huv]
      refine ⟨fun a ha b hb hab ↦ ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hHuv
      · exact hHuv.symm
      · exact absurd rfl hab
  have hF_card : #F = Fintype.card V / 2 := by
    rw [Finset.card_image_of_injective _ hev_inj, ← Set.ncard_coe_finset, Set.coe_toFinset, hedges]
  have hle := hF_match.card_le_maxCliqueMatchingSize
  omega

private lemma eventually_one_le_mul_sqrt_choose_three {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ε * √((n.choose 3 : ℝ) * (q n : ℝ) ^ 3) := by
  have hlog : ∀ᶠ n : ℕ in atTop, max 1 ((36 / ε ^ 2) ^ ((1 : ℝ) / 3)) ≤ Real.log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlo.bound zero_lt_one, hlog, eventually_ge_atTop 6] with n hlow hlg hn6
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hlg
  have hq_nn : 0 ≤ (q n : ℝ) := (q n).2.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
    abs_of_pos hlog_pos, abs_of_nonneg hq_nn] at hlow
  have hnq : Real.log (n : ℝ) ≤ (n : ℝ) * (q n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlow hn_pos.le
    have hs : (n : ℝ) * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hnq_cube : 36 / ε ^ 2 ≤ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by
    have hb : (36 / ε ^ 2) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) * (q n : ℝ) :=
      (le_max_right _ _).trans (hlg.trans hnq)
    have hp := pow_le_pow_left₀ (by positivity) hb 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow] at hp
    exact hp
  have hch_nat : n ^ 3 ≤ 36 * n.choose 3 := by
    have hdesc : n * (n - 1) * (n - 2) = 6 * n.choose 3 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.factorial] at h
      ring_nf at h ⊢
      exact h
    calc
      n ^ 3 = n * n * n := by ring
      _ ≤ (2 * (n - 1)) * (3 * (n - 2)) * n := by
        refine Nat.mul_le_mul_right n (Nat.mul_le_mul ?_ ?_) <;> omega
      _ = 6 * (n * (n - 1) * (n - 2)) := by ring
      _ = 36 * n.choose 3 := by rw [hdesc]; ring
  have hch_real : (n : ℝ) ^ 3 ≤ 36 * (n.choose 3 : ℝ) := by exact_mod_cast hch_nat
  have h36 : 36 * (1 / ε ^ 2) ≤ 36 * ((n.choose 3 : ℝ) * (q n : ℝ) ^ 3) := by
    calc
      36 * (1 / ε ^ 2) = 36 / ε ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := hnq_cube
      _ ≤ (36 * (n.choose 3 : ℝ)) * (q n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hch_real (by positivity)
      _ = 36 * ((n.choose 3 : ℝ) * (q n : ℝ) ^ 3) := by ring
  have hinv_le : 1 / ε ^ 2 ≤ (n.choose 3 : ℝ) * (q n : ℝ) ^ 3 := by linarith
  have hsq : 1 ≤ (ε * √((n.choose 3 : ℝ) * (q n : ℝ) ^ 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (div_le_iff₀' (sq_pos_of_pos hε)).mp hinv_le
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (by simpa using hsq)

/-- **Verification of `CliqueMatchingRemainderConjecture 3`**: throughout
`n⁻¹ log n ≪ q ≪ n^{-2/3}`, with high probability `G - S₃(G)` admits a `K₂`-matching covering all
but `o(√μ₃)` vertices. -/
theorem cliqueMatchingRemainderConjecture_three : CliqueMatchingRemainderConjecture 3 := by
  rw [cliqueMatchingRemainderConjecture_def]
  intro q hlo_raw hhi_raw ε hε
  have hlo_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(2 / ((3 : ℝ) - 1))) *
        (Real.log (n : ℝ)) ^ (1 / (((3 - 1).choose 2 : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n _
    have h1 : -(2 / ((3 : ℝ) - 1)) = -1 := by norm_num
    have h2 : (((3 - 1).choose 2 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1, h2, div_one, Real.rpow_neg_one, Real.rpow_one]
  have hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)) :=
    hlo_raw.congr' hlo_eq.symm .rfl
  have hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) :=
    hhi_raw.congr' .rfl (Eventually.of_forall fun _ ↦ by norm_num)
  have hwhp := whp_hasNearPerfectMatching_remainderGraph hlo hhi
  rw [whpBinomialRandom_def] at hwhp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hwhp tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ probReal_univ (μ := G(Fin _, q _)) ▸
      measureReal_mono (Set.subset_univ _) (measure_ne_top _ _))
  have h32 : (3 : ℕ).choose 2 = 3 := by decide
  rw [h32]
  filter_upwards [eventually_one_le_mul_sqrt_choose_three hlo hε] with n hmu
  refine measureReal_mono (fun G (hM : HasNearPerfectMatching (remainderGraph G)) ↦ ?_)
    (measure_ne_top _ _)
  change HasNearPerfectMatching (remainderCliqueGraph 3 G) at hM
  have hcard_rem : Fintype.card {v : Fin n // v ∉ maxCliqueMatchingVerts 3 G} =
      n - #(maxCliqueMatchingVerts 3 G) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hcov : n - #(maxCliqueMatchingVerts 3 G) -
      (3 - 1) * maxCliqueMatchingSize (3 - 1) (remainderCliqueGraph 3 G) ≤ 1 := by
    have hle := card_sub_two_mul_maxCliqueMatchingSize_two_le_one hM
    rwa [hcard_rem] at hle
  exact (by exact_mod_cast hcov : _ ≤ (1 : ℝ)).trans hmu

/-! ### 2. `4`-clique vanishing, exact `whp` chromatic formulas, and `L¹`/`L²` error bounds -/

/-- Vanishing expected number of `4`-cliques in `G(Fin n, q n)` when `q ≪ n^{-2/3}`. -/
theorem tendsto_integral_cliqueNum_four_zero {q : ℕ → unitInterval}
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n), (cliqueNum 4 G : ℝ) ∂G(Fin n, q n))
      atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (2 / 3 : ℝ) * (q n : ℝ)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    refine hhi.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), neg_neg, mul_comm]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    ?_ (by simpa using hu_lim.pow 6)
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [integral_card_cliqueFinset_four_binomialRandom]
  have hch : (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by
    exact_mod_cast (Nat.choose_le_descFactorial n 4).trans (Nat.descFactorial_le_pow n 4)
  have hu6_eq : u n ^ 6 = (n : ℝ) ^ 4 * (q n : ℝ) ^ 6 := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
      show (2 / 3 : ℝ) * ((6 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hu6_eq]
  exact mul_le_mul_of_nonneg_right hch (pow_nonneg (q n).2.1 6)

/-- High-probability `K₄`-freeness of `G(Fin n, q n)` whenever `q ≪ n^{-2/3}`. -/
theorem whp_cliqueFree_four {q : ℕ → unitInterval}
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    WhpBinomialRandom q (fun _ G ↦ G.CliqueFree 4) := by
  rw [whpBinomialRandom_iff_tendsto_compl_zero]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (tendsto_integral_cliqueNum_four_zero hhi)
  let B : Set (SimpleGraph (Fin n)) := {G | ¬ G.CliqueFree 4}
  have hpt : ∀ G : SimpleGraph (Fin n),
      B.indicator (1 : SimpleGraph (Fin n) → ℝ) G ≤ (cliqueNum 4 G : ℝ) := fun G ↦ by
    by_cases hG : G.CliqueFree 4
    · have hnB : G ∉ B := by simp [B, hG]
      rw [Set.indicator_of_notMem hnB]
      exact Nat.cast_nonneg _
    · have hB : G ∈ B := by simp [B, hG]
      rw [Set.indicator_of_mem hB, Pi.one_apply]
      rw [← cliqueNum_eq_zero_iff] at hG
      exact_mod_cast (Nat.pos_of_ne_zero hG : 1 ≤ cliqueNum 4 G)
  rw [← integral_indicator_one (Set.toFinite B).measurableSet]
  exact integral_mono (integrable_binomialRandom_of_finite _ (q n))
    (integrable_cliqueNum_binomialRandom 4 (q n)) hpt

private lemma symm_regime_bounds {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    ((fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (σ (p n) : ℝ))) ∧
      ((fun n : ℕ ↦ (σ (p n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :=
  ⟨by simpa using hlo, by simpa using hhi⟩

/-- **High-probability optimal-coloring event in `G(Fin n, p n)`**: throughout
`n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, with high probability `Gᶜ` is `K₄`-free and `remainderGraph Gᶜ`
admits a near-perfect matching. -/
theorem whp_cliqueFree_four_and_hasNearPerfectMatching_compl {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    WhpBinomialRandom p
      (fun _ G ↦ Gᶜ.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph Gᶜ)) := by
  obtain ⟨hlo', hhi'⟩ := symm_regime_bounds hlo hhi
  exact whpBinomialRandom_compl_iff.mpr
    ((whp_cliqueFree_four hhi').and (whp_hasNearPerfectMatching_remainderGraph hlo' hhi'))

/-- **Exact `whp` formula `χ(G(n, p)) = ⌈(3n - |S(Gᶜ)|) / 6⌉₊`**: throughout
`n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, with high probability in `G(Fin n, p n)`, the `ℕ∞`-valued
chromatic number equals `(⌈(3 * (n : ℝ) - (#(maxTriangleMatchingVerts Gᶜ) : ℝ)) / 6⌉₊ : ℕ∞)`. -/
theorem whp_chromaticNumber_eq_ceil_six {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    WhpBinomialRandom p (fun n G ↦ G.chromaticNumber =
      (⌈(3 * (n : ℝ) - (#(maxTriangleMatchingVerts Gᶜ) : ℝ)) / 6⌉₊ : ℕ∞)) :=
  (whp_cliqueFree_four_and_hasNearPerfectMatching_compl hlo hhi).mono
    (Eventually.of_forall fun _ _ ⟨hK4, hM⟩ ↦ by
      simpa only [compl_compl] using chromaticNumber_compl_eq_ceil_six hK4 hM)

/-- **Exact `whp` formula `χ(G(n, p)) = ⌈(n - s(Gᶜ)) / 2⌉₊`**: throughout
`n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, with high probability in `G(Fin n, p n)`, the `ℕ∞`-valued
chromatic number equals `(⌈((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2⌉₊ : ℕ∞)`. -/
theorem whp_chromaticNumber_eq_ceil_two {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    WhpBinomialRandom p (fun n G ↦ G.chromaticNumber =
      (⌈((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2⌉₊ : ℕ∞)) :=
  (whp_cliqueFree_four_and_hasNearPerfectMatching_compl hlo hhi).mono
    (Eventually.of_forall fun _ _ ⟨hK4, hM⟩ ↦ by
      simpa only [compl_compl] using chromaticNumber_compl_eq_ceil_two hK4 hM)

/-- **Exact `whp` `ℕ`-valued formula `chromaticNum G = (n - s(Gᶜ) + 1) / 2`**: throughout
`n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, with high probability in `G(Fin n, p n)`,
`chromaticNum G = (n - maxTriangleMatchingSize Gᶜ + 1) / 2`. -/
theorem whp_chromaticNum_eq_div_two {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    WhpBinomialRandom p
      (fun n G ↦ chromaticNum G = (n - maxTriangleMatchingSize Gᶜ + 1) / 2) :=
  (whp_cliqueFree_four_and_hasNearPerfectMatching_compl hlo hhi).mono
    (Eventually.of_forall fun _ _ ⟨hK4, hM⟩ ↦ by
      simpa only [compl_compl] using chromaticNum_compl_eq_of_cliqueFree_four hK4 hM)

private lemma integral_compl_binomialRandom {n : ℕ} (p : unitInterval)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G : SimpleGraph (Fin n), f Gᶜ ∂G(Fin n, p) =
      ∫ H : SimpleGraph (Fin n), f H ∂G(Fin n, σ p) := by
  rw [← map_compl_binomialRandom (Fin n) p,
    integral_map SimpleGraph.measurable_compl.aemeasurable
      (measurable_of_fintype_simpleGraph f).aestronglyMeasurable]

private lemma measureReal_compl_binomialRandom {n : ℕ} (p : unitInterval)
    (P : SimpleGraph (Fin n) → Prop) :
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) | P Gᶜ} =
      (G(Fin n, σ p)).real {H : SimpleGraph (Fin n) | P H} := by
  rw [measureReal_def, measureReal_def, ← map_compl_binomialRandom (Fin n) p,
    Measure.map_apply SimpleGraph.measurable_compl (Set.toFinite _).measurableSet]
  rfl

/-- **Mean approximation bound for `χ(G(n, p))`**: throughout `n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`,
eventually `|𝔼[χ(G(n, p))] - (n - 𝔼[s(G(n, 1 - p))]) / 2| ≤ 1`. -/
theorem eventually_abs_integral_chromaticNum_sub_half_le_one {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    ∀ᶠ n : ℕ in atTop,
      |(∫ G : SimpleGraph (Fin n), (chromaticNum G : ℝ) ∂G(Fin n, p n)) -
        ((n : ℝ) -
          ∫ H : SimpleGraph (Fin n), (maxTriangleMatchingSize H : ℝ) ∂G(Fin n, σ (p n))) / 2| ≤
        1 := by
  let q : ℕ → unitInterval := fun n ↦ σ (p n)
  obtain ⟨hlo', hhi'⟩ := symm_regime_bounds hlo hhi
  have hk4 := (tendsto_integral_cliqueNum_four_zero hhi').eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hrem := ((isSuperpolyDecay_not_hasNearPerfectMatching_remainderGraph hlo'
    hhi').mul_natCast).tendsto_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hk4, hrem] with n hk4_le hrem_le
  have hchi_eq : ∫ G : SimpleGraph (Fin n), (chromaticNum G : ℝ) ∂G(Fin n, p n) =
      ∫ H : SimpleGraph (Fin n), (chromaticNum Hᶜ : ℝ) ∂G(Fin n, q n) := by
    simpa [q, compl_compl] using
      integral_compl_binomialRandom (p n) (fun H ↦ (chromaticNum Hᶜ : ℝ))
  have hlin : ((n : ℝ) -
        ∫ H : SimpleGraph (Fin n), (maxTriangleMatchingSize H : ℝ) ∂G(Fin n, q n)) / 2 =
      ∫ H : SimpleGraph (Fin n),
        (((n : ℝ) - (maxTriangleMatchingSize H : ℝ)) / 2) ∂G(Fin n, q n) := by
    have hfn : (fun H : SimpleGraph (Fin n) ↦
        ((n : ℝ) - (maxTriangleMatchingSize H : ℝ)) / 2) =
      fun H ↦ (n : ℝ) / 2 - (1 / 2 : ℝ) * (maxTriangleMatchingSize H : ℝ) := by ext; ring
    rw [hfn, integral_sub (integrable_const _)
      ((integrable_maxTriangleMatchingSize_binomialRandom (q n)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    ring
  rw [hchi_eq, show σ (p n) = q n from rfl, hlin,
    ← integral_sub (integrable_binomialRandom_of_finite _ (q n))
      (integrable_binomialRandom_of_finite _ (q n))]
  let B : Set (SimpleGraph (Fin n)) := {H | ¬ HasNearPerfectMatching (remainderGraph H)}
  have hind_int : ∫ H : SimpleGraph (Fin n), B.indicator (fun _ ↦ (n : ℝ)) H ∂G(Fin n, q n) =
      (n : ℝ) * (G(Fin n, q n)).real B := by
    rw [integral_indicator_const _ (Set.toFinite B).measurableSet, smul_eq_mul, mul_comm]
  let g : SimpleGraph (Fin n) → ℝ :=
    fun H ↦ (chromaticNum Hᶜ : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize H : ℝ)) / 2
  calc
    |∫ H : SimpleGraph (Fin n), g H ∂G(Fin n, q n)|
      ≤ ∫ H : SimpleGraph (Fin n), |g H| ∂G(Fin n, q n) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
    _ ≤ ∫ H : SimpleGraph (Fin n),
          ((1 : ℝ) / 2 + (cliqueNum 4 H : ℝ) + B.indicator (fun _ ↦ (n : ℝ)) H) ∂G(Fin n, q n) :=
        integral_mono (integrable_binomialRandom_of_finite _ (q n))
          (integrable_binomialRandom_of_finite _ (q n)) abs_chromaticNum_compl_sub_le
    _ = (1 : ℝ) / 2 +
          (∫ H : SimpleGraph (Fin n), (cliqueNum 4 H : ℝ) ∂G(Fin n, q n)) +
          (n : ℝ) * (G(Fin n, q n)).real B := by
        rw [integral_add (integrable_binomialRandom_of_finite _ (q n))
            (integrable_binomialRandom_of_finite _ (q n)),
          integral_add (integrable_const _) (integrable_cliqueNum_binomialRandom 4 (q n)),
          integral_const, probReal_univ, one_smul, hind_int]
    _ ≤ 1 := by linarith

/-! ### 3. Concentration and smooth non-concentration of `χ(G(n, p))` -/

private lemma eventually_one_le_rpow_three_halves {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (M : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      M ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hlog : ∀ᶠ n : ℕ in atTop, max 1 M ≤ Real.log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max 1 M)
  filter_upwards [hlo.bound zero_lt_one, hlog, eventually_ge_atTop 2] with n hlow hlg hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := (zero_lt_one.trans_le (le_max_left 1 M)).trans_le hlg
  have hq_nn : 0 ≤ (q n : ℝ) := (q n).2.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
    abs_of_pos hlog_pos, abs_of_nonneg hq_nn] at hlow
  have hnq : max 1 M ≤ (n : ℝ) * (q n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlow hn_pos.le
    have hs : (n : ℝ) * ((n : ℝ)⁻¹ * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hnq1 : 1 ≤ (n : ℝ) * (q n : ℝ) := (le_max_left 1 M).trans hnq
  calc
    M ≤ (n : ℝ) * (q n : ℝ) := (le_max_right 1 M).trans hnq
    _ = ((n : ℝ) * (q n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((n : ℝ) * (q n : ℝ)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hnq1 (by norm_num)
    _ = (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.mul_rpow hn_pos.le hq_nn

/-- **Uniform-constant concentration of `χ(G(n, p))`**: for each `ε > 0`, there exists a constant
`C = C(ε) > 0` (independent of `p`) such that for every `p : ℕ → unitInterval` satisfying
`n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, eventually
`ℙ(|χ(G(n, p)) - 𝔼[χ(G(n, p))]| ≥ C n^{3/2} (1 - p)^{3/2}) ≤ ε`. -/
theorem exists_const_chromaticNum_concentration {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ → unitInterval},
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)) →
      (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) →
      ∀ᶠ n : ℕ in atTop,
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          C * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) ≤
            |(chromaticNum G : ℝ) -
              ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)|} ≤ ε := by
  obtain ⟨c₀, hc₀_pos, hs_conc⟩ :=
    exists_const_concentration_maxTriangleMatchingSize (half_pos hε)
  refine ⟨c₀ / 2 + 2, by positivity, fun {p} hlo hhi ↦ ?_⟩
  let q : ℕ → unitInterval := fun n ↦ σ (p n)
  obtain ⟨hlo', hhi'⟩ := symm_regime_bounds hlo hhi
  have hgood_whp : WhpBinomialRandom q
      (fun _ H ↦ H.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph H)) :=
    (whp_cliqueFree_four hhi').and (whp_hasNearPerfectMatching_remainderGraph hlo' hhi')
  rw [whpBinomialRandom_iff_tendsto_compl_zero] at hgood_whp
  filter_upwards [hs_conc hlo' hhi',
    hgood_whp.eventually (ge_mem_nhds (half_pos hε)),
    eventually_abs_integral_chromaticNum_sub_half_le_one hlo hhi,
    eventually_one_le_rpow_three_halves hlo' 1] with n hs_le hbad_le hmean hscale
  let S_bad : Set (SimpleGraph (Fin n)) :=
    {G | c₀ * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) ≤
      |(maxTriangleMatchingSize Gᶜ : ℝ) -
        ∫ H, (maxTriangleMatchingSize H : ℝ) ∂G(Fin n, q n)|}
  let E_bad : Set (SimpleGraph (Fin n)) :=
    {G | ¬ (Gᶜ.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph Gᶜ))}
  have hcov : {G : SimpleGraph (Fin n) |
      (c₀ / 2 + 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) ≤
        |(chromaticNum G : ℝ) - ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)|} ⊆
      S_bad ∪ E_bad := by
    intro G hG
    by_cases hgood : Gᶜ.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph Gᶜ)
    · refine Or.inl ?_
      have herr := chromaticNum_sub_half_mem_Icc_of_good hgood.1 hgood.2
      rw [Set.mem_Icc] at herr
      have hq_coe : (q n : ℝ) = 1 - (p n : ℝ) := rfl
      change (c₀ / 2 + 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) ≤ _ at hG
      rw [← hq_coe] at hG
      change c₀ * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) ≤ _
      set μχ := ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)
      set μs := ∫ H, (maxTriangleMatchingSize H : ℝ) ∂G(Fin n, q n)
      have hmean' : |μχ - ((n : ℝ) - μs) / 2| ≤ 1 := hmean
      rw [abs_le] at hmean'
      have htri : |(chromaticNum G : ℝ) - μχ| ≤
          |(maxTriangleMatchingSize Gᶜ : ℝ) - μs| / 2 + 3 / 2 := by
        rw [abs_le]
        have hs_abs := le_abs_self ((maxTriangleMatchingSize Gᶜ : ℝ) - μs)
        have hs_neg := neg_le_abs ((maxTriangleMatchingSize Gᶜ : ℝ) - μs)
        constructor <;> linarith
      linarith
    · exact Or.inr hgood
  have hS_eq : (G(Fin n, p n)).real S_bad =
      (G(Fin n, q n)).real {H : SimpleGraph (Fin n) |
        c₀ * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) ≤
          |(maxTriangleMatchingSize H : ℝ) -
            ∫ H', (maxTriangleMatchingSize H' : ℝ) ∂G(Fin n, q n)|} :=
    measureReal_compl_binomialRandom (p n) (fun H ↦
      c₀ * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) ≤
        |(maxTriangleMatchingSize H : ℝ) -
          ∫ H', (maxTriangleMatchingSize H' : ℝ) ∂G(Fin n, q n)|)
  have hE_eq : (G(Fin n, p n)).real E_bad =
      (G(Fin n, q n)).real {H : SimpleGraph (Fin n) |
        ¬ (H.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph H))} :=
    measureReal_compl_binomialRandom (p n)
      (fun H ↦ ¬ (H.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph H)))
  calc
    (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (c₀ / 2 + 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) ≤
          |(chromaticNum G : ℝ) - ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)|}
      ≤ (G(Fin n, p n)).real (S_bad ∪ E_bad) := measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ (G(Fin n, p n)).real S_bad + (G(Fin n, p n)).real E_bad := measureReal_union_le _ _
    _ ≤ ε := by rw [hS_eq, hE_eq]; linarith

/-- **Concentration of `χ(G(n, p))` around its expectation**: for any `p : ℕ → unitInterval` with
`n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}` and any `ε > 0`, there exists `C > 0` such that eventually
`ℙ(|χ(G(n, p)) - 𝔼[χ(G(n, p))]| ≥ C n^{3/2} (1 - p)^{3/2}) ≤ ε`. -/
theorem chromaticNum_concentration {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        C * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) ≤
          |(chromaticNum G : ℝ) -
            ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)|} ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_const_chromaticNum_concentration hε
  exact ⟨C, hC, h hlo hhi⟩

/-- **Absolute-constant smooth non-concentration of `χ(G(n, p))`**: there exist absolute constants
`ε > 0` and `c > 0` (independent of `p`) such that for every `p : ℕ → unitInterval` whose
non-edge probability `n ↦ σ (p n)` (`1 - p(n)`) is smooth and satisfies
`n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, for infinitely many `n : ℕ`, every interval `[a, b]` of length
`b - a ≤ c n^{3/2} (1 - p)^{3/2}` satisfies `ℙ(χ(G(n, p)) ∈ [a, b]) ≤ 1 - ε`. -/
theorem exists_abs_const_frequently_chromaticNum_not_concentrated :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ {p : ℕ → unitInterval},
      IsSmoothProb (fun n ↦ σ (p n)) →
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)) →
      (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) →
      ∃ᶠ n : ℕ in atTop,
        ∀ a b : ℝ,
          b - a ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) →
            (G(Fin n, p n)).real
              {G : SimpleGraph (Fin n) | (chromaticNum G : ℝ) ∈ Set.Icc a b} ≤ 1 - ε := by
  obtain ⟨ε₀, hε₀_pos, hs_nonconc⟩ :=
    exists_abs_const_frequently_not_concentrated_maxTriangleMatchingSize
  refine ⟨ε₀ / 2, ε₀ ^ 2 / 4, half_pos hε₀_pos, by positivity, fun {p} hsmooth hlo hhi ↦ ?_⟩
  let q : ℕ → unitInterval := fun n ↦ σ (p n)
  obtain ⟨hlo', hhi'⟩ := symm_regime_bounds hlo hhi
  have hgood_whp : WhpBinomialRandom q
      (fun _ H ↦ H.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph H)) :=
    (whp_cliqueFree_four hhi').and (whp_hasNearPerfectMatching_remainderGraph hlo' hhi')
  rw [whpBinomialRandom_iff_tendsto_compl_zero] at hgood_whp
  have hev : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, q n)).real
          {H : SimpleGraph (Fin n) | ¬ (H.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph H))}
        ≤ ε₀ / 2 ∧
      2 / ε₀ ^ 2 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) :=
    (hgood_whp.eventually (ge_mem_nhds (half_pos hε₀_pos))).and
      (eventually_one_le_rpow_three_halves hlo' (2 / ε₀ ^ 2))
  refine ((hs_nonconc hsmooth hlo' hhi').and_eventually hev).mono fun n ⟨hn_s, hbad_le, hsc⟩ a b
      hlen ↦ ?_
  let a' : ℝ := (n : ℝ) - 2 * b
  let b' : ℝ := (n : ℝ) - 2 * a + 1
  have hcov : {G : SimpleGraph (Fin n) | (chromaticNum G : ℝ) ∈ Set.Icc a b} ⊆
      {G | (maxTriangleMatchingSize Gᶜ : ℝ) ∈ Set.Icc a' b'} ∪
        {G | ¬ (Gᶜ.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph Gᶜ))} := by
    intro G hG
    by_cases hgood : Gᶜ.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph Gᶜ)
    · refine Or.inl ?_
      have herr := chromaticNum_sub_half_mem_Icc_of_good hgood.1 hgood.2
      rw [Set.mem_ofPred_eq, Set.mem_Icc] at hG ⊢
      rw [Set.mem_Icc] at herr
      dsimp only [a', b']
      constructor <;> linarith
    · exact Or.inr hgood
  have hwidth' : b' - a' ≤ ε₀ ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hq_coe : (q n : ℝ) = 1 - (p n : ℝ) := rfl
    rw [← hq_coe] at hlen
    have h1 : 1 ≤ (ε₀ ^ 2 / 2) * ((n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) := by
      have hm := mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ ε₀ ^ 2 / 2)
      have hs : (ε₀ ^ 2 / 2) * (2 / ε₀ ^ 2) = 1 := by field_simp [hε₀_pos.ne']
      linarith
    dsimp only [a', b']
    linarith
  have hs_lt := hn_s a' b' hwidth'
  have hS_eq : (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | (maxTriangleMatchingSize Gᶜ : ℝ) ∈ Set.Icc a' b'} =
      (G(Fin n, q n)).real
        {H : SimpleGraph (Fin n) | (maxTriangleMatchingSize H : ℝ) ∈ Set.Icc a' b'} :=
    measureReal_compl_binomialRandom (p n) (fun H ↦ (maxTriangleMatchingSize H : ℝ) ∈ Set.Icc a' b')
  have hE_eq : (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) |
        ¬ (Gᶜ.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph Gᶜ))} =
      (G(Fin n, q n)).real
        {H : SimpleGraph (Fin n) |
          ¬ (H.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph H))} :=
    measureReal_compl_binomialRandom (p n)
      (fun H ↦ ¬ (H.CliqueFree 4 ∧ HasNearPerfectMatching (remainderGraph H)))
  have hunion :=
    (measureReal_mono (μ := G(Fin n, p n)) hcov (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
  rw [hS_eq, hE_eq] at hunion
  linarith

/-- **Smooth non-concentration of `χ(G(n, p))` on intervals**: if `n ↦ σ (p n)` (`1 - p(n)`) is
smooth and `n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, then there exist constants `ε > 0` and `c > 0` such
that for infinitely many `n : ℕ`, every interval `[a, b]` of length
`b - a ≤ c n^{3/2} (1 - p)^{3/2}` satisfies `ℙ(χ(G(n, p)) ∈ [a, b]) ≤ 1 - ε`. -/
theorem frequently_chromaticNum_not_concentrated {p : ℕ → unitInterval}
    (hsmooth : IsSmoothProb (fun n ↦ σ (p n)))
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∀ a b : ℝ,
        b - a ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) →
          (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) | (chromaticNum G : ℝ) ∈ Set.Icc a b} ≤ 1 - ε := by
  obtain ⟨ε, c, hε, hc, h⟩ := exists_abs_const_frequently_chromaticNum_not_concentrated
  exact ⟨ε, c, hε, hc, h hsmooth hlo hhi⟩

/-- **Smooth non-concentration of `χ(G(n, p))` on arbitrary bounded sets (including open,
half-open, and closed intervals)**: there exist absolute constants `ε > 0` and `c > 0` such that
for every `p : ℕ → unitInterval` with `IsSmoothProb (fun n ↦ σ (p n))` and
`n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`, for infinitely many `n : ℕ`, every bounded set `S : Set ℝ` of
diameter `Metric.diam S ≤ c n^{3/2} (1 - p)^{3/2}` satisfies `ℙ(χ(G(n, p)) ∈ S) ≤ 1 - ε`. -/
theorem frequently_chromaticNum_not_concentrated_of_diam_le :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ {p : ℕ → unitInterval},
      IsSmoothProb (fun n ↦ σ (p n)) →
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)) →
      (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) →
      ∃ᶠ n : ℕ in atTop,
        ∀ S : Set ℝ, Bornology.IsBounded S →
          Metric.diam S ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) →
            (G(Fin n, p n)).real
              {G : SimpleGraph (Fin n) | (chromaticNum G : ℝ) ∈ S} ≤ 1 - ε := by
  obtain ⟨ε, c, hε, hc, hall⟩ := exists_abs_const_frequently_chromaticNum_not_concentrated
  refine ⟨ε, c, hε, hc, fun {p} hsmooth hlo hhi ↦ (hall hsmooth hlo hhi).mono fun n hn S hbdd
      hdiam ↦ ?_⟩
  by_cases hne : S.Nonempty
  · let a := sInf S
    let b := a + Metric.diam S
    have hsub : {G : SimpleGraph (Fin n) | (chromaticNum G : ℝ) ∈ S} ⊆
        {G | (chromaticNum G : ℝ) ∈ Set.Icc a b} := fun G hG ↦ by
      refine ⟨csInf_le hbdd.bddBelow hG, ?_⟩
      have hle_inf : (chromaticNum G : ℝ) - Metric.diam S ≤ a :=
        le_csInf hne fun y hy ↦ by
          have hd := Metric.dist_le_diam_of_mem hbdd hG hy
          rw [Real.dist_eq] at hd
          linarith [le_abs_self ((chromaticNum G : ℝ) - y)]
      dsimp only [b]; linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hn a b (by dsimp [b]; linarith))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : {G : SimpleGraph (Fin n) | (chromaticNum G : ℝ) ∈ S} ⊆
        {G | (chromaticNum G : ℝ) ∈ Set.Icc 0 0} := by simp [hne]
    have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
    have h0 : (0 : ℝ) - 0 ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2) := by
      rw [sub_self]
      exact mul_nonneg (mul_nonneg hc.le (rpow_nonneg (Nat.cast_nonneg n) _))
        (rpow_nonneg h1p_nn _)
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hn 0 0 h0)

end Papers.arxiv_2405_13914
