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

public import Papers.arxiv_2405_13914.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.Variance

/-!
# Moment Estimates for `4`-Cliques, Smooth Probabilities, and Open Conjectures

This module develops classical clique counts, pointwise `L¹`/`L²` error bounds for
`chromaticNum Gᶜ`, `4`-clique first and second moment bounds in `G(Fin n, q)`, `whp` and
superpolynomial decay helpers, the smooth probability condition (`IsSmoothProb`, Definition 1.2),
the power-law non-vacuity witness (`witnessProb = powerLawProb (4 / 5)`), and the open conjectures
of Section 8 of `arXiv:2405.13914v2`:

1. **Classical clique counts and pointwise chromatic error bounds**:
   decidability-free `r`-clique count `cliqueNum r G` and deterministic error bounds
   `abs_chromaticNum_compl_sub_div_two_le`, `abs_chromaticNum_compl_sub_le`, and
   `chromaticNum_sub_half_mem_Icc_of_good`.
2. **`4`-clique moments in `G(Fin n, q)`**:
   exact expected number of `r`-cliques (`integral_card_cliqueFinset_binomialRandom`) and
   `4`-cliques (`integral_card_cliqueFinset_four_binomialRandom`), plus an explicit second-moment
   upper bound (`integral_sq_card_cliqueFinset_four_binomialRandom_le`).
3. **Asymptotic `whp` and superpolynomial decay (`WhpBinomialRandom`, `IsSuperpolyDecay`)**:
   closure under monotonicity, finite intersections, complement symmetry `G(Fin n, σ p)`, and
   exponential-logarithmic tail criteria.
4. **Smooth probability sequences (`IsSmoothProb`) and non-vacuity witnesses**:
   smooth probability condition, power-law sequence `powerLawProb c`, proof that
   `IsSmoothProb (powerLawProb c)` for `2 / 3 < c`, and the explicit joint-regime witness
   `witnessProb = powerLawProb (4 / 5)`.
5. **Open conjectures (Section 8)**:
   `CliqueMatchingRemainderConjecture`, `ForallCliqueMatchingRemainderConjecture`, and
   `LogRegimeChromaticFluctuationConjecture`.

## Main declarations

- `Papers.«arxiv-2405.13914».cliqueNum`,
  `Papers.«arxiv-2405.13914».abs_chromaticNum_compl_sub_div_two_le`,
  `Papers.«arxiv-2405.13914».abs_chromaticNum_compl_sub_le`
- `Papers.«arxiv-2405.13914».integral_card_cliqueFinset_binomialRandom`,
  `Papers.«arxiv-2405.13914».integral_card_cliqueFinset_four_binomialRandom`,
  `Papers.«arxiv-2405.13914».integral_sq_card_cliqueFinset_four_binomialRandom_le`
- `Papers.«arxiv-2405.13914».WhpBinomialRandom`, `Papers.«arxiv-2405.13914».IsSuperpolyDecay`,
  `Papers.«arxiv-2405.13914».IsSmoothProb`, `Papers.«arxiv-2405.13914».powerLawProb`,
  `Papers.«arxiv-2405.13914».isSmoothProb_powerLawProb`, `Papers.«arxiv-2405.13914».witnessProb`,
  `Papers.«arxiv-2405.13914».witnessDenseProb`
- `Papers.«arxiv-2405.13914».CliqueMatchingRemainderConjecture`,
  `Papers.«arxiv-2405.13914».ForallCliqueMatchingRemainderConjecture`,
  `Papers.«arxiv-2405.13914».LogRegimeChromaticFluctuationConjecture`

## Source correspondence

- Section 1 (`\label{def:smoothfunction}`): `IsSmoothProb`, `powerLawProb`,
  `isSmoothProb_powerLawProb`, `witnessProb`.
- Section 2 (`\label{chi}`): `abs_chromaticNum_compl_sub_div_two_le`,
  `abs_chromaticNum_compl_sub_le`, `integral_card_cliqueFinset_four_binomialRandom`,
  `integral_sq_card_cliqueFinset_four_binomialRandom_le`, `WhpBinomialRandom`, `IsSuperpolyDecay`.
- Section 8 (`\label{conj:structure}`, `\label{conj:log}`): `CliqueMatchingRemainderConjecture`,
  `ForallCliqueMatchingRemainderConjecture`, `LogRegimeChromaticFluctuationConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 0. Classical clique counts and pointwise error bounds for `chromaticNum Gᶜ` -/

/-- Classical `ℕ`-valued count of `r`-cliques in a finite simple graph `G`, requiring no
decidability instances on `V` or `G.Adj`. -/
noncomputable def cliqueNum {V : Type*} [Fintype V] (r : ℕ) (G : SimpleGraph V) : ℕ := by
  classical exact #(G.cliqueFinset r)

/-- Unfolding lemma equating `cliqueNum r G` to `#(G.cliqueFinset r)`. -/
theorem cliqueNum_def {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cliqueNum r G = #(G.cliqueFinset r) := by
  classical
  unfold cliqueNum
  convert rfl

/-- `cliqueNum r G = 0` iff `G` is `K_r`-free. -/
@[simp, grind =]
theorem cliqueNum_eq_zero_iff {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V} :
    cliqueNum r G = 0 ↔ G.CliqueFree r := by
  classical
  rw [cliqueNum_def, Finset.card_eq_zero, G.cliqueFinset_eq_empty_iff]

/-- In the edgeless graph, `cliqueNum r ⊥ = 0` for `2 ≤ r`. -/
@[simp]
theorem cliqueNum_bot {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r) :
    cliqueNum r (⊥ : SimpleGraph V) = 0 :=
  cliqueNum_eq_zero_iff.mpr (cliqueFree_bot hr)

/-- Measurability of `(cliqueNum r G : ℝ)` on a finite vertex type. -/
@[fun_prop]
theorem measurable_cliqueNum_real {V : Type*} [Fintype V] (r : ℕ) :
    Measurable (fun G : SimpleGraph V ↦ (cliqueNum r G : ℝ)) :=
  measurable_of_fintype_simpleGraph _

/-- Bochner integrability of `(cliqueNum r G : ℝ)` under `G(V, p)`. -/
theorem integrable_cliqueNum_binomialRandom {V : Type*} [Fintype V] (r : ℕ) (p : unitInterval) :
    Integrable (fun G : SimpleGraph V ↦ (cliqueNum r G : ℝ)) G(V, p) :=
  integrable_binomialRandom_of_finite _ p

/-- `MemLp` membership of `(cliqueNum r G : ℝ)` under `G(V, p)`. -/
theorem memLp_cliqueNum_binomialRandom {V : Type*} [Fintype V] (r : ℕ) (q : ℝ≥0∞)
    (p : unitInterval) :
    MemLp (fun G : SimpleGraph V ↦ (cliqueNum r G : ℝ)) q G(V, p) :=
  memLp_binomialRandom_of_finite _ q p

/-- **Pointwise deterministic `L¹`/`L²` error bound for `chromaticNum Gᶜ`**:
`|χ(Gᶜ) - ⌈(n - s(G))/2⌉| ≤ #K₄(G) + n · 1_{¬HasNearPerfectMatching}`. -/
theorem abs_chromaticNum_compl_sub_div_two_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    |(chromaticNum Gᶜ : ℝ) - (((n - maxTriangleMatchingSize G + 1) / 2 : ℕ) : ℝ)| ≤
      (cliqueNum 4 G : ℝ) +
        ({G' : SimpleGraph (Fin n) | ¬ HasNearPerfectMatching (remainderGraph G')}).indicator
          (fun _ ↦ (n : ℝ)) G := by
  classical
  by_cases hM : HasNearPerfectMatching (remainderGraph G)
  · have hind : ({G' : SimpleGraph (Fin n) |
        ¬ HasNearPerfectMatching (remainderGraph G')}).indicator (fun _ ↦ (n : ℝ)) G = 0 :=
      Set.indicator_of_notMem (by simp [hM]) _
    rw [hind, add_zero, cliqueNum_def]
    have hup := chromaticNum_compl_le_of_hasNearPerfectMatching_remainderGraph hM
    have hlow := div_two_le_chromaticNum_compl_add_cliqueCount G
    rw [abs_le]
    have h1 : (((n - maxTriangleMatchingSize G + 1) / 2 : ℕ) : ℝ) ≤
        (chromaticNum Gᶜ : ℝ) + (#(G.cliqueFinset 4) : ℝ) := by exact_mod_cast hlow
    have h2 : (chromaticNum Gᶜ : ℝ) ≤
        (((n - maxTriangleMatchingSize G + 1) / 2 : ℕ) : ℝ) + (#(G.cliqueFinset 4) : ℝ) := by
      have hnat : chromaticNum Gᶜ ≤
          (n - maxTriangleMatchingSize G + 1) / 2 + #(G.cliqueFinset 4) := by omega
      exact_mod_cast hnat
    constructor <;> linarith
  · have hind : ({G' : SimpleGraph (Fin n) |
        ¬ HasNearPerfectMatching (remainderGraph G')}).indicator (fun _ ↦ (n : ℝ)) G = (n : ℝ) :=
      Set.indicator_of_mem (by simp [hM]) _
    rw [hind]
    have hchi_le : chromaticNum Gᶜ ≤ n := by
      simpa [Fintype.card_fin] using chromaticNum_le_card Gᶜ
    have hdiv_le : (n - maxTriangleMatchingSize G + 1) / 2 ≤ n := by omega
    have h1 : (chromaticNum Gᶜ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hchi_le
    have h2 : (((n - maxTriangleMatchingSize G + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hdiv_le
    have h3 : (0 : ℝ) ≤ (chromaticNum Gᶜ : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ (((n - maxTriangleMatchingSize G + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ (cliqueNum 4 G : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- Real midpoint approximation bound: on the good event `Gᶜ.CliqueFree 4` and
`HasNearPerfectMatching (remainderGraph Gᶜ)`, `χ(G) - (n - s(Gᶜ)) / 2 ∈ [0, 1 / 2]`. -/
theorem chromaticNum_sub_half_mem_Icc_of_good {n : ℕ} {G : SimpleGraph (Fin n)}
    (hK4 : Gᶜ.CliqueFree 4) (hM : HasNearPerfectMatching (remainderGraph Gᶜ)) :
    (chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2 ∈
      Set.Icc (0 : ℝ) (1 / 2) := by
  have heq : chromaticNum G = (n - maxTriangleMatchingSize Gᶜ + 1) / 2 := by
    have h := chromaticNum_compl_eq_of_cliqueFree_four hK4 hM
    rwa [compl_compl] at h
  have hs_le : maxTriangleMatchingSize Gᶜ ≤ n := by
    have h3 := three_mul_maxTriangleMatchingSize_le_card Gᶜ
    rw [Fintype.card_fin] at h3
    omega
  rw [heq, Set.mem_Icc]
  have hsub : (n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ) =
      ((n - maxTriangleMatchingSize Gᶜ : ℕ) : ℝ) := (Nat.cast_sub hs_le).symm
  rw [hsub]
  set m := n - maxTriangleMatchingSize Gᶜ
  have hlow : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * ((m + 1) / 2) := by omega
    exact_mod_cast hnat
  have hhigh : 2 * (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    have hnat : 2 * ((m + 1) / 2) ≤ m + 1 := by omega
    exact_mod_cast hnat
  constructor <;> linarith

/-- Unconditional worst-case bound `|χ(G) - (n - s(Gᶜ)) / 2| ≤ n` for `G : SimpleGraph (Fin n)`. -/
theorem abs_chromaticNum_sub_half_le_n {n : ℕ} (G : SimpleGraph (Fin n)) :
    |(chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2| ≤ (n : ℝ) := by
  have hchi : chromaticNum G ≤ n := by
    simpa [Fintype.card_fin] using chromaticNum_le_card G
  have hs_le : maxTriangleMatchingSize Gᶜ ≤ n := by
    have h3 := three_mul_maxTriangleMatchingSize_le_card Gᶜ
    rw [Fintype.card_fin] at h3
    omega
  have h1 : (0 : ℝ) ≤ (chromaticNum G : ℝ) := Nat.cast_nonneg _
  have h2 : (chromaticNum G : ℝ) ≤ (n : ℝ) := by exact_mod_cast hchi
  have h3 : (0 : ℝ) ≤ (maxTriangleMatchingSize Gᶜ : ℝ) := Nat.cast_nonneg _
  have h4 : (maxTriangleMatchingSize Gᶜ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
  rw [abs_le]
  constructor <;> linarith

/-- Pointwise bound on `|χ(Gᶜ) - (n - s(G)) / 2|` combining the parity term `1 / 2`,
`cliqueNum 4 G`, and `n · 1_{¬HasNearPerfectMatching}`. -/
theorem abs_chromaticNum_compl_sub_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    |(chromaticNum Gᶜ : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize G : ℝ)) / 2| ≤
      (1 : ℝ) / 2 + (cliqueNum 4 G : ℝ) +
        ({G' : SimpleGraph (Fin n) | ¬ HasNearPerfectMatching (remainderGraph G')}).indicator
          (fun _ ↦ (n : ℝ)) G := by
  have h1 := abs_chromaticNum_compl_sub_div_two_le G
  have hs_le : maxTriangleMatchingSize G ≤ n := by
    have h3 := three_mul_maxTriangleMatchingSize_le_card G
    rw [Fintype.card_fin] at h3
    omega
  have hsub : (n : ℝ) - (maxTriangleMatchingSize G : ℝ) =
      ((n - maxTriangleMatchingSize G : ℕ) : ℝ) := (Nat.cast_sub hs_le).symm
  set m := n - maxTriangleMatchingSize G
  have hm1 : (m : ℝ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * ((m + 1) / 2) := by omega
    exact_mod_cast hnat
  have hm2 : 2 * (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    have hnat : 2 * ((m + 1) / 2) ≤ m + 1 := by omega
    exact_mod_cast hnat
  have hpar : |(((m + 1) / 2 : ℕ) : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize G : ℝ)) / 2| ≤
      (1 : ℝ) / 2 := by
    rw [hsub, abs_le]
    constructor <;> linarith
  calc
    |(chromaticNum Gᶜ : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize G : ℝ)) / 2|
      = |((chromaticNum Gᶜ : ℝ) - (((m + 1) / 2 : ℕ) : ℝ)) +
          ((((m + 1) / 2 : ℕ) : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize G : ℝ)) / 2)| := by
          ring_nf
    _ ≤ |(chromaticNum Gᶜ : ℝ) - (((m + 1) / 2 : ℕ) : ℝ)| +
          |(((m + 1) / 2 : ℕ) : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize G : ℝ)) / 2| :=
          abs_add_le _ _
    _ ≤ _ := by linarith

/-! ### 1. First and second moments of `4`-cliques in `G(Fin n, q)` -/

private noncomputable def cliqueGraph {V : Type*} (s : Finset V) : SimpleGraph V :=
  fromEdgeSet {e : Sym2 V | ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ s}

private lemma isClique_iff_cliqueGraph_le {V : Type*} {G : SimpleGraph V} {s : Finset V} :
    G.IsClique (s : Set V) ↔ cliqueGraph s ≤ G := by
  constructor
  · intro hs u v hadj
    rw [cliqueGraph, fromEdgeSet_adj] at hadj
    exact hs (hadj.1.2 u (Sym2.mem_mk_left u v)) (hadj.1.2 v (Sym2.mem_mk_right u v)) hadj.2
  · intro hle u hu v hv huv
    apply hle
    rw [cliqueGraph, fromEdgeSet_adj]
    refine ⟨⟨Sym2.mk_isDiag_iff.not.mpr huv, fun x hx ↦ ?_⟩, huv⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

private lemma edgeSet_cliqueGraph_ncard {V : Type*} (s : Finset V) :
    (cliqueGraph s).edgeSet.ncard = (#s).choose 2 := by
  classical
  let emb : Sym2 s ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have heq : (cliqueGraph s).edgeSet = emb '' {e : Sym2 s | ¬ e.IsDiag} := by
    ext e
    induction e using Sym2.ind with | _ u v
    simp only [cliqueGraph, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      Sym2.mem_diagSet, Sym2.mk_isDiag_iff, Set.mem_image, Sym2.exists, Subtype.exists, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨huv, hall⟩, _⟩
      exact ⟨u, hall u (Sym2.mem_mk_left u v), v, hall v (Sym2.mem_mk_right u v),
        Subtype.coe_ne_coe.mp huv, rfl⟩
    · rintro ⟨a, ha, b, hb, hab, heq'⟩
      change (s(a, b) : Sym2 V) = s(u, v) at heq'
      have habV : a ≠ b := Subtype.coe_ne_coe.mpr hab
      have hne : u ≠ v := by
        intro h
        subst h
        have hdiag : (s(a, b) : Sym2 V).IsDiag := by
          rw [heq']
          exact Sym2.mk_isDiag_iff.mpr rfl
        exact habV (Sym2.mk_isDiag_iff.mp hdiag)
      refine ⟨⟨hne, fun x hx ↦ ?_⟩, hne⟩
      have hx' : x ∈ (s(a, b) : Sym2 V) := heq'.symm ▸ hx
      rcases Sym2.mem_iff.mp hx' with rfl | rfl <;> assumption
  rw [heq, Set.ncard_image_of_injective _ emb.injective]
  have hfin : {e : Sym2 s | ¬ e.IsDiag} =
      ((Finset.univ.filter fun e : Sym2 s ↦ ¬ e.IsDiag) : Set _) := by ext e; simp
  rw [hfin, Set.ncard_coe_finset,
    ← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 s)).filter (¬ ·.IsDiag))
      (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp),
    Sym2.card_subtype_not_diag, Fintype.card_coe]

private lemma integral_sum_indicator_one_binomialRandom {V ι : Type*} [Finite V]
    (q : unitInterval) (U : Finset ι) (P : ι → Set (SimpleGraph V))
    (hmeas : ∀ i ∈ U, MeasurableSet (P i)) :
    ∫ G : SimpleGraph V,
        (∑ i ∈ U, (P i).indicator (1 : SimpleGraph V → ℝ) G) ∂G(V, q) =
      ∑ i ∈ U, (G(V, q)).real (P i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun G : SimpleGraph V ↦
        ∑ i ∈ insert a s, (P i).indicator (1 : SimpleGraph V → ℝ) G) =
      (fun G ↦ (P a).indicator (1 : SimpleGraph V → ℝ) G +
        ∑ i ∈ s, (P i).indicator (1 : SimpleGraph V → ℝ) G) := by
      ext G
      exact Finset.sum_insert ha
    rw [hsum, integral_add (integrable_binomialRandom_of_finite _ q)
      (integrable_binomialRandom_of_finite _ q),
      integral_indicator_one (hmeas a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Exact expected number of `r`-cliques in `G(Fin n, q)`:
`𝔼[cliqueNum r G] = n.choose r * q ^ (r.choose 2)`. -/
theorem integral_card_cliqueFinset_binomialRandom (n r : ℕ) (q : unitInterval) :
    ∫ G : SimpleGraph (Fin n), (cliqueNum r G : ℝ) ∂G(Fin n, q) =
      (n.choose r : ℝ) * (q : ℝ) ^ (r.choose 2) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard r
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (cliqueNum r G : ℝ)) =
      fun G ↦ ∑ s ∈ U,
        ({G' : SimpleGraph (Fin n) | cliqueGraph s ≤ G'} : Set (SimpleGraph (Fin n))).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G := by
    ext G
    rw [cliqueNum_def]
    have hfilt : U.filter (fun s ↦ cliqueGraph s ≤ G) = G.cliqueFinset r := by
      ext s
      simp [U, Finset.mem_powersetCard, isNClique_iff, isClique_iff_cliqueGraph_le, and_comm]
    rw [← hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : cliqueGraph s ≤ G <;> simp [hs]
  have hmeas : ∀ s ∈ U, MeasurableSet {G' : SimpleGraph (Fin n) | cliqueGraph s ≤ G'} :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  calc
    ∫ G : SimpleGraph (Fin n), (cliqueNum r G : ℝ) ∂G(Fin n, q)
      = ∫ G : SimpleGraph (Fin n),
          ∑ s ∈ U, ({G' : SimpleGraph (Fin n) | cliqueGraph s ≤ G'} : Set _).indicator
            (1 : SimpleGraph (Fin n) → ℝ) G ∂G(Fin n, q) := by
        congr 1
    _ = ∑ s ∈ U, (G(Fin n, q)).real {G : SimpleGraph (Fin n) | cliqueGraph s ≤ G} :=
        integral_sum_indicator_one_binomialRandom q U _ hmeas
    _ = (n.choose r : ℝ) * (q : ℝ) ^ (r.choose 2) := by
        have hterm : ∀ s ∈ U,
            (G(Fin n, q)).real {G : SimpleGraph (Fin n) | cliqueGraph s ≤ G} =
              (q : ℝ) ^ (r.choose 2) := fun s hs ↦ by
          rw [binomialRandom_real_le q (Set.toFinite _), edgeSet_cliqueGraph_ncard,
            (Finset.mem_powersetCard.mp hs).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_fin]

/-- Exact expected number of `4`-cliques in `G(Fin n, q)`: `n.choose 4 * q ^ 6`. -/
theorem integral_card_cliqueFinset_four_binomialRandom (n : ℕ) (q : unitInterval) :
    ∫ G : SimpleGraph (Fin n), (cliqueNum 4 G : ℝ) ∂G(Fin n, q) =
      (n.choose 4 : ℝ) * (q : ℝ) ^ 6 := by
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  simpa [h42] using integral_card_cliqueFinset_binomialRandom n 4 q

private lemma ncard_edgeSet_sup_cliqueGraph_four {n : ℕ} {s t : Finset (Fin n)}
    (hs : #s = 4) (ht : #t = 4) :
    (cliqueGraph s ⊔ cliqueGraph t).edgeSet.ncard + (#(s ∩ t)).choose 2 = 12 := by
  have hinter : cliqueGraph s ⊓ cliqueGraph t = cliqueGraph (s ∩ t) := by
    ext u v
    simp only [inf_adj, cliqueGraph, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff,
      Finset.mem_inter]
    constructor
    · rintro ⟨⟨⟨huv, hs'⟩, _⟩, ⟨_, ht'⟩, _⟩
      exact ⟨⟨huv, fun x hx ↦ ⟨hs' x hx, ht' x hx⟩⟩, huv⟩
    · rintro ⟨⟨huv, hst⟩, _⟩
      exact ⟨⟨⟨huv, fun x hx ↦ (hst x hx).1⟩, huv⟩, ⟨⟨huv, fun x hx ↦ (hst x hx).2⟩, huv⟩⟩
  have hunion := SimpleGraph.edgeSet_sup (G₁ := cliqueGraph s) (G₂ := cliqueGraph t)
  have hinf := SimpleGraph.edgeSet_inf (G₁ := cliqueGraph s) (G₂ := cliqueGraph t)
  have hinc := Set.ncard_union_add_ncard_inter (cliqueGraph s).edgeSet (cliqueGraph t).edgeSet
  rw [← hunion, ← hinf, hinter, edgeSet_cliqueGraph_ncard, edgeSet_cliqueGraph_ncard,
    edgeSet_cliqueGraph_ncard, hs, ht] at hinc
  have h42 : (4 : ℕ).choose 2 = 6 := by decide
  omega

/-- Explicit upper bound on the second moment `𝔼[(cliqueNum 4 G)²]` in `G(Fin n, q)`. -/
theorem integral_sq_card_cliqueFinset_four_binomialRandom_le (n : ℕ) (q : unitInterval) :
    ∫ G : SimpleGraph (Fin n), ((cliqueNum 4 G : ℝ) ^ 2) ∂G(Fin n, q) ≤
      (n : ℝ) ^ 8 * (q : ℝ) ^ 12 + 4 * (n : ℝ) ^ 7 * (q : ℝ) ^ 12 +
        6 * (n : ℝ) ^ 6 * (q : ℝ) ^ 11 + 4 * (n : ℝ) ^ 5 * (q : ℝ) ^ 9 +
        (n : ℝ) ^ 4 * (q : ℝ) ^ 6 := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 4
  let P : Finset (Fin n) × Finset (Fin n) → Set (SimpleGraph (Fin n)) :=
    fun p ↦ {G : SimpleGraph (Fin n) | cliqueGraph p.1 ⊔ cliqueGraph p.2 ≤ G}
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (cliqueNum 4 G : ℝ) ^ 2) =
      fun G ↦ ∑ p ∈ U ×ˢ U, (P p).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
    ext G
    rw [cliqueNum_def]
    have h1 : (#(G.cliqueFinset 4) : ℝ) =
        ∑ s ∈ U, ({G' : SimpleGraph (Fin n) | cliqueGraph s ≤ G'} : Set _).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G := by
      have hfilt : U.filter (fun s ↦ cliqueGraph s ≤ G) = G.cliqueFinset 4 := by
        ext s
        simp [U, Finset.mem_powersetCard, isNClique_iff, isClique_iff_cliqueGraph_le, and_comm]
      rw [← hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : cliqueGraph s ≤ G <;> simp [hs]
    rw [h1, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp1 : cliqueGraph p.1 ≤ G <;> by_cases hp2 : cliqueGraph p.2 ≤ G <;>
      simp [P, sup_le_iff, hp1, hp2]
  have hint_eq : ∫ G : SimpleGraph (Fin n), (cliqueNum 4 G : ℝ) ^ 2 ∂G(Fin n, q) =
      ∑ p ∈ U ×ˢ U, (G(Fin n, q)).real (P p) := by
    have hmeas : ∀ p ∈ U ×ˢ U, MeasurableSet (P p) := fun _ _ ↦ (Set.toFinite _).measurableSet
    calc
      ∫ G : SimpleGraph (Fin n), (cliqueNum 4 G : ℝ) ^ 2 ∂G(Fin n, q)
        = ∫ G : SimpleGraph (Fin n),
            ∑ p ∈ U ×ˢ U, (P p).indicator (1 : SimpleGraph (Fin n) → ℝ) G ∂G(Fin n, q) := by
          congr 1
      _ = ∑ p ∈ U ×ˢ U, (G(Fin n, q)).real (P p) :=
          integral_sum_indicator_one_binomialRandom q (U ×ˢ U) P hmeas
  rw [hint_eq]
  have hprob : ∀ p ∈ U ×ˢ U,
      (G(Fin n, q)).real (P p) = (q : ℝ) ^ (12 - (#(p.1 ∩ p.2)).choose 2) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hs := (Finset.mem_powersetCard.mp hp1).2
    have ht := (Finset.mem_powersetCard.mp hp2).2
    have hnc := ncard_edgeSet_sup_cliqueGraph_four hs ht
    have h6 : (#(p.1 ∩ p.2)).choose 2 ≤ 12 := by
      have hle4 : #(p.1 ∩ p.2) ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans hs.le
      have hle6 : (#(p.1 ∩ p.2)).choose 2 ≤ (4 : ℕ).choose 2 := Nat.choose_le_choose 2 hle4
      omega
    rw [binomialRandom_real_le q (Set.toFinite _)]
    congr 1; omega
  rw [Finset.sum_congr rfl hprob]
  have hpart : ∑ p ∈ U ×ˢ U, (q : ℝ) ^ (12 - (#(p.1 ∩ p.2)).choose 2) =
      ∑ k ∈ Finset.range 5,
        ∑ p ∈ (U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k),
          (q : ℝ) ^ (12 - (#(p.1 ∩ p.2)).choose 2) := by
    refine (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _).symm
    have hp1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    have hle : #(p.1 ∩ p.2) ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans hp1.le
    exact Finset.mem_range.mpr (by omega)
  rw [hpart]
  have hchoose_le_pow : ∀ m d : ℕ, m.choose d ≤ m ^ d := fun m d ↦
    (Nat.choose_le_descFactorial m d).trans (Nat.descFactorial_le_pow m d)
  have hfiber_card : ∀ k ∈ Finset.range 5,
      #((U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k)) ≤ (4 : ℕ).choose k * n ^ (8 - k) := by
    intro k hk
    have hk4 : k ≤ 4 := by have := Finset.mem_range.mp hk; omega
    let T : Finset ((Finset (Fin n) × Finset (Fin n)) × Finset (Fin n)) :=
      (U.biUnion fun s ↦ (s.powersetCard k).map
        ⟨fun J ↦ (s, J), fun _ _ h ↦ (Prod.mk.inj h).2⟩) ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard (4 - k)
    have hsurj : ((U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k)) ⊆
        T.image (fun x ↦ (x.1.1, x.1.2 ∪ x.2)) := by
      intro p hp
      obtain ⟨hpU, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hsU, htU⟩ := Finset.mem_product.mp hpU
      have ht4 := (Finset.mem_powersetCard.mp htU).2
      rw [Finset.mem_image]
      refine ⟨((p.1, p.1 ∩ p.2), p.2 \ (p.1 ∩ p.2)), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_biUnion]
        refine ⟨⟨p.1, hsU, Finset.mem_map.mpr
          ⟨p.1 ∩ p.2, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hpk⟩, rfl⟩⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, ht4, hpk]
      · exact Prod.ext rfl (Finset.union_sdiff_of_subset Finset.inter_subset_right)
    have hcard_T : #T = n.choose 4 * (4 : ℕ).choose k * n.choose (4 - k) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_fin, Finset.card_biUnion]
      · have hconst : ∀ s ∈ U,
            #((s.powersetCard k).map ⟨fun J ↦ (s, J), fun _ _ h ↦ (Prod.mk.inj h).2⟩) =
              (4 : ℕ).choose k := fun s hs ↦ by
          rw [Finset.card_map, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hs).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
          Finset.card_powersetCard, Finset.card_fin]
      · intro s₁ _ s₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
        rw [Finset.mem_map] at hx₁ hx₂
        obtain ⟨J₁, _, rfl⟩ := hx₁
        obtain ⟨J₂, _, heq⟩ := hx₂
        exact (Prod.mk.inj heq).1.symm
    calc
      #((U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k))
        ≤ #(T.image (fun x ↦ (x.1.1, x.1.2 ∪ x.2))) := Finset.card_le_card hsurj
      _ ≤ #T := Finset.card_image_le
      _ = (4 : ℕ).choose k * (n.choose 4 * n.choose (4 - k)) := by rw [hcard_T]; ring
      _ ≤ (4 : ℕ).choose k * (n ^ 4 * n ^ (4 - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (hchoose_le_pow n 4) (hchoose_le_pow n (4 - k)))
      _ = (4 : ℕ).choose k * n ^ (8 - k) := by rw [← pow_add]; congr 2; omega
  have hsum_le : ∀ k ∈ Finset.range 5,
      (∑ p ∈ (U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k),
        (q : ℝ) ^ (12 - (#(p.1 ∩ p.2)).choose 2)) ≤
        ((4 : ℕ).choose k : ℝ) * (n : ℝ) ^ (8 - k) * (q : ℝ) ^ (12 - k.choose 2) := by
    intro k hk
    have hcongr : ∑ p ∈ (U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k),
          (q : ℝ) ^ (12 - (#(p.1 ∩ p.2)).choose 2) =
        ∑ _ ∈ (U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k),
          (q : ℝ) ^ (12 - k.choose 2) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_cast : (#((U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k)) : ℝ) ≤
        ((4 : ℕ).choose k : ℝ) * (n : ℝ) ^ (8 - k) := by exact_mod_cast hfiber_card k hk
    exact mul_le_mul_of_nonneg_right hcard_cast (pow_nonneg q.2.1 _)
  calc
    ∑ k ∈ Finset.range 5,
        ∑ p ∈ (U ×ˢ U).filter (fun p ↦ #(p.1 ∩ p.2) = k),
          (q : ℝ) ^ (12 - (#(p.1 ∩ p.2)).choose 2)
      ≤ ∑ k ∈ Finset.range 5,
          ((4 : ℕ).choose k : ℝ) * (n : ℝ) ^ (8 - k) * (q : ℝ) ^ (12 - k.choose 2) :=
        Finset.sum_le_sum hsum_le
    _ = (n : ℝ) ^ 8 * (q : ℝ) ^ 12 + 4 * (n : ℝ) ^ 7 * (q : ℝ) ^ 12 +
          6 * (n : ℝ) ^ 6 * (q : ℝ) ^ 11 + 4 * (n : ℝ) ^ 5 * (q : ℝ) ^ 9 +
          (n : ℝ) ^ 4 * (q : ℝ) ^ 6 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have c0 : (4 : ℕ).choose 0 = 1 := by decide
        have c1 : (4 : ℕ).choose 1 = 4 := by decide
        have c2 : (4 : ℕ).choose 2 = 6 := by decide
        have c3 : (4 : ℕ).choose 3 = 4 := by decide
        have c4 : (4 : ℕ).choose 4 = 1 := by decide
        have k0 : (0 : ℕ).choose 2 = 0 := by decide
        have k1 : (1 : ℕ).choose 2 = 0 := by decide
        have k2 : (2 : ℕ).choose 2 = 1 := by decide
        have k3 : (3 : ℕ).choose 2 = 3 := by decide
        rw [c0, c1, c2, c3, c4, k0, k1, k2, k3]
        norm_num

/-! ### 2. Asymptotic `whp` events and superpolynomial decay -/

/-- A sequence of graph properties `P n : SimpleGraph (Fin n) → Prop` holds **with high
probability** (`whp`) in `G(Fin n, p n)` if `ℙ(G(Fin n, p n) ∈ P n) → 1` as `n → ∞`. -/
def WhpBinomialRandom (p : ℕ → unitInterval)
    (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | P n G}) atTop (𝓝 1)

/-- Unfolding lemma for `WhpBinomialRandom`. -/
theorem whpBinomialRandom_def (p : ℕ → unitInterval)
    (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) :
    WhpBinomialRandom p P ↔
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G | P n G}) atTop (𝓝 1) := Iff.rfl

/-- `WhpBinomialRandom p P` holds iff the failure probability tends to `0`. -/
theorem whpBinomialRandom_iff_tendsto_compl_zero (p : ℕ → unitInterval)
    (P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) :
    WhpBinomialRandom p P ↔
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G | ¬ P n G}) atTop (𝓝 0) := by
  have heq : ∀ n : ℕ, (G(Fin n, p n)).real {G | P n G} =
      1 - (G(Fin n, p n)).real {G | ¬ P n G} := fun n ↦ by
    have hc : ({G : SimpleGraph (Fin n) | P n G})ᶜ = {G | ¬ P n G} := by ext; simp
    rw [← hc, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    ring
  rw [whpBinomialRandom_def]
  constructor
  · intro h
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h
    simpa [heq] using hsub
  · intro h
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h
    simpa [heq] using hsub

/-- Eventual implication preserves `WhpBinomialRandom`. -/
theorem WhpBinomialRandom.mono {p : ℕ → unitInterval}
    {P Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (hP : WhpBinomialRandom p P)
    (himp : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), P n G → Q n G) :
    WhpBinomialRandom p Q := by
  rw [whpBinomialRandom_iff_tendsto_compl_zero] at hP ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hP
  filter_upwards [himp] with n hn
  exact measureReal_mono (fun G hQ hPG ↦ hQ (hn G hPG)) (measure_ne_top _ _)

/-- Binary conjunction of `whp` properties is `whp`. -/
theorem WhpBinomialRandom.and {p : ℕ → unitInterval}
    {P Q : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (hP : WhpBinomialRandom p P) (hQ : WhpBinomialRandom p Q) :
    WhpBinomialRandom p (fun n G ↦ P n G ∧ Q n G) := by
  rw [whpBinomialRandom_iff_tendsto_compl_zero] at hP hQ ⊢
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa using hP.add hQ)
  have hsub : {G : SimpleGraph (Fin n) | ¬ (P n G ∧ Q n G)} ⊆
      {G | ¬ P n G} ∪ {G | ¬ Q n G} := fun G h ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at h ⊢
    tauto
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_union_le {G | ¬ P n G} {G | ¬ Q n G})

/-- **Complement duality for `WhpBinomialRandom`**: `P n Gᶜ` holds `whp` in `G(Fin n, p n)` iff
`P n G` holds `whp` in `G(Fin n, σ (p n))`. -/
theorem whpBinomialRandom_compl_iff {p : ℕ → unitInterval}
    {P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} :
    WhpBinomialRandom p (fun n G ↦ P n Gᶜ) ↔
      WhpBinomialRandom (fun n ↦ σ (p n)) P := by
  rw [whpBinomialRandom_def, whpBinomialRandom_def]
  congr! 2 with n
  rw [measureReal_def, measureReal_def, ← map_compl_binomialRandom (Fin n) (p n),
    Measure.map_apply SimpleGraph.measurable_compl (Set.toFinite _).measurableSet]
  rfl

/-- Superpolynomial decay `f(n) = n^{-ω(1)}`: for every `c > 0`, eventually `|f(n)| ≤ n^(-c)`. -/
def IsSuperpolyDecay (f : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, |f n| ≤ (n : ℝ) ^ (-c)

/-- Unfolding lemma for `IsSuperpolyDecay`. -/
theorem isSuperpolyDecay_def (f : ℕ → ℝ) :
    IsSuperpolyDecay f ↔ ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, |f n| ≤ (n : ℝ) ^ (-c) := Iff.rfl

/-- The zero sequence has superpolynomial decay. -/
theorem isSuperpolyDecay_zero : IsSuperpolyDecay (fun _ ↦ 0) := fun c _ ↦
  Eventually.of_forall fun n ↦ by rw [abs_zero]; positivity

/-- Domination: if `IsSuperpolyDecay f` and eventually `|g n| ≤ |f n|`, then
`IsSuperpolyDecay g`. -/
theorem IsSuperpolyDecay.of_eventually_abs_le {f g : ℕ → ℝ} (hf : IsSuperpolyDecay f)
    (hle : ∀ᶠ n : ℕ in atTop, |g n| ≤ |f n|) : IsSuperpolyDecay g := fun c hc ↦
  (hle.and (hf c hc)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2

/-- Constant multiples preserve `IsSuperpolyDecay`. -/
theorem IsSuperpolyDecay.const_mul {f : ℕ → ℝ} (a : ℝ) (hf : IsSuperpolyDecay f) :
    IsSuperpolyDecay (fun n ↦ a * f n) := fun c hc ↦ by
  have h2 : 0 < c + 1 := by linarith
  filter_upwards [hf (c + 1) h2, eventually_ge_atTop (Nat.ceil (|a| + 1) + 1)] with n hn hge
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hna : |a| ≤ (n : ℝ) := by
    have hceil : (Nat.ceil (|a| + 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    exact (le_trans (by linarith) (Nat.le_ceil (|a| + 1))).trans hceil
  calc
    |a * f n| = |a| * |f n| := abs_mul a (f n)
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-(c + 1)) := mul_le_mul hna hn (abs_nonneg _) (by positivity)
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [rpow_one]
    _ = (n : ℝ) ^ (-c) := by rw [← rpow_add (by positivity)]; ring_nf

/-- Finite sums preserve `IsSuperpolyDecay`. -/
theorem IsSuperpolyDecay.add {f g : ℕ → ℝ} (hf : IsSuperpolyDecay f) (hg : IsSuperpolyDecay g) :
    IsSuperpolyDecay (fun n ↦ f n + g n) := fun c hc ↦ by
  filter_upwards [hf (c + 1) (by linarith), hg (c + 1) (by linarith),
    eventually_ge_atTop 2] with n hfn hgn h2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  calc
    |f n + g n| ≤ |f n| + |g n| := abs_add_le _ _
    _ ≤ (n : ℝ) ^ (-(c + 1)) + (n : ℝ) ^ (-(c + 1)) := add_le_add hfn hgn
    _ = 2 * (n : ℝ) ^ (-(c + 1)) := by ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-(c + 1)) := by gcongr
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [rpow_one]
    _ = (n : ℝ) ^ (-c) := by rw [← rpow_add (by positivity)]; ring_nf

/-- Multiplying by `n` preserves `IsSuperpolyDecay`. -/
theorem IsSuperpolyDecay.mul_natCast {f : ℕ → ℝ} (hf : IsSuperpolyDecay f) :
    IsSuperpolyDecay (fun n ↦ (n : ℝ) * f n) := fun c hc ↦ by
  filter_upwards [hf (c + 1) (by linarith), eventually_ge_atTop 1] with n hn h1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  calc
    |(n : ℝ) * f n| = (n : ℝ) * |f n| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-(c + 1)) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c + 1)) := by rw [rpow_one]
    _ = (n : ℝ) ^ (-c) := by rw [← rpow_add (by positivity)]; ring_nf

/-- Any superpolynomially decaying sequence tends to `0`. -/
theorem IsSuperpolyDecay.tendsto_zero {f : ℕ → ℝ} (hf : IsSuperpolyDecay f) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hf 1 zero_lt_one)
    ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)

/-- If `IsSuperpolyDecay f`, then `1 - f n → 1`. -/
theorem IsSuperpolyDecay.tendsto_one_sub {f : ℕ → ℝ} (hf : IsSuperpolyDecay f) :
    Tendsto (fun n ↦ 1 - f n) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub hf.tendsto_zero

/-- Exponential criterion: if `C * log n ≤ g n` eventually for every `C > 0`, then
`exp (-g n)` has superpolynomial decay. -/
theorem isSuperpolyDecay_exp_neg {g : ℕ → ℝ}
    (hg : ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop, C * log (n : ℝ) ≤ g n) :
    IsSuperpolyDecay (fun n ↦ exp (-g n)) := fun c hc ↦ by
  filter_upwards [hg c hc, eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [abs_of_pos (exp_pos _)]
  calc
    exp (-g n) ≤ exp (-(c * log (n : ℝ))) := exp_le_exp.mpr (neg_le_neg hn)
    _ = (n : ℝ) ^ (-c) := by rw [rpow_def_of_pos hn0]; ring_nf

/-! ### 3. Smooth probabilities and joint-regime witness -/

/-- **Smooth probability function**: `q(n + 1) - q(n) = o(1 / (q(n)² n³))` as `n → ∞`. -/
def IsSmoothProb (q : ℕ → unitInterval) : Prop :=
  (fun n : ℕ ↦ (q (n + 1) : ℝ) - (q n : ℝ)) =o[atTop]
    (fun n : ℕ ↦ 1 / ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3))

/-- Unfolding lemma for `IsSmoothProb`. -/
theorem isSmoothProb_def (q : ℕ → unitInterval) :
    IsSmoothProb q ↔ (fun n : ℕ ↦ (q (n + 1) : ℝ) - (q n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ 1 / ((q n : ℝ) ^ 2 * (n : ℝ) ^ 3)) := Iff.rfl

/-- Power-law probability sequence `q(n) = clamp_{[0,1]}(n^{-c})`. -/
noncomputable def powerLawProb (c : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((n : ℝ) ^ (-c))

/-- For `n ≥ 1` and `c ≥ 0`, `(powerLawProb c n : ℝ) = n ^ (-c)`. -/
@[simp]
theorem coe_powerLawProb {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (powerLawProb c n : ℝ) = (n : ℝ) ^ (-c) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) ^ (-c) := rpow_nonneg (by linarith) _
  have h1 : (n : ℝ) ^ (-c) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hc)
  rw [powerLawProb, Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

/-- The power-law sequence `q(n) = n^{-c}` satisfies `IsSmoothProb` whenever `2 / 3 < c`. -/
theorem isSmoothProb_powerLawProb {c : ℝ} (hc : 2 / 3 < c) :
    IsSmoothProb (powerLawProb c) := by
  have hc_pos : 0 < c := by linarith
  have hc_nn : 0 ≤ c := hc_pos.le
  have hmvt : ∀ᶠ n : ℕ in atTop,
      ‖(powerLawProb c (n + 1) : ℝ) - (powerLawProb c n : ℝ)‖ ≤
        c * (n : ℝ) ^ (-c - 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [coe_powerLawProb hc_nn (by omega), coe_powerLawProb hc_nn hn, Nat.cast_add, Nat.cast_one,
      Real.norm_eq_abs]
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt (fun t : ℝ ↦ t ^ (-c)) ((-c) * x ^ (-c - 1)) x := fun x hx ↦
      hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hn0 hx.1).ne')
    have hbound : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ‖(-c) * x ^ (-c - 1)‖ ≤ c * (n : ℝ) ^ (-c - 1) := fun x hx ↦ by
      have hx0 : 0 < x := lt_of_lt_of_le hn0 hx.1
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc_pos,
        abs_of_pos (rpow_pos_of_pos hx0 _)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hn0 hx.1 (by linarith)) hc_nn
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc (n : ℝ) ((n : ℝ) + 1))
      (fun x hx ↦ (hdiff x hx).hasDerivWithinAt)
      (fun x hx ↦ hbound x hx) (convex_Icc _ _)
      (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    simpa [Real.norm_eq_abs] using hle
  have hden : (fun n : ℕ ↦ 1 / ((powerLawProb c n : ℝ) ^ 2 * (n : ℝ) ^ 3)) =ᶠ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * c - 3)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [coe_powerLawProb hc_nn hn, one_div, mul_inv, ← rpow_natCast, ← rpow_natCast,
      ← rpow_mul hn0.le, ← rpow_neg hn0.le, ← rpow_neg hn0.le, ← rpow_add hn0]
    congr 1; ring
  have hratio : Tendsto (fun n : ℕ ↦ (c * (n : ℝ) ^ (-c - 1)) / (n : ℝ) ^ (2 * c - 3))
      atTop (𝓝 0) := by
    have hcongr : (fun n : ℕ ↦ (c * (n : ℝ) ^ (-c - 1)) / (n : ℝ) ^ (2 * c - 3)) =ᶠ[atTop]
        (fun n : ℕ ↦ c * (n : ℝ) ^ (-(3 * c - 2))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [mul_div_assoc, ← rpow_sub hn0]
      congr 2; ring
    refine Tendsto.congr' hcongr.symm ?_
    have hpos : 0 < 3 * c - 2 := by linarith
    simpa using (tendsto_const_nhds (x := c)).mul
      ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop)
  rw [isSmoothProb_def]
  refine (Asymptotics.isLittleO_of_tendsto' ?_ ?_).congr' .rfl hden.symm
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact absurd h0 (rpow_pos_of_pos hn0 _).ne'
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hratio (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hmvt, eventually_ge_atTop 1] with n hmn hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpos : 0 < (n : ℝ) ^ (2 * c - 3) := rpow_pos_of_pos hn0 _
    rw [norm_div, Real.norm_of_nonneg hpos.le]
    exact div_le_div_of_nonneg_right hmn hpos.le

/-- Concrete non-vacuity witness `q(n) = n^{-4/5}` simultaneously satisfying smoothness and the
asymptotic density bounds `n⁻¹ log n ≪ q ≪ n^{-7/9} ≪ n^{-2/3}`. -/
noncomputable def witnessProb : ℕ → unitInterval := powerLawProb (4 / 5)

/-- Dense complement witness `p(n) = 1 - n^{-4/5}`. -/
noncomputable def witnessDenseProb (n : ℕ) : unitInterval := σ (witnessProb n)

/-- `witnessProb` satisfies `IsSmoothProb`. -/
theorem isSmoothProb_witnessProb : IsSmoothProb witnessProb :=
  isSmoothProb_powerLawProb (by norm_num)

/-- `n⁻¹ log n = o(witnessProb n)`. -/
theorem inv_mul_log_isLittleO_witnessProb :
    (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (witnessProb n : ℝ)) := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    rw [witnessProb, coe_powerLawProb (by norm_num) hn] at h0
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact absurd h0 (rpow_pos_of_pos hn0 _).ne'
  · have hcongr : (fun n : ℕ ↦ ((n : ℝ)⁻¹ * log (n : ℝ)) / (witnessProb n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ ↦ log (n : ℝ) / (n : ℝ) ^ (1 / 5 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [witnessProb, coe_powerLawProb (by norm_num) hn, ← rpow_neg_one (n : ℝ),
        mul_comm _ (log (n : ℝ)), mul_div_assoc, ← rpow_sub hn0,
        div_eq_mul_inv (log (n : ℝ)), ← rpow_neg hn0.le]
      congr 2; norm_num
    refine Tendsto.congr' hcongr.symm ?_
    exact (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop

private lemma rpow_neg_isLittleO_rpow_neg {a b : ℝ} (hab : b < a) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-a)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-b)) := by
  have hpos : 0 < a - b := sub_pos.mpr hab
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact absurd h0 (rpow_pos_of_pos hn0 _).ne'
  · have hcongr : (fun n : ℕ ↦ (n : ℝ) ^ (-a) / (n : ℝ) ^ (-b)) =ᶠ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(a - b))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [← rpow_sub hn0]
      congr 2; ring
    refine Tendsto.congr' hcongr.symm ?_
    exact (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop

/-- `witnessProb n = o(n^{-7/9})` (since `7/9 < 4/5`). -/
theorem witnessProb_isLittleO_rpow_neg_seven_ninths :
    (fun n : ℕ ↦ (witnessProb n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))) := by
  have h2 : (fun n : ℕ ↦ (witnessProb n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 5 : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact coe_powerLawProb (by norm_num) hn
  exact (rpow_neg_isLittleO_rpow_neg (by norm_num : (7 / 9 : ℝ) < 4 / 5)).congr' h2.symm .rfl

/-- `witnessProb n = o(n^{-2/3})` (since `2/3 < 4/5`). -/
theorem witnessProb_isLittleO_rpow_neg_two_thirds :
    (fun n : ℕ ↦ (witnessProb n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
  have h2 : (fun n : ℕ ↦ (witnessProb n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 5 : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact coe_powerLawProb (by norm_num) hn
  exact (rpow_neg_isLittleO_rpow_neg (by norm_num : (2 / 3 : ℝ) < 4 / 5)).congr' h2.symm .rfl

/-! ### 4. Open conjectures (Section 8) -/

/-- Open conjecture on `K_{r-1}`-matchings in the remainder graph
(Zhifei Yan, `arXiv:2405.13914v2`): for `n^{-2/(r-1)} (log n)^{1/\binom{r-1}{2}} ≪ q ≪ n^{-2/r}`,
with high probability `G - S_r(G)` contains a `K_{r-1}`-matching covering all but `o(√μ_r)`
vertices of `V(G) \ S_r(G)`. -/
def CliqueMatchingRemainderConjecture (r : ℕ) : Prop :=
  ∀ q : ℕ → unitInterval,
    (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / ((r : ℝ) - 1))) *
      (log (n : ℝ)) ^ (1 / (((r - 1).choose 2 : ℕ) : ℝ))) =o[atTop] (fun n ↦ (q n : ℝ)) →
    (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / (r : ℝ)))) →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦
        (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
          ((n - #(maxCliqueMatchingVerts r G) -
            (r - 1) * maxCliqueMatchingSize (r - 1) (remainderCliqueGraph r G) : ℕ) : ℝ) ≤
              ε * √((n.choose r : ℝ) * (q n : ℝ) ^ (r.choose 2))})
        atTop (𝓝 1)

/-- Unfolding lemma for `CliqueMatchingRemainderConjecture`. -/
theorem cliqueMatchingRemainderConjecture_def (r : ℕ) :
    CliqueMatchingRemainderConjecture r ↔
      ∀ q : ℕ → unitInterval,
        (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / ((r : ℝ) - 1))) *
          (log (n : ℝ)) ^ (1 / (((r - 1).choose 2 : ℕ) : ℝ))) =o[atTop] (fun n ↦ (q n : ℝ)) →
        (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / (r : ℝ)))) →
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ ↦
            (G(Fin n, q n)).real {G : SimpleGraph (Fin n) |
              ((n - #(maxCliqueMatchingVerts r G) -
                (r - 1) * maxCliqueMatchingSize (r - 1) (remainderCliqueGraph r G) : ℕ) : ℝ) ≤
                  ε * √((n.choose r : ℝ) * (q n : ℝ) ^ (r.choose 2))})
            atTop (𝓝 1) := Iff.rfl

/-- Quantified `K_{r-1}`-matching remainder conjecture for all `r ≥ 4`
(Zhifei Yan, `arXiv:2405.13914v2`). -/
def ForallCliqueMatchingRemainderConjecture : Prop :=
  ∀ r : ℕ, 4 ≤ r → CliqueMatchingRemainderConjecture r

/-- Unfolding lemma for `ForallCliqueMatchingRemainderConjecture`. -/
theorem forallCliqueMatchingRemainderConjecture_def :
    ForallCliqueMatchingRemainderConjecture ↔
      ∀ r : ℕ, 4 ≤ r → CliqueMatchingRemainderConjecture r := Iff.rfl

/-- Open conjecture on chromatic fluctuations in the logarithmic regime
(Zhifei Yan, `arXiv:2405.13914v2`): when `n⁻¹ ≪ q = 1 - p ≪ n⁻¹ log n`, the typical deviation of
`χ(G(n, p))` from `𝔼[χ(G(n, p))]` is `Θ(√n · exp(-n q / 2))` (both upper tightness and lower
anti-concentration at that scale). -/
def LogRegimeChromaticFluctuationConjecture : Prop :=
  ∀ p : ℕ → unitInterval,
    let q : ℕ → ℝ := fun n ↦ 1 - (p n : ℝ)
    let σ_n : ℕ → ℝ := fun n ↦ √(n : ℝ) * exp (-(n : ℝ) * q n / 2)
    (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] q →
    q =o[atTop] (fun n ↦ (n : ℝ)⁻¹ * log (n : ℝ)) →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        C * σ_n n ≤ |(chromaticNum G : ℝ) -
          ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)|} ≤ ε) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ε ≤ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        c * σ_n n ≤ |(chromaticNum G : ℝ) -
          ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)|})

/-- Unfolding lemma for `LogRegimeChromaticFluctuationConjecture`. -/
theorem logRegimeChromaticFluctuationConjecture_def :
    LogRegimeChromaticFluctuationConjecture ↔
      ∀ p : ℕ → unitInterval,
        let q : ℕ → ℝ := fun n ↦ 1 - (p n : ℝ)
        let σ_n : ℕ → ℝ := fun n ↦ √(n : ℝ) * exp (-(n : ℝ) * q n / 2)
        (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] q →
        q =o[atTop] (fun n ↦ (n : ℝ)⁻¹ * log (n : ℝ)) →
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
            C * σ_n n ≤ |(chromaticNum G : ℝ) -
              ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)|} ≤ ε) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
          ε ≤ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
            c * σ_n n ≤ |(chromaticNum G : ℝ) -
              ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)|}) := Iff.rfl

end Papers.arxiv_2405_13914
