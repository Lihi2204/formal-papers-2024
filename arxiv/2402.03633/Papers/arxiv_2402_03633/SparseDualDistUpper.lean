module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03633.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 (Part 1): Linear-Test Security and Random `k`-Sparse Dual-Distance Upper Bound

Formalizes linear-test bias bounds from dual distance (`isLinearTestSecure_of_goodSparseMatrixDist`)
and the Lemma 7.2 hypergraph 2-core upper bound (`large_dual_distance_upper`) together with the
`m = 1` boundary witness (`large_dual_distance_zero_at_m_one`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-! ### Section 7.0: Linear Test Bias Formula and Security from Dual Distance -/

/-- When $A v \neq 0$, for every error vector $e \in F^m$ the inner product
$\langle s A + e, v \rangle = \langle s, A v \rangle + \langle e, v \rangle$ is uniformly
distributed over $F$ under $s \leftarrow \mathrm{Unif}(F^n)$, so $\mathrm{bias}_v(\mathcal{D}_A) =
0$. -/
theorem vectorBias_lpnTargetDist_of_mulVec_ne_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {v : Fin m → F} (hAv : A *ᵥ v ≠ 0) :
    vectorBias v (lpnTargetDist A ε hε0 hε1) = 0 := by
  let u := A *ᵥ v
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hAv (funext hall)
  -- For any fixed `c : F`, `Pr_{s ← Unif}[s ⬝ᵥ u + c = 0] = (Fintype.card F)⁻¹`!
  have hunif_hit : ∀ c : F,
      (((PMF.uniformOfFintype (Fin n → F)).map
        fun s ↦ decide (dotProduct s u + c = 0)) true).toReal =
      (Fintype.card F : ℝ)⁻¹ := by
    intro c
    -- Bijection `(Fin n → F) ≃ ({s // s ⬝ᵥ u + c = 0} × F)` adjusting coordinate `i₀`
    let eHit : (Fin n → F) ≃ ({s : Fin n → F // dotProduct s u + c = 0} × F) :=
      { toFun := fun s ↦
          (⟨Function.update s i₀ (s i₀ - (dotProduct s u + c) / u i₀), by
            change ∑ i, Function.update s i₀ (s i₀ - (dotProduct s u + c) / u i₀) i * u i + c = 0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
            have herase :
                ∑ i ∈ Finset.univ.erase i₀,
                  Function.update s i₀ (s i₀ - (dotProduct s u + c) / u i₀) i * u i =
                ∑ i ∈ Finset.univ.erase i₀, s i * u i :=
              Finset.sum_congr rfl fun i hi ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [herase, sub_mul, div_mul_cancel₀ _ hi₀]
            have hfull : s i₀ * u i₀ + ∑ i ∈ Finset.univ.erase i₀, s i * u i = dotProduct s u :=
              Finset.add_sum_erase Finset.univ (fun i ↦ s i * u i) (Finset.mem_univ i₀)
            calc
              (s i₀ * u i₀ - (dotProduct s u + c)) +
                  ∑ i ∈ Finset.univ.erase i₀, s i * u i + c
                  = (s i₀ * u i₀ + ∑ i ∈ Finset.univ.erase i₀, s i * u i) - dotProduct s u := by
                    ring
              _ = 0 := by rw [hfull, sub_self]⟩,
          dotProduct s u + c)
        invFun := fun p ↦ Function.update p.1.1 i₀ (p.1.1 i₀ + p.2 / u i₀)
        left_inv := fun s ↦ by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        right_inv := fun ⟨⟨s, hs⟩, z⟩ ↦ by
          apply Prod.ext
          · apply Subtype.ext; ext i
            by_cases hi : i = i₀
            · subst hi
              have hdot : dotProduct (Function.update s i (s i + z / u i)) u + c = z := by
                change ∑ r, Function.update s i (s i + z / u i) r * u r + c = z
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
                have herase :
                    ∑ r ∈ Finset.univ.erase i,
                      Function.update s i (s i + z / u i) r * u r =
                    ∑ r ∈ Finset.univ.erase i, s r * u r :=
                  Finset.sum_congr rfl fun r hr ↦ by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
                rw [herase, add_mul, div_mul_cancel₀ _ hi₀]
                have hs' : (s i * u i + ∑ r ∈ Finset.univ.erase i, s r * u r) + c = 0 := by
                  simpa [dotProduct] using
                    congrArg (· + c) (Finset.add_sum_erase Finset.univ (fun r ↦ s r * u r)
                      (Finset.mem_univ i)) |>.trans hs
                calc
                  (s i * u i + z) + ∑ r ∈ Finset.univ.erase i, s r * u r + c
                      = ((s i * u i + ∑ r ∈ Finset.univ.erase i, s r * u r) + c) + z := by ring
                  _ = z := by rw [hs', zero_add]
              simp [hdot]
            · simp [hi]
          · change ∑ r, Function.update s i₀ (s i₀ + z / u i₀) r * u r + c = z
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
            have herase :
                ∑ r ∈ Finset.univ.erase i₀,
                  Function.update s i₀ (s i₀ + z / u i₀) r * u r =
                ∑ r ∈ Finset.univ.erase i₀, s r * u r :=
              Finset.sum_congr rfl fun r hr ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
            rw [herase, add_mul, div_mul_cancel₀ _ hi₀]
            have hs' : (s i₀ * u i₀ + ∑ r ∈ Finset.univ.erase i₀, s r * u r) + c = 0 := by
              simpa [dotProduct] using
                congrArg (· + c) (Finset.add_sum_erase Finset.univ (fun r ↦ s r * u r)
                  (Finset.mem_univ i₀)) |>.trans hs
            calc
              (s i₀ * u i₀ + z) + ∑ r ∈ Finset.univ.erase i₀, s r * u r + c
                  = ((s i₀ * u i₀ + ∑ r ∈ Finset.univ.erase i₀, s r * u r) + c) + z := by ring
              _ = z := by rw [hs', zero_add] }
    have hcard := Fintype.card_congr eHit
    simp only [Fintype.card_prod, Fintype.card_subtype] at hcard
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    have hfilt :
        (∑ s : Fin n → F,
          if true = decide (dotProduct s u + c = 0) then
            (Fintype.card (Fin n → F) : ℝ≥0∞)⁻¹ else 0) =
        ((Finset.univ.filter fun s : Fin n → F ↦ dotProduct s u + c = 0).card : ℝ≥0∞) *
          (Fintype.card (Fin n → F) : ℝ≥0∞)⁻¹ := by
      have heq_if : ∀ s : Fin n → F,
          (if true = decide (dotProduct s u + c = 0) then
            (Fintype.card (Fin n → F) : ℝ≥0∞)⁻¹ else 0) =
          if dotProduct s u + c = 0 then (Fintype.card (Fin n → F) : ℝ≥0∞)⁻¹ else 0 := by
        intro s
        by_cases h0 : dotProduct s u + c = 0 <;> simp [h0]
      simp_rw [heq_if, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hfilt, hcard, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_mul]
    have hpos1 : (0 : ℝ) < ((Finset.univ.filter fun s : Fin n → F ↦
        dotProduct s u + c = 0).card : ℝ) := by
      have htot_pos : (0 : ℝ) < (Fintype.card (Fin n → F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [hcard, Nat.cast_mul] at htot_pos
      exact pos_of_mul_pos_left htot_pos (Nat.cast_nonneg _)
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hpos1.ne', hq_pos.ne']
  -- Swap `s` and `e` in `lpnTargetDist`!
  rw [vectorBias_eq]
  have hprob :
      (((lpnTargetDist A ε hε0 hε1).map fun x ↦ decide (dotProduct v x = 0)) true).toReal =
        (Fintype.card F : ℝ)⁻¹ := by
    rw [lpnTargetDist_eq, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    simp_rw [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    simp only [Function.comp_apply]
    have hmap_e : ∀ e : Fin m → F,
        ((PMF.uniformOfFintype (Fin n → F)).bind fun s ↦
          PMF.pure (decide (dotProduct v (s ᵥ* A + e) = 0))) =
        (PMF.uniformOfFintype (Fin n → F)).map fun s ↦
          decide (dotProduct v (s ᵥ* A + e) = 0) :=
      fun _ ↦ PMF.bind_pure_comp _ _
    simp_rw [hmap_e]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    have heach : ∀ e : Fin m → F,
        (((PMF.uniformOfFintype (Fin n → F)).map
          fun s ↦ decide (dotProduct v (s ᵥ* A + e) = 0)) true).toReal =
        (Fintype.card F : ℝ)⁻¹ := by
      intro e
      have hrew : ∀ s : Fin n → F,
          dotProduct v (s ᵥ* A + e) = dotProduct s u + dotProduct v e := by
        intro s
        rw [dotProduct_add, dotProduct_comm v (s ᵥ* A), vecMul_dotProduct_eq]
      simp_rw [hrew]
      exact hunif_hit (dotProduct v e)
    simp_rw [ENNReal.toReal_mul, heach, ← Finset.sum_mul]
    have hsum1 := congrArg ENNReal.toReal (vecBernoulliPMF F (Fin m) ε hε0 hε1).tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one]
      at hsum1
    rw [hsum1, one_mul]
  rw [hprob, sub_self, abs_zero]

/-- When $A v = 0$, $\langle s A + e, v \rangle = \langle v, e \rangle$ is independent of $s$, so
$\mathrm{bias}_v(\mathcal{D}_A) = \mathrm{bias}_v(\mathrm{Ber}(F, \varepsilon)^m) =
(1 - |F|^{-1}) \cdot |1 - \frac{|F|}{|F| - 1}\varepsilon|^{\mathrm{wt}(v)}$. -/
theorem vectorBias_lpnTargetDist_of_mulVec_eq_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {v : Fin m → F} (hAv : A *ᵥ v = 0) :
    vectorBias v (lpnTargetDist A ε hε0 hε1) =
      (1 - (Fintype.card F : ℝ)⁻¹) *
        |bernoulliBiasFactor (Fintype.card F) ε (hammingNorm v)| := by
  have heq :
      (lpnTargetDist A ε hε0 hε1).map (fun x ↦ decide (dotProduct v x = 0)) =
      (vecBernoulliPMF F (Fin m) ε hε0 hε1).map (fun e ↦ decide (dotProduct v e = 0)) := by
    rw [lpnTargetDist_eq, PMF.map_bind]
    have hconst : ∀ s : Fin n → F,
        ((vecBernoulliPMF F (Fin m) ε hε0 hε1).map fun e ↦ s ᵥ* A + e).map
          (fun x ↦ decide (dotProduct v x = 0)) =
        (vecBernoulliPMF F (Fin m) ε hε0 hε1).map (fun e ↦ decide (dotProduct v e = 0)) := by
      intro s
      rw [PMF.map_comp]
      congr 1; funext e
      simp [Function.comp_apply, dotProduct_add, dotProduct_comm v (s ᵥ* A),
        vecMul_dotProduct_eq, hAv]
    simp_rw [hconst, PMF.bind_const]
  rw [vectorBias_eq, heq, ← vectorBias_eq, vectorBias_vecBernoulliPMF]

/-- Over $\mathbb{F}_2$, if `HasDualDistanceAtLeast A d`, then every nonzero linear test vector
$v \in \mathbb{F}_2^m \setminus \{0\}$ has bias at most $\frac{1}{2} |1 - 2 \varepsilon|^d$
against $\mathcal{D}_A$ (`7-cryptanalysis.tex:5,25`). -/
theorem vectorBias_lpnTargetDist_le_of_hasDualDistanceAtLeast
    {n m d : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : InformationTheory.HasDualDistanceAtLeast A d)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    vectorBias v (lpnTargetDist A ε hε0 hε1) ≤ (1 / 2 : ℝ) * |1 - 2 * ε| ^ d := by
  by_cases hAv : A *ᵥ v = 0
  · rw [vectorBias_lpnTargetDist_of_mulVec_eq_zero A hε0 hε1 hAv]
    have hc : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
    rw [bernoulliBiasFactor_eq, hc, abs_pow, show (2 : ℝ) / (2 - 1) * ε = 2 * ε by ring,
      show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num]
    have hd_le : d ≤ hammingNorm v := hA v hv hAv
    have habs_le1 : |1 - 2 * ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) habs_le1 hd_le) (by norm_num)
  · rw [vectorBias_lpnTargetDist_of_mulVec_ne_zero A hε0 hε1 hAv]
    positivity

/-- **Dual Distance Implies Security Against Linear Tests (`7-cryptanalysis.tex:7-42,57`)**: if an
ensemble `M` fails `HasDualDistanceAtLeast _ (d sec)` with probability at most `δ sec`, then for
every circuit budget `T` and every bias threshold `β sec > (1 / 2) * |1 - 2 * ε sec| ^ (d sec)`,
`M` is `(T, β, δ)`-secure against linear tests (`IsLinearTestSecure`). -/
theorem isLinearTestSecure_of_dualDistance
    {nDim m d T : ℕ → ℕ}
    {M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2))}
    {ε β δ : ℕ → ℝ} {hε0 : ∀ sec, 0 ≤ ε sec} {hε1 : ∀ sec, ε sec ≤ 1}
    (herr : ∀ sec,
      (((M sec).toOuterMeasure
        {A | ¬ InformationTheory.HasDualDistanceAtLeast A (d sec)}).toReal) ≤ δ sec)
    (hβ : ∀ sec, (1 / 2 : ℝ) * |1 - 2 * ε sec| ^ (d sec) < β sec) :
    IsLinearTestSecure nDim m M ε hε0 hε1 T β δ := by
  intro A _ sec
  have hsub :
      ({mat | A sec (matBitsEquiv (nDim sec) (m sec) mat) ≠ 0 ∧
        β sec ≤
          vectorBias (A sec (matBitsEquiv (nDim sec) (m sec) mat))
            (lpnTargetDist mat (ε sec) (hε0 sec) (hε1 sec))} : Set _) ⊆
      {mat | ¬ InformationTheory.HasDualDistanceAtLeast mat (d sec)} := by
    rintro mat ⟨hv0, hge⟩ hdd
    have hle := vectorBias_lpnTargetDist_le_of_hasDualDistanceAtLeast hdd (hε0 sec) (hε1 sec) hv0
    linarith [hβ sec]
  exact (ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
    (measure_mono hsub)).trans (herr sec)

/-! ### Section 7.1: Lemma 7.2 — Random $k$-Sparse Dual Distance (`lem:large-dual-distance`) -/

/-- Exact `Finset` of $k$-sparse vectors in $F^n$ (`hammingNorm v = k`). -/
@[expose] def spVecFinset (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (n k : ℕ) :
    Finset (Fin n → F) :=
  Finset.univ.filter fun v ↦ hammingNorm v = k

/-- Exact `Finset` $\mathrm{SpMat}(n, m, k, F)$ of column-$k$-sparse matrices in $F^{n \times m}$
(`7-cryptanalysis.tex:47,52`). -/
@[expose] def spMatFinset (F : Type*) [Zero F] [Fintype F] [DecidableEq F] (n m k : ℕ) :
    Finset (Matrix (Fin n) (Fin m) F) :=
  Finset.univ.filter fun M ↦ ∀ j : Fin m, hammingNorm (fun i ↦ M i j) = k

/-- Canonical $k$-sparse vector putting $1$ in the first $k$ coordinates and $0$ elsewhere. -/
def firstKOnesVec (F : Type*) [Zero F] [One F] (n k : ℕ) : Fin n → F :=
  fun i ↦ if i.1 < k then 1 else 0

theorem firstKOnesVec_mem_spVecFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hkn : k ≤ n) : firstKOnesVec F n k ∈ spVecFinset F n k := by
  rw [spVecFinset, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  change (Finset.univ.filter fun i : Fin n ↦ firstKOnesVec F n k i ≠ 0).card = k
  rw [← Finset.card_range k]
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ by
      have hne := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_range]
      by_contra hge
      exact hne (by simp [firstKOnesVec, hge]))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, (Finset.mem_range.mp hr).trans_le hkn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [firstKOnesVec, Finset.mem_range.mp hr]⟩,
      rfl⟩)

theorem spVecFinset_nonempty (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hkn : k ≤ n) : (spVecFinset F n k).Nonempty :=
  ⟨firstKOnesVec F n k, firstKOnesVec_mem_spVecFinset F hkn⟩

theorem spMatFinset_nonempty (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) {n k : ℕ} (hkn : k ≤ n) : (spMatFinset F n m k).Nonempty := by
  refine ⟨Matrix.of fun i _ ↦ firstKOnesVec F n k i, ?_⟩
  rw [spMatFinset, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
  exact (Finset.mem_filter.mp (firstKOnesVec_mem_spVecFinset F hkn)).2

/-- Uniform distribution over $\mathrm{SpMat}(n, m, k, F)$ (`7-cryptanalysis.tex:52`). -/
noncomputable def randomKSparseMatrixPMF (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m k : ℕ) (hkn : k ≤ n) : PMF (Matrix (Fin n) (Fin m) F) :=
  PMF.uniformOfFinset (spMatFinset F n m k) (spMatFinset_nonempty F m hkn)

/-- Cardinality of `spVecFinset F n k` is `n.choose k * (Fintype.card F - 1) ^ k`. -/
theorem card_spVecFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) :
    (spVecFinset F n k).card = n.choose k * (Fintype.card F - 1) ^ k := by
  -- Partition `spVecFinset F n k` by support `S ∈ univ.powersetCard k`, each fiber having size
  -- `(Fintype.card F - 1) ^ k`!
  let suppMap (v : Fin n → F) : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hpart :
      spVecFinset F n k =
        (Finset.univ.powersetCard k).biUnion (fun S ↦
          (spVecFinset F n k).filter fun v ↦ suppMap v = S) := by
    ext v
    simp only [spVecFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, suppMap, hammingNorm]
    exact ⟨fun hv ↦ ⟨_, ⟨Finset.subset_univ _, hv⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
  rw [hpart, Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((spVecFinset F n k).filter fun v ↦ suppMap v = S).card = (Fintype.card F - 1) ^ k := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let nzType := {a : F // a ≠ 0}
    have hnz_card : Fintype.card nzType = Fintype.card F - 1 := by
      rw [Fintype.card_subtype]
      have heq : (Finset.univ.filter fun a : F ↦ a ≠ 0) = Finset.univ.erase 0 := by
        ext a; simp
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    let eFib : (S → nzType) ≃ {v // v ∈ (spVecFinset F n k).filter fun v ↦ suppMap v = S} :=
      { toFun := fun f ↦
          ⟨fun i ↦ if hi : i ∈ S then (f ⟨i, hi⟩).1 else 0, by
            have hsupp : suppMap (fun i ↦ if hi : i ∈ S then (f ⟨i, hi⟩).1 else 0) = S := by
              ext i
              simp only [suppMap, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ S
              · simp [hi, (f ⟨i, hi⟩).2]
              · simp [hi]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsupp⟩
            change (suppMap _).card = k
            rw [hsupp, hScard]⟩
        invFun := fun ⟨v, hv⟩ ⟨i, hi⟩ ↦
          ⟨v i, by
            have hs := (Finset.mem_filter.mp hv).2
            have hmem : i ∈ suppMap v := hs ▸ hi
            exact (Finset.mem_filter.mp hmem).2⟩
        left_inv := fun f ↦ by ext ⟨i, hi⟩; simp [hi]
        right_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext; ext i
          by_cases hi : i ∈ S
          · simp [hi]
          · have hs := (Finset.mem_filter.mp hv).2
            have hnot : i ∉ suppMap v := hs ▸ hi
            have hz : v i = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp [hi, hz] }
    have hc := (Fintype.card_coe _).symm.trans (Fintype.card_congr eFib).symm
    rwa [Fintype.card_fun, Fintype.card_coe, hScard, hnz_card] at hc
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Sampling $M \leftarrow \mathrm{SpMat}(n, m, k, F)$ uniformly is identical to sampling $m$
independent uniform columns from `spVecFinset F n k`. -/
theorem randomKSparseMatrixPMF_eq_pi_cols (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m k : ℕ) (hkn : k ≤ n) :
    randomKSparseMatrixPMF F n m k hkn =
      (Cslib.Probability.PMF.pi (fun _ : Fin m ↦
        PMF.uniformOfFinset (spVecFinset F n k) (spVecFinset_nonempty F hkn))).map
          (fun cols ↦ Matrix.of fun i j ↦ cols j i) := by
  -- Bijection between `spMatFinset F n m k` and `Fin m → spVecFinset F n k`
  let colEquiv : {M // M ∈ spMatFinset F n m k} ≃ (Fin m → {v // v ∈ spVecFinset F n k}) :=
    { toFun := fun ⟨M, hM⟩ j ↦
        ⟨fun i ↦ M i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2 j⟩⟩
      invFun := fun cols ↦
        ⟨Matrix.of fun i j ↦ (cols j).1 i,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (Finset.mem_filter.mp (cols j).2).2⟩⟩
      left_inv := fun ⟨M, _⟩ ↦ by apply Subtype.ext; ext i j; rfl
      right_inv := fun cols ↦ by ext j i; rfl }
  have hcard_mat : (spMatFinset F n m k).card = (spVecFinset F n k).card ^ m := by
    have hc := (Fintype.card_coe _).symm.trans (Fintype.card_congr colEquiv)
    rwa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hc
  ext M₀
  rw [randomKSparseMatrixPMF, PMF.uniformOfFinset_apply, PMF.map_apply, tsum_fintype]
  by_cases hM₀ : M₀ ∈ spMatFinset F n m k
  · rw [ite_eq_left hM₀]
    let c₀ : Fin m → Fin n → F := fun j i ↦ M₀ i j
    rw [Finset.sum_eq_single c₀]
    · simp only [Cslib.Probability.PMF.pi_apply, PMF.uniformOfFinset_apply]
      have hall : ∀ j : Fin m, c₀ j ∈ spVecFinset F n k := fun j ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM₀).2 j⟩
      simp_rw [ite_eq_left (hall _), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hcard_mat, Nat.cast_pow, ENNReal.inv_pow]
      have hM_eq : (Matrix.of fun i j ↦ c₀ j i) = M₀ := by ext i j; rfl
      simp [hM_eq]
    · intro cols _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      ext j i
      exact (congrFun (congrFun heq i) j).symm
    · simp
  · rw [ite_eq_right hM₀]
    symm
    refine Finset.sum_eq_zero fun cols _ ↦ ?_
    by_cases heq : M₀ = Matrix.of fun i j ↦ cols j i
    · subst heq
      rw [ite_eq_left rfl, Cslib.Probability.PMF.pi_apply]
      -- Some column `j` must not be in `spVecFinset`!
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, cols j₀ ∉ spVecFinset F n k := by
        by_contra hall; push Not at hall
        apply hM₀
        rw [spMatFinset, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun j ↦ (Finset.mem_filter.mp (hall j)).2⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by rw [PMF.uniformOfFinset_apply, ite_eq_right hj₀])
    · rw [ite_eq_right heq]

/-- Whenever $n < m$, every matrix $A \in F^{n \times m}$ has nontrivial right kernel
`A.checkedBy ≠ ⊥`, so `¬ HasDualDistanceAtLeast A (t + 1) ↔ dualDistance A ≤ t`. -/
theorem checkedBy_ne_bot_of_lt {F : Type*} [Field F] {n m : ℕ}
    (hnm : n < m) (A : Matrix (Fin n) (Fin m) F) : A.checkedBy ≠ ⊥ := by
  intro hbot
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmem : x ∈ A.checkedBy := (Matrix.mem_checkedBy_iff (H := A) (x := x)).mpr
      (LinearMap.mem_ker.mp hx)
    rwa [hbot, Submodule.mem_bot] at hmem
  have hdim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hdim
  have hle : Module.finrank F (LinearMap.range A.mulVecLin) ≤ n := by
    simpa [Module.finrank_fin_fun] using
      Submodule.finrank_le (LinearMap.range A.mulVecLin)
  omega

/-- **Source-Note Witness (`7-cryptanalysis.tex:49-54`, Lemma 7.2 at $m = 1$)**: at $m = 1$
(which satisfies $m = O(n^{1 + (k/2 - 1)(1 - \delta)})$ for all $n \ge 1$), every column-$k$-sparse
matrix $M \in \mathrm{SpMat}(n, 1, k, F)$ ($1 \le k \le n$) has a single nonzero column and hence
trivial right kernel, so `HasDualDistanceAtLeast M d` holds with probability $1$ (failure
probability $0 \neq \Omega((k / n^\delta)^{k - 2})$). Thus the $\Omega((k / n^\delta)^{k - 2})$
lower bound in Lemma 7.2 requires $m = \Theta(n^{1 + (k/2 - 1)(1 - \delta)})$. -/
theorem large_dual_distance_zero_at_m_one
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (d : ℕ) :
    (((randomKSparseMatrixPMF F n 1 k hkn).toOuterMeasure
      {M | ¬ InformationTheory.HasDualDistanceAtLeast M d}).toReal) = 0 := by
  have hempty :
      ({M : Matrix (Fin n) (Fin 1) F |
        M ∈ spMatFinset F n 1 k ∧ ¬ InformationTheory.HasDualDistanceAtLeast M d} : Set _) = ∅ := by
    ext M
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
    intro hM hnot
    apply hnot
    intro x hx0 hMx
    have hx_0 : x 0 ≠ 0 := by
      intro hz; apply hx0; ext j; fin_cases j; exact hz
    have hcol : ∀ i : Fin n, M i 0 = 0 := by
      intro i
      have hi := congrFun hMx i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_right hx_0
    have hnorm0 : hammingNorm (fun i ↦ M i 0) = 0 :=
      hammingNorm_eq_zero.mpr (funext hcol)
    have hnormk : hammingNorm (fun i ↦ M i 0) = k :=
      (Finset.mem_filter.mp hM).2 0
    omega
  rw [randomKSparseMatrixPMF, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_eq_zero_iff]
  left
  refine Finset.sum_eq_zero fun M _ ↦ ?_
  by_cases hM : M ∈ spMatFinset F n 1 k
  · have hdd : InformationTheory.HasDualDistanceAtLeast M d := by
      by_contra hnot
      have : M ∈ (∅ : Set _) := hempty ▸ ⟨hM, hnot⟩
      exact this
    simp [hdd]
  · simp [PMF.uniformOfFinset_apply, hM]

theorem succ_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  rw [Nat.choose_succ_succ, add_mul, add_mul, Nat.choose_succ_right_eq]
  rcases le_or_gt k n with hkn | hgt
  · have hsum : (k + 1) + (n - k) = n + 1 := by omega
    rw [← mul_add, hsum]
    ring
  · rw [Nat.choose_eq_zero_of_lt hgt]
    simp

private lemma choose_div_choose_le_pow {u n k : ℕ} (hun : u ≤ n) :
    (u.choose k : ℝ) / (n.choose k : ℝ) ≤ ((u : ℝ) / (n : ℝ)) ^ k := by
  by_cases hkn : k ≤ n
  · by_cases hku : k ≤ u
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hk0 : k = 0 := by omega
        subst hk0; simp
      · -- Induction on `k`: `u.choose (k + 1) * (k + 1) = u * (u - 1).choose k`
        revert u n
        induction k with
        | zero => intro u n _ _ _ _; simp
        | succ k ih =>
          intro u n hun hkn hku hn_pos
          rcases u with _ | u'
          · omega
          · rcases n with _ | n'
            · omega
            · have hu_id : ((u' + 1).choose (k + 1) : ℝ) * (k + 1 : ℝ) =
                  (u' + 1 : ℝ) * (u'.choose k : ℝ) := by
                exact_mod_cast (succ_mul_choose_eq u' k).symm
              have hn_id : ((n' + 1).choose (k + 1) : ℝ) * (k + 1 : ℝ) =
                  (n' + 1 : ℝ) * (n'.choose k : ℝ) := by
                exact_mod_cast (succ_mul_choose_eq n' k).symm
              have hdiv_eq :
                  ((u' + 1).choose (k + 1) : ℝ) / ((n' + 1).choose (k + 1) : ℝ) =
                    ((u' + 1 : ℝ) / (n' + 1 : ℝ)) *
                      ((u'.choose k : ℝ) / (n'.choose k : ℝ)) := by
                have hk1_ne : ((k + 1 : ℝ)) ≠ 0 := by positivity
                have hn_ch_pos : (0 : ℝ) < ((n' + 1).choose (k + 1) : ℝ) :=
                  Nat.cast_pos.mpr (Nat.choose_pos hkn)
                have hn'_ch_pos : (0 : ℝ) < (n'.choose k : ℝ) :=
                  Nat.cast_pos.mpr (Nat.choose_pos (by omega))
                apply mul_right_cancel₀ hk1_ne
                rw [div_mul_eq_mul_div, hu_id]
                field_simp [hn_ch_pos.ne', hn'_ch_pos.ne', hk1_ne]
                rw [mul_assoc, mul_assoc, hn_id]
              rw [hdiv_eq, pow_succ']
              push_cast
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases Nat.eq_zero_or_pos n' with rfl | hn'_pos
              · have hu0 : u' = 0 := by omega
                subst hu0
                have hk0 : k = 0 := by omega
                subst hk0; simp
              · refine (ih (by omega) (by omega) (by omega) hn'_pos).trans ?_
                refine pow_le_pow_left₀ (by positivity) ?_ k
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hunR : (u' : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (by omega : u' ≤ n')
                nlinarith
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hku), Nat.cast_zero, zero_div]
      positivity
  · have hku : u < k := lt_of_le_of_lt hun (Nat.lt_of_not_ge hkn)
    rw [Nat.choose_eq_zero_of_lt hku, Nat.cast_zero, zero_div]
    positivity

/-- **Lemma 7.2 — Upper Bound (`lem:large-dual-distance`, `7-cryptanalysis.tex:49-54`)**: over any
finite field $F$, for any constant $k \ge 3$, $0 < \delta < 1$, and $C_m > 0$, there exist
constants $c > 0$, $C_{\mathrm{hi}} > 0$, and $N_0 \in \mathbb{N}$ such that for all $n \ge N_0$
and all $m \le C_m n^{1 + (k / 2 - 1)(1 - \delta)}$ ($k \le n$),
$\Pr_{M \leftarrow \mathrm{SpMat}(n, m, k, F)}[\neg \mathrm{HasDualDistanceAtLeast}(M,
\lfloor c n^\delta \rfloor + 1)] \le C_{\mathrm{hi}} (k / n^\delta)^{k - 2}$ (and when $n < m$,
$\neg \mathrm{HasDualDistanceAtLeast}(M, \lfloor c n^\delta \rfloor + 1) \leftrightarrow
\mathrm{dd}(M) \le \lfloor c n^\delta \rfloor$). -/
theorem large_dual_distance_upper
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 3 ≤ k) {δ C_m : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hCm : 0 < C_m) :
    ∃ c C_hi : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 0 < C_hi ∧
      ∀ n ≥ N₀, ∀ (hkn : k ≤ n) (m : ℕ),
        (m : ℝ) ≤ C_m * (n : ℝ) ^ (1 + ((k : ℝ) / 2 - 1) * (1 - δ)) →
        (((randomKSparseMatrixPMF F n m k hkn).toOuterMeasure
          {M | ¬ InformationTheory.HasDualDistanceAtLeast M (⌊c * (n : ℝ) ^ δ⌋₊ + 1)}).toReal) ≤
          C_hi * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_half_pos : 0 < (k : ℝ) / 2 - 1 := by linarith
  -- Constant `A_k := e ^ (1 + k / 2) * (k / 2) ^ (k / 2) * C_m > 0`
  let A_k : ℝ := Real.exp (1 + (k : ℝ) / 2) * ((k : ℝ) / 2) ^ ((k : ℝ) / 2) * C_m
  have hAk_pos : 0 < A_k := by dsimp [A_k]; positivity
  -- Choose `c > 0` so `A_k * c ^ (k / 2 - 1) ≤ 1 / 2` and `c < 1 / (2 * k)`!
  let c : ℝ := min (1 / (4 * (k : ℝ))) ((1 / (2 * A_k)) ^ (1 / ((k : ℝ) / 2 - 1)))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hAk_c_half : A_k * c ^ ((k : ℝ) / 2 - 1) ≤ 1 / 2 := by
    have hc_le : c ≤ (1 / (2 * A_k)) ^ (1 / ((k : ℝ) / 2 - 1)) := min_le_right _ _
    have hr := Real.rpow_le_rpow hc_pos.le hc_le hk_half_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hk_half_pos.ne', Real.rpow_one] at hr
    calc
      A_k * c ^ ((k : ℝ) / 2 - 1) ≤ A_k * (1 / (2 * A_k)) :=
        mul_le_mul_of_nonneg_left hr hAk_pos.le
      _ = 1 / 2 := by field_simp [hAk_pos.ne']
  -- Let `S_log n := ⌈((k : ℝ) + 2) / Real.log 2 * Real.log (n : ℝ)⌉₊`.
  -- As `n → ∞`:
  -- 1. `n ^ (1 - δ) ≥ 4 * k` (so `k * ⌊c * n ^ δ⌋₊ / 2 ≤ n`);
  -- 2. `A_k * (4 / n ^ δ) ^ (k / 2 - 1) ≤ 1`;
  -- 3. `A_k * (S_log n / n ^ δ) ^ (k / 2 - 1) ≤ 1` and
  --    `(S_log n) * ((S_log n) ^ 2 / n ^ δ) ^ (k - 2) ≤ 1`!
  let a_log : ℝ := ((k : ℝ) + 2) / Real.log 2
  have halog_pos : 0 < a_log := div_pos (by positivity) (Real.log_pos (by norm_num))
  -- `(log n + 1) ^ 3 / n ^ δ → 0` because `((log n) / n ^ (δ / 3)) ^ 3 → 0`!
  have hlog_little :
      Filter.Tendsto (fun n : ℕ ↦ (a_log * Real.log (n : ℝ) + 1) ^ 3 / (n : ℝ) ^ δ)
        Filter.atTop (nhds 0) := by
    have hd3 : 0 < δ / 3 := by linarith
    have h1 := ((isLittleO_log_rpow_atTop hd3).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) _ _)
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ a_log * (Real.log (n : ℝ) / (n : ℝ) ^ (δ / 3)) + 1 / (n : ℝ) ^ (δ / 3))
        Filter.atTop (nhds 0) := by
      have hinv := ((tendsto_rpow_atTop hd3).comp
        (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) _ _)).inv_tendsto_atTop
      simpa using (h1.const_mul a_log).add hinv
    have h3 := h2.pow 3
    simp only [zero_pow (by decide : 3 ≠ 0)] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    change (a_log * (Real.log (n : ℝ) / (n : ℝ) ^ (δ / 3)) + 1 / (n : ℝ) ^ (δ / 3)) ^ 3 =
      (a_log * Real.log (n : ℝ) + 1) ^ 3 / (n : ℝ) ^ δ
    rw [mul_div_assoc', ← add_div, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 3)) 3,
      ← Real.rpow_mul hn_pos.le, show δ / 3 * (3 : ℕ) = δ by norm_num]
  have hev3 := hlog_little.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev3
  let C_hi : ℝ := 3 * A_k ^ 2 * 4 ^ (k - 2) + A_k ^ 4 + 1
  refine ⟨c, C_hi, max N₀ (⌈Real.exp 1⌉₊ + k + 3), hc_pos, by dsimp [C_hi]; positivity,
    fun n hn hkn m hm_bound ↦ ?_⟩
  have hlog3_small : (a_log * Real.log (n : ℝ) + 1) ^ 3 / (n : ℝ) ^ δ < 1 :=
    hN₀ n ((le_max_left _ _).trans hn)
  have hn_ge : ⌈Real.exp 1⌉₊ + k + 3 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos δ
  set d := ⌊c * (n : ℝ) ^ δ⌋₊
  -- If `d ≤ 1` (`d + 1 ≤ 2`), EVERY matrix in `spMatFinset` has `HasDualDistanceAtLeast M (d + 1)`!
  -- Because every column in `spMatFinset` has Hamming weight `k ≥ 3 ≥ 1` (hence is nonzero),
  -- so no weight-1 vector can lie in `ker M` (`HasDualDistanceAtLeast M 2`)!
  have hdd_two : ∀ M ∈ spMatFinset F n m k, InformationTheory.HasDualDistanceAtLeast M 2 := by
    intro M hM x hx0 hMx
    by_contra hlt2
    have hwt1 : hammingNorm x ≤ 1 := by omega
    have hwt_pos : 1 ≤ hammingNorm x := by
      by_contra h0; exact hx0 (hammingNorm_eq_zero.mp (by omega))
    have hwt_eq1 : hammingNorm x = 1 := by omega
    obtain ⟨j₀, hj₀_mem⟩ := Finset.card_eq_one.mp hwt_eq1
    have hx_single : ∀ j, j ≠ j₀ → x j = 0 := fun j hj ↦ by
      by_contra hne
      have : j ∈ ({j₀} : Finset (Fin m)) := hj₀_mem ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact hj (Finset.mem_singleton.mp this)
    have hxj₀ : x j₀ ≠ 0 := by
      have : j₀ ∈ Finset.univ.filter (fun j ↦ x j ≠ 0) := hj₀_mem ▸ Finset.mem_singleton_self j₀
      exact (Finset.mem_filter.mp this).2
    have hcol0 : ∀ i : Fin n, M i j₀ = 0 := fun i ↦ by
      have hi := congrFun hMx i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hx_single j hj]) (by simp)] at hi
      exact (mul_eq_zero.mp hi).resolve_right hxj₀
    have hnorm0 : hammingNorm (fun i ↦ M i j₀) = 0 := hammingNorm_eq_zero.mpr (funext hcol0)
    have hnormk : hammingNorm (fun i ↦ M i j₀) = k := (Finset.mem_filter.mp hM).2 j₀
    omega
  rcases le_or_gt d 1 with hd_le1 | hd_gt1
  · have hzero :
        (((randomKSparseMatrixPMF F n m k hkn).toOuterMeasure
          {M | ¬ InformationTheory.HasDualDistanceAtLeast M (d + 1)}).toReal) = 0 := by
      rw [randomKSparseMatrixPMF, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_eq_zero_iff]
      left
      refine Finset.sum_eq_zero fun M _ ↦ ?_
      by_cases hM : M ∈ spMatFinset F n m k
      · have hdd : InformationTheory.HasDualDistanceAtLeast M (d + 1) :=
          (hdd_two M hM).mono (by omega)
        simp [hdd]
      · simp [PMF.uniformOfFinset_apply, hM]
    rw [hzero]
    positivity
  · -- Now `2 ≤ d`! Also if `m = 0`, `HasDualDistanceAtLeast M (d + 1)` is vacuously true!
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hzero :
          (((randomKSparseMatrixPMF F n 0 k hkn).toOuterMeasure
            {M | ¬ InformationTheory.HasDualDistanceAtLeast M (d + 1)}).toReal) = 0 := by
        have hall : ∀ M : Matrix (Fin n) (Fin 0) F,
            InformationTheory.HasDualDistanceAtLeast M (d + 1) :=
          fun M x hx0 _ ↦ absurd (Subsingleton.elim x 0) hx0
        simp [hall]
      rw [hzero]; positivity
    · -- Hypergraph 2-core event decomposition (`2 ≤ s ≤ d`):
      -- If `M ∈ spMatFinset F n m k` fails `HasDualDistanceAtLeast M (d + 1)`, pick `x ∈ ker M \
      -- {0}`
      -- of MINIMUM Hamming weight `s` (`2 ≤ s ≤ d`, `s ≤ m`).
      -- Every row in `⋃_{j ∈ supp x} supp(M.col j)` has degree `≥ 2`, so its size is `≤ (k * s) / 2
      -- ≤ n`!
      have hkd_le_n : (k * d) / 2 ≤ n := by
        have hd_le : (d : ℝ) ≤ c * (n : ℝ) ^ δ := Nat.floor_le (by positivity)
        have hc_inv : c ≤ 1 / (4 * (k : ℝ)) := min_le_left _ _
        have h1 : (k : ℝ) * (d : ℝ) / 2 ≤ (n : ℝ) ^ δ / 8 := by
          calc
            (k : ℝ) * (d : ℝ) / 2 ≤ (k : ℝ) * (c * (n : ℝ) ^ δ) / 2 := by gcongr
            _ ≤ (k : ℝ) * ((1 / (4 * (k : ℝ))) * (n : ℝ) ^ δ) / 2 := by gcongr
            _ = (n : ℝ) ^ δ / 8 := by field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
        have hnd_le_n : (n : ℝ) ^ δ ≤ (n : ℝ) :=
          Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n)) hδ1.le
        have h2 : (((k * d) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * (d : ℝ) / 2 := by
          have hdiv := Nat.mul_div_le (k * d) 2
          have hdivR : (2 : ℝ) * (((k * d) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * (d : ℝ) := by
            exact_mod_cast hdiv
          linarith
        exact_mod_cast (by linarith : (((k * d) / 2 : ℕ) : ℝ) ≤ (n : ℝ))
      let badCore (s : ℕ) : Set (Matrix (Fin n) (Fin m) F) :=
        ⋃ R ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ⋃ W ∈ (Finset.univ : Finset (Fin n)).powersetCard ((k * s) / 2),
            {M : Matrix (Fin n) (Fin m) F |
              ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 → i ∈ W}
      have h2core_cover : ∀ M ∈ spMatFinset F n m k,
          ¬ InformationTheory.HasDualDistanceAtLeast M (d + 1) →
          ∃ s ∈ Finset.Icc 2 (min d m), M ∈ badCore s := by
        intro M hM hnot
        have hex : ∃ s : ℕ, ∃ x : Fin m → F, x ≠ 0 ∧ M *ᵥ x = 0 ∧ hammingNorm x = s ∧ s ≤ d := by
          simp only [InformationTheory.hasDualDistanceAtLeast_iff, not_forall, not_le] at hnot
          obtain ⟨x, hx0, hMx, hlt⟩ := hnot
          exact ⟨hammingNorm x, x, hx0, hMx, rfl, by omega⟩
        classical
        let sMin := Nat.find hex
        obtain ⟨x, hx0, hMx, hxs, hs_le_d⟩ := Nat.find_spec hex
        have hs_ge2 : 2 ≤ sMin := by
          have hge2 := hdd_two M hM x hx0 hMx
          omega
        have hs_le_m : sMin ≤ m := by
          dsimp only [sMin]
          rw [← hxs]
          simpa using hammingNorm_le_card_fintype (x := x)
        let R : Finset (Fin m) := Finset.univ.filter fun j ↦ x j ≠ 0
        have hR_card : R.card = sMin := hxs
        -- Union of column supports over `R`
        let U : Finset (Fin n) := R.biUnion fun j ↦ Finset.univ.filter fun i ↦ M i j ≠ 0
        -- Every `i ∈ U` appears in at least `2` columns of `R`!
        have hdeg2 : 2 * U.card ≤ ∑ j ∈ R, (Finset.univ.filter fun i : Fin n ↦ M i j ≠ 0).card := by
          have hcnt : ∀ i ∈ U,
              2 ≤ (R.filter fun j ↦ i ∈ Finset.univ.filter fun i' ↦ M i' j ≠ 0).card := by
            intro i hiU
            obtain ⟨j₁, hj₁R, hj₁i⟩ := Finset.mem_biUnion.mp hiU
            have hsum0 : ∑ j ∈ R, M i j * x j = 0 := by
              have hi := congrFun hMx i
              simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
              rw [← Finset.sum_subset (Finset.subset_univ R) (fun j _ hj ↦ by
                have hxj : x j = 0 := by
                  by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
                simp [hxj])] at hi
              exact hi
            rw [← Finset.add_sum_erase _ _ hj₁R] at hsum0
            have hterm_ne : M i j₁ * x j₁ ≠ 0 :=
              mul_ne_zero (Finset.mem_filter.mp hj₁i).2 (Finset.mem_filter.mp hj₁R).2
            have herase_ne : ∑ j ∈ R.erase j₁, M i j * x j ≠ 0 :=
              fun hz ↦ hterm_ne (by rw [hz, add_zero] at hsum0; exact hsum0)
            obtain ⟨j₂, hj₂_er, hj₂_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero herase_ne
            have hj₁_in : j₁ ∈ R.filter (fun j ↦ i ∈ Finset.univ.filter fun i' ↦ M i' j ≠ 0) :=
              Finset.mem_filter.mpr ⟨hj₁R, hj₁i⟩
            have hj₂_in : j₂ ∈ R.filter (fun j ↦ i ∈ Finset.univ.filter fun i' ↦ M i' j ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj₂_er,
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, left_ne_zero_of_mul hj₂_ne⟩⟩
            exact Finset.one_lt_card.mpr ⟨j₁, hj₁_in, j₂, hj₂_in,
              (Finset.ne_of_mem_erase hj₂_er).symm⟩
          calc
            2 * U.card = ∑ _i ∈ U, 2 := by simp [Nat.mul_comm]
            _ ≤ ∑ i ∈ U, (R.filter fun j ↦ i ∈ Finset.univ.filter fun i' ↦ M i' j ≠ 0).card :=
                Finset.sum_le_sum hcnt
            _ = ∑ j ∈ R, (Finset.univ.filter fun i : Fin n ↦ M i j ≠ 0).card := by
                -- Double counting `{(i, j) ∈ U × R | M i j ≠ 0}`
                simp only [Finset.card_filter, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j hjR ↦ ?_
                refine Finset.sum_subset (Finset.subset_univ U) fun i _ hiU ↦ ?_
                by_cases hmij : M i j ≠ 0
                · exact absurd (Finset.mem_biUnion.mpr ⟨j, hjR,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmij⟩⟩) hiU
                · simp [hmij]
        have hcol_sum :
            (∑ j ∈ R, (Finset.univ.filter fun i : Fin n ↦ M i j ≠ 0).card) = k * sMin := by
          change (∑ j ∈ R, hammingNorm (fun i ↦ M i j)) = k * sMin
          rw [Finset.sum_congr rfl fun j _ ↦ (Finset.mem_filter.mp hM).2 j,
            Finset.sum_const, hR_card, smul_eq_mul, Nat.mul_comm]
        have hU_le : U.card ≤ (k * sMin) / 2 := by omega
        have hu_le_n : (k * sMin) / 2 ≤ n :=
          (Nat.div_le_div_right (Nat.mul_le_mul_left k hs_le_d)).trans hkd_le_n
        -- Extend `U` to a `Finset (Fin n)` of exact cardinality `(k * sMin) / 2`!
        obtain ⟨W_extra, hW_disj, hW_card⟩ :=
          Finset.exists_subset_card_eq (s := Finset.univ \ U)
            (n := (k * sMin) / 2 - U.card)
            (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
                  Fintype.card_fin]; omega)
        let W := U ∪ W_extra
        have hUW : U ⊆ W := Finset.subset_union_left
        have hW_tot : W.card = (k * sMin) / 2 := by
          rw [Finset.card_union_of_disjoint
            (Finset.disjoint_left.mpr fun i hiU hiE ↦ (Finset.mem_sdiff.mp (hW_disj hiE)).2 hiU),
            hW_card]
          omega
        refine ⟨sMin, Finset.mem_Icc.mpr ⟨hs_ge2, le_min hs_le_d hs_le_m⟩, ?_⟩
        refine Set.mem_iUnion₂.mpr ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR_card⟩,
          Set.mem_iUnion₂.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW_tot⟩, ?_⟩⟩
        intro j hjR i hmij
        exact hUW (Finset.mem_biUnion.mpr ⟨j, hjR, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmij⟩⟩)
      -- Probability of a single `(R, W)` under `randomKSparseMatrixPMF`:
      let P_M := randomKSparseMatrixPMF F n m k hkn
      have hsingle_RW : ∀ (s : ℕ) (R : Finset (Fin m)) (W : Finset (Fin n)),
          R.card = s → W.card = (k * s) / 2 →
          (P_M.toOuterMeasure {M | ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 → i ∈ W}).toReal ≤
            ((((k * s) / 2 : ℕ) : ℝ) / (n : ℝ)) ^ (k * s) := by
        intro s R W hR hW
        set u := (k * s) / 2
        -- Under `randomKSparseMatrixPMF_eq_pi_cols`, the `m` columns are independent uniform on
        -- `spVecFinset`!
        let P_col := PMF.uniformOfFinset (spVecFinset F n k) (spVecFinset_nonempty F hkn)
        let goodCol : Set (Fin n → F) := {v | ∀ i : Fin n, v i ≠ 0 → i ∈ W}
        -- Count vectors in `spVecFinset F n k` supported in `W`: exact bijection with `spVecFinset
        -- F u k`!
        have hcol_prob : (P_col.toOuterMeasure goodCol).toReal =
            (u.choose k : ℝ) / (n.choose k : ℝ) := by
          let eW : W ≃ Fin u := W.equivFinOfCardEq hW
          let subVecEquiv :
              {v // v ∈ spVecFinset F n k ∧ ∀ i : Fin n, v i ≠ 0 → i ∈ W} ≃
                {w // w ∈ spVecFinset F u k} :=
            { toFun := fun ⟨v, hv, hsupp⟩ ↦
                ⟨fun r ↦ v (eW.symm r).1, by
                  rw [spVecFinset, Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hcard_eq :
                      (Finset.univ.filter fun r : Fin u ↦ v (eW.symm r).1 ≠ 0).card =
                        (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card := by
                    refine Finset.card_bij (fun r _ ↦ (eW.symm r).1)
                      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        (Finset.mem_filter.mp hr).2⟩)
                      (fun r₁ _ r₂ _ h ↦ eW.symm.injective (Subtype.ext h))
                      (fun i hi ↦ ?_)
                    have hiW := hsupp i (Finset.mem_filter.mp hi).2
                    exact ⟨eW ⟨i, hiW⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                        simpa using (Finset.mem_filter.mp hi).2⟩,
                      by simp⟩
                  exact hcard_eq.trans (Finset.mem_filter.mp hv).2⟩
              invFun := fun ⟨w, hw⟩ ↦
                ⟨fun i ↦ if hi : i ∈ W then w (eW ⟨i, hi⟩) else 0, by
                  refine ⟨?_, fun i hne ↦ by by_contra hnot; simp [hnot] at hne⟩
                  rw [spVecFinset, Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hcard_eq :
                      (Finset.univ.filter fun i : Fin n ↦
                        (if hi : i ∈ W then w (eW ⟨i, hi⟩) else 0) ≠ 0).card =
                      (Finset.univ.filter fun r : Fin u ↦ w r ≠ 0).card := by
                    refine Finset.card_bij
                      (fun i hi ↦ eW ⟨i, by
                        have hne := (Finset.mem_filter.mp hi).2
                        by_contra hnot; simp [hnot] at hne⟩)
                      (fun i hi ↦ by
                        have hne := (Finset.mem_filter.mp hi).2
                        have hiW : i ∈ W := by by_contra hnot; simp [hnot] at hne
                        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hiW] using hne⟩)
                      (fun i₁ hi₁ i₂ hi₂ h ↦ by
                        have h1 := eW.injective h
                        exact congrArg Subtype.val h1)
                      (fun r hr ↦ ⟨(eW.symm r).1,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                          simpa [(eW.symm r).2] using (Finset.mem_filter.mp hr).2⟩,
                        by simp⟩)
                  exact hcard_eq.trans (Finset.mem_filter.mp hw).2⟩
              left_inv := fun ⟨v, _, hsupp⟩ ↦ by
                apply Subtype.ext; ext i
                by_cases hi : i ∈ W
                · simp [hi]
                · have hvi : v i = 0 := by by_contra hne; exact hi (hsupp i hne)
                  simp [hi, hvi]
              right_inv := fun ⟨w, _⟩ ↦ by apply Subtype.ext; ext r; simp }
          rw [PMF.toOuterMeasure_apply_fintype]
          have hfilt_eq :
              (∑ v : Fin n → F, goodCol.indicator P_col v) =
                ((spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W)).card *
                  ((spVecFinset F n k).card : ℝ≥0∞)⁻¹ := by
            refine (Finset.sum_congr rfl
              (g := fun v ↦ if v ∈ (spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W) then
                ((spVecFinset F n k).card : ℝ≥0∞)⁻¹ else 0) fun v _ ↦ ?_).trans ?_
            · by_cases h1 : v ∈ goodCol <;> by_cases h2 : v ∈ spVecFinset F n k
              · have hmem : v ∈ (spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W) :=
                  Finset.mem_filter.mpr ⟨h2, h1⟩
                rw [Set.indicator_of_mem h1, ite_eq_left hmem]
                simp [P_col, PMF.uniformOfFinset_apply, h2]
              · have hnot : v ∉ (spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W) :=
                  fun hm ↦ h2 (Finset.mem_filter.mp hm).1
                rw [Set.indicator_of_mem h1, ite_eq_right hnot]
                simp [P_col, PMF.uniformOfFinset_apply, h2]
              · have hnot : v ∉ (spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W) :=
                  fun hm ↦ h1 (Finset.mem_filter.mp hm).2
                rw [Set.indicator_of_notMem h1, ite_eq_right hnot]
              · have hnot : v ∉ (spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W) :=
                  fun hm ↦ h2 (Finset.mem_filter.mp hm).1
                rw [Set.indicator_of_notMem h1, ite_eq_right hnot]
            · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
          rw [hfilt_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
            ENNReal.toReal_natCast]
          have hnum :
              ((spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W)).card =
                (spVecFinset F u k).card := by
            have heq_sub :
                ((spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W)).card =
                  Fintype.card {v // v ∈ spVecFinset F n k ∧ ∀ i : Fin n, v i ≠ 0 → i ∈ W} := by
              let eq1 : {v // v ∈ (spVecFinset F n k).filter (fun v ↦ ∀ i, v i ≠ 0 → i ∈ W)} ≃
                  {v // v ∈ spVecFinset F n k ∧ ∀ i : Fin n, v i ≠ 0 → i ∈ W} :=
                { toFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_filter.mp hv⟩
                  invFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_filter.mpr hv⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              exact (Fintype.card_coe _).symm.trans (Fintype.card_congr eq1)
            exact heq_sub.trans ((Fintype.card_congr subVecEquiv).trans (Fintype.card_coe _))
          rw [hnum, card_spVecFinset, card_spVecFinset, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
          have hq1_pos : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) ^ k :=
            pow_pos (Nat.cast_pos.mpr (by have := Fintype.one_lt_card (α := F); omega)) k
          have hnch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
          field_simp [hq1_pos.ne', hnch_pos.ne']
        -- Product over `j ∈ R` (and `1` outside `R`) under `PMF.pi`!
        have hprod_prob :
            (P_M.toOuterMeasure {M | ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 → i ∈ W}).toReal =
              ((P_col.toOuterMeasure goodCol).toReal) ^ s := by
          dsimp only [P_M]
          rw [randomKSparseMatrixPMF_eq_pi_cols, PMF.toOuterMeasure_map_apply,
            PMF.toOuterMeasure_apply_fintype,
            ENNReal.toReal_sum (fun cols _ ↦
              ne_top_of_le_ne_top ENNReal.one_ne_top
                ((Set.indicator_le_self _ _ cols).trans (PMF.coe_le_one _ _)))]
          set goodCols : Set (Fin m → Fin n → F) :=
            (fun cols ↦ Matrix.of fun i j ↦ cols j i) ⁻¹'
              {M | ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 → i ∈ W}
          have heach_col : ∀ cols : Fin m → Fin n → F,
              (goodCols.indicator (Cslib.Probability.PMF.pi fun _ ↦ P_col) cols).toReal =
              ∏ j : Fin m,
                if j ∈ R then (goodCol.indicator P_col (cols j)).toReal
                else (P_col (cols j)).toReal := by
            intro cols
            by_cases hall : ∀ j ∈ R, ∀ i : Fin n, cols j i ≠ 0 → i ∈ W
            · have hmem : cols ∈ goodCols := hall
              rw [Set.indicator_of_mem hmem, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              by_cases hj : j ∈ R
              · rw [ite_eq_left hj, Set.indicator_of_mem (hall j hj)]
              · rw [ite_eq_right hj]
            · have hnot : cols ∉ goodCols := hall
              rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
              push Not at hall
              obtain ⟨j₀, hj₀R, hi, hne, hnotW⟩ := hall
              symm
              refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
              rw [ite_eq_left hj₀R,
                Set.indicator_of_notMem (fun (hg : cols j₀ ∈ goodCol) ↦ hnotW (hg hi hne)),
                ENNReal.toReal_zero]
          rw [Finset.sum_congr rfl fun cols _ ↦ heach_col cols,
            ← Fintype.prod_sum (fun j v ↦
              if j ∈ R then (goodCol.indicator P_col v).toReal else (P_col v).toReal)]
          have hsum_j : ∀ j : Fin m,
              (∑ v : Fin n → F,
                if j ∈ R then (goodCol.indicator P_col v).toReal else (P_col v).toReal) =
              if j ∈ R then (P_col.toOuterMeasure goodCol).toReal else 1 := by
            intro j
            by_cases hj : j ∈ R
            · simp only [hj, ↓reduceIte]
              rw [PMF.toOuterMeasure_apply_fintype,
                ENNReal.toReal_sum (fun v _ ↦
                  ne_top_of_le_ne_top ENNReal.one_ne_top
                    ((Set.indicator_le_self _ _ v).trans (PMF.coe_le_one _ _)))]
            · simp only [hj, ↓reduceIte]
              have h1 := congrArg ENNReal.toReal P_col.tsum_coe
              rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _),
                ENNReal.toReal_one] at h1
          rw [Finset.prod_congr rfl fun j _ ↦ hsum_j j,
            ← Finset.prod_subset (Finset.subset_univ R) (fun j _ hj ↦ by simp [hj]),
            Finset.prod_congr rfl (fun j hj ↦ ite_eq_left hj), Finset.prod_const, hR]
        rw [hprod_prob, hcol_prob, pow_mul]
        have hu_le_n : u ≤ n := by
          have : W ⊆ Finset.univ := Finset.subset_univ W
          have := Finset.card_le_card this
          simpa [hW] using this
        exact pow_le_pow_left₀ (by positivity) (choose_div_choose_le_pow hu_le_n) s
      -- Bound `(P_M.toOuterMeasure (badCore s)).toReal ≤ (A_k * (s / n ^ δ) ^ (k / 2 - 1)) ^ s`!
      have hbadCore_le : ∀ s ∈ Finset.Icc 2 (min d m),
          (P_M.toOuterMeasure (badCore s)).toReal ≤
            (A_k * ((s : ℝ) / (n : ℝ) ^ δ) ^ ((k : ℝ) / 2 - 1)) ^ s := by
        intro s hs
        obtain ⟨hs2, hs_min⟩ := Finset.mem_Icc.mp hs
        have hs_le_d : s ≤ d := hs_min.trans (min_le_left _ _)
        have hs_le_m : s ≤ m := hs_min.trans (min_le_right _ _)
        set u := (k * s) / 2
        have hu_pos : 1 ≤ u := by
          have : 6 ≤ k * s := Nat.mul_le_mul hk hs2
          dsimp [u]; omega
        have hu_le_n : u ≤ n :=
          (Nat.div_le_div_right (Nat.mul_le_mul_left k hs_le_d)).trans hkd_le_n
        let pR := (Finset.univ : Finset (Fin m)).powersetCard s
        let pW := (Finset.univ : Finset (Fin n)).powersetCard u
        have hunion_R := measure_biUnion_finset_le (μ := P_M.toOuterMeasure) pR
          (fun R ↦ ⋃ W ∈ pW, {M : Matrix (Fin n) (Fin m) F | ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 →
            i ∈ W})
        have htoR :
            (P_M.toOuterMeasure (badCore s)).toReal ≤
              (m.choose s : ℝ) * (n.choose u : ℝ) * (((u : ℝ) / (n : ℝ)) ^ (k * s)) := by
          have hle_enn :
              P_M.toOuterMeasure (badCore s) ≤
                ∑ R ∈ pR, ∑ W ∈ pW,
                  P_M.toOuterMeasure {M | ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 → i ∈ W} :=
            hunion_R.trans (Finset.sum_le_sum fun R _ ↦
              measure_biUnion_finset_le (μ := P_M.toOuterMeasure) pW _)
          have hfin_enn :
              (∑ R ∈ pR, ∑ W ∈ pW,
                P_M.toOuterMeasure {M | ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 → i ∈ W}) ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr fun R _ ↦ ENNReal.sum_ne_top.mpr fun W _ ↦
              ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
          have h1 := (ENNReal.toReal_mono hfin_enn hle_enn).trans_eq
            (ENNReal.toReal_sum fun R _ ↦ ENNReal.sum_ne_top.mpr fun W _ ↦
              ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _))
          calc
            (P_M.toOuterMeasure (badCore s)).toReal
                ≤ ∑ R ∈ pR, (∑ W ∈ pW,
                    P_M.toOuterMeasure {M | ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 → i ∈ W}).toReal := h1
            _ = ∑ R ∈ pR, ∑ W ∈ pW,
                  (P_M.toOuterMeasure {M | ∀ j ∈ R, ∀ i : Fin n, M i j ≠ 0 → i ∈ W}).toReal := by
                refine Finset.sum_congr rfl fun R _ ↦ ENNReal.toReal_sum fun W _ ↦
                  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
            _ ≤ ∑ _R ∈ pR, ∑ _W ∈ pW, (((u : ℝ) / (n : ℝ)) ^ (k * s)) :=
                Finset.sum_le_sum fun R hR ↦ Finset.sum_le_sum fun W hW ↦
                  hsingle_RW s R W (Finset.mem_powersetCard.mp hR).2
                    (Finset.mem_powersetCard.mp hW).2
            _ = (m.choose s : ℝ) * (n.choose u : ℝ) * (((u : ℝ) / (n : ℝ)) ^ (k * s)) := by
                simp [pR, pW, Finset.card_powersetCard, mul_assoc]
        -- Apply `(m.choose s) ≤ (e * m / s) ^ s` and `(n.choose u) ≤ (e * n / u) ^ u`!
        obtain ⟨-, hm_ch⟩ := binomial_approx_bounds (by omega : 1 ≤ s) hs_le_m
        obtain ⟨-, hn_ch⟩ := binomial_approx_bounds hu_pos hu_le_n
        have hu_le_half : (u : ℝ) ≤ (k : ℝ) * (s : ℝ) / 2 := by
          have hdiv := Nat.mul_div_le (k * s) 2
          have hdivR : (2 : ℝ) * (u : ℝ) ≤ (k : ℝ) * (s : ℝ) := by exact_mod_cast hdiv
          linarith
        have hks_half_le_n : (k : ℝ) * (s : ℝ) / 2 ≤ (n : ℝ) := by
          have hd_le : (s : ℝ) ≤ c * (n : ℝ) ^ δ :=
            (Nat.cast_le.mpr hs_le_d).trans (Nat.floor_le (by positivity))
          have hc_inv : c ≤ 1 / (4 * (k : ℝ)) := min_le_left _ _
          have hnd_le_n : (n : ℝ) ^ δ ≤ (n : ℝ) :=
            Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n)) hδ1.le
          have : (k : ℝ) * (s : ℝ) / 2 ≤ (k : ℝ) * ((1 / (4 * (k : ℝ))) * (n : ℝ) ^ δ) / 2 := by
            have hs_bound : (s : ℝ) ≤ (1 / (4 * (k : ℝ))) * (n : ℝ) ^ δ :=
              hd_le.trans (mul_le_mul_of_nonneg_right hc_inv hnd_pos.le)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs_bound (Nat.cast_nonneg k)) (by norm_num)
          have hsimp : (k : ℝ) * ((1 / (4 * (k : ℝ))) * (n : ℝ) ^ δ) / 2 = (n : ℝ) ^ δ / 8 := by
            field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
          linarith
        have hu_div_le1 : (u : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by exact_mod_cast hu_le_n)
        have hu_posR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
        -- `(e * n / u) ^ u * (u / n) ^ (k * s) = e ^ u * (u / n) ^ (k * s - u) ≤ (e ^ (k / 2) * (k
        -- * s / (2 * n)) ^ (k / 2)) ^ s`!
        have hcore_factor :
            (Real.exp 1 * (n : ℝ) / (u : ℝ)) ^ u * ((u : ℝ) / (n : ℝ)) ^ (k * s) ≤
              (Real.exp ((k : ℝ) / 2) *
                (((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) / 2))) ^ s := by
          have hsub_u : u ≤ k * s := by dsimp [u]; omega
          have h1 :
              (Real.exp 1 * (n : ℝ) / (u : ℝ)) ^ u * ((u : ℝ) / (n : ℝ)) ^ (k * s) =
                (Real.exp 1) ^ u * ((u : ℝ) / (n : ℝ)) ^ (k * s - u) := by
            have hksu : k * s = u + (k * s - u) := (Nat.add_sub_of_le hsub_u).symm
            conv_lhs => rw [hksu, pow_add]
            rw [mul_div_assoc, mul_pow, ← mul_assoc, mul_assoc ((Real.exp 1) ^ u)]
            congr 1
            rw [← mul_pow, div_mul_div_cancel₀ hu_posR.ne', div_self hn_pos.ne', one_pow, mul_one]
          rw [h1]
          have hexp_u : (Real.exp 1) ^ u ≤ (Real.exp ((k : ℝ) / 2)) ^ s := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one]
            exact Real.exp_le_exp.mpr (by linarith)
          have hksu_ge : (k : ℝ) * (s : ℝ) / 2 ≤ ((k * s - u : ℕ) : ℝ) := by
            rw [Nat.cast_sub hsub_u, Nat.cast_mul]
            linarith
          have hrpow_u :
              ((u : ℝ) / (n : ℝ)) ^ (k * s - u) ≤
                (((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) / 2)) ^ s := by
            rw [← Real.rpow_natCast ((u : ℝ) / (n : ℝ)) (k * s - u)]
            have hr1 :
                ((u : ℝ) / (n : ℝ)) ^ ((k * s - u : ℕ) : ℝ) ≤
                  ((u : ℝ) / (n : ℝ)) ^ ((k : ℝ) * (s : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_ge (div_pos hu_posR hn_pos) hu_div_le1 hksu_ge
            have hr2 :
                ((u : ℝ) / (n : ℝ)) ^ ((k : ℝ) * (s : ℝ) / 2) ≤
                  ((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) * (s : ℝ) / 2) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
              rw [show (k : ℝ) * (s : ℝ) / (2 * (n : ℝ)) =
                ((k : ℝ) * (s : ℝ) / 2) / (n : ℝ) by ring]
              exact div_le_div_of_nonneg_right hu_le_half hn_pos.le
            have hr3 :
                ((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) * (s : ℝ) / 2) =
                  (((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) / 2)) ^ s := by
              rw [← Real.rpow_natCast _ s, ← Real.rpow_mul (by positivity)]
              congr 1; ring
            exact (hr1.trans hr2).trans_eq hr3
          rw [mul_pow]
          exact mul_le_mul hexp_u hrpow_u (by positivity) (by positivity)
        -- Combine with `(e * m / s) ^ s` and `m ≤ C_m * n ^ (1 + (k / 2 - 1)(1 - δ))`!
        have hs_posR : (0 : ℝ) < (s : ℝ) := by positivity
        have hbase_le :
            (Real.exp 1 * (m : ℝ) / (s : ℝ)) *
              (Real.exp ((k : ℝ) / 2) * (((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) / 2))) ≤
            A_k * ((s : ℝ) / (n : ℝ) ^ δ) ^ ((k : ℝ) / 2 - 1) := by
          have hm1 :
              (Real.exp 1 * (m : ℝ) / (s : ℝ)) ≤
                Real.exp 1 * C_m * (n : ℝ) ^ (1 + ((k : ℝ) / 2 - 1) * (1 - δ)) / (s : ℝ) :=
            div_le_div_of_nonneg_right
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm_bound (Real.exp_pos 1).le)
              hs_posR.le
          refine (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans_eq ?_
          -- Exact power-of-`n`, power-of-`s`, and constant identity!
          have hexp_add : Real.exp 1 * Real.exp ((k : ℝ) / 2) = Real.exp (1 + (k : ℝ) / 2) :=
            (Real.exp_add 1 ((k : ℝ) / 2)).symm
          have hsplit_ks :
              ((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) / 2) =
                ((k : ℝ) / 2) ^ ((k : ℝ) / 2) * (s : ℝ) ^ ((k : ℝ) / 2) *
                  (n : ℝ) ^ (-((k : ℝ) / 2)) := by
            rw [show (k : ℝ) * (s : ℝ) / (2 * (n : ℝ)) =
                  ((k : ℝ) / 2) * ((s : ℝ) * (n : ℝ)⁻¹) by ring,
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hs_posR.le (inv_nonneg.mpr hn_pos.le),
              Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, ← mul_assoc]
          have hs_comb :
              (s : ℝ)⁻¹ * (s : ℝ) ^ ((k : ℝ) / 2) = (s : ℝ) ^ ((k : ℝ) / 2 - 1) := by
            rw [← Real.rpow_neg_one (s : ℝ), ← Real.rpow_add hs_posR]
            congr 1; ring
          have hn_comb :
              (n : ℝ) ^ (1 + ((k : ℝ) / 2 - 1) * (1 - δ)) * (n : ℝ) ^ (-((k : ℝ) / 2)) =
                ((n : ℝ) ^ δ) ^ (-(((k : ℝ) / 2 - 1))) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_mul hn_pos.le]
            congr 1; ring
          have hsn_div :
              (s : ℝ) ^ ((k : ℝ) / 2 - 1) * ((n : ℝ) ^ δ) ^ (-(((k : ℝ) / 2 - 1))) =
                ((s : ℝ) / (n : ℝ) ^ δ) ^ ((k : ℝ) / 2 - 1) := by
            rw [Real.rpow_neg hnd_pos.le, ← Real.inv_rpow hnd_pos.le,
              ← Real.mul_rpow hs_posR.le (inv_nonneg.mpr hnd_pos.le), ← div_eq_mul_inv]
          rw [hsplit_ks]
          calc
            (Real.exp 1 * C_m * (n : ℝ) ^ (1 + ((k : ℝ) / 2 - 1) * (1 - δ)) / (s : ℝ)) *
                (Real.exp ((k : ℝ) / 2) *
                  (((k : ℝ) / 2) ^ ((k : ℝ) / 2) * (s : ℝ) ^ ((k : ℝ) / 2) *
                    (n : ℝ) ^ (-((k : ℝ) / 2))))
                = (Real.exp 1 * Real.exp ((k : ℝ) / 2)) * ((k : ℝ) / 2) ^ ((k : ℝ) / 2) * C_m *
                    ((s : ℝ)⁻¹ * (s : ℝ) ^ ((k : ℝ) / 2)) *
                    ((n : ℝ) ^ (1 + ((k : ℝ) / 2 - 1) * (1 - δ)) * (n : ℝ) ^ (-((k : ℝ) / 2))) := by
                  rw [div_eq_mul_inv]; ring
            _ = A_k * ((s : ℝ) / (n : ℝ) ^ δ) ^ ((k : ℝ) / 2 - 1) := by
                  rw [hexp_add, hs_comb, hn_comb, mul_assoc A_k, hsn_div]
        calc
          (P_M.toOuterMeasure (badCore s)).toReal
              ≤ (m.choose s : ℝ) * ((n.choose u : ℝ) * (((u : ℝ) / (n : ℝ)) ^ (k * s))) := by
                linarith [htoR]
          _ ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
                ((Real.exp ((k : ℝ) / 2) *
                  (((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) / 2))) ^ s) :=
              mul_le_mul hm_ch ((mul_le_mul_of_nonneg_right hn_ch (by positivity)).trans
                hcore_factor) (by positivity) (by positivity)
          _ = ((Real.exp 1 * (m : ℝ) / (s : ℝ)) *
                (Real.exp ((k : ℝ) / 2) *
                  (((k : ℝ) * (s : ℝ) / (2 * (n : ℝ))) ^ ((k : ℝ) / 2)))) ^ s :=
              (mul_pow _ _ s).symm
          _ ≤ (A_k * ((s : ℝ) / (n : ℝ) ^ δ) ^ ((k : ℝ) / 2 - 1)) ^ s :=
              pow_le_pow_left₀ (by positivity) hbase_le s
      -- Sum `hbadCore_le` over `s ∈ Icc 2 (min d m)` via the 3-range split!
      have htot_union :
          (P_M.toOuterMeasure {M | ¬ InformationTheory.HasDualDistanceAtLeast M (d + 1)}).toReal ≤
            ∑ s ∈ Finset.Icc 2 (min d m),
              (A_k * ((s : ℝ) / (n : ℝ) ^ δ) ^ ((k : ℝ) / 2 - 1)) ^ s := by
        -- Restrict to `spMatFinset` support of `P_M`
        have hsupp_eq :
            P_M.toOuterMeasure {M | ¬ InformationTheory.HasDualDistanceAtLeast M (d + 1)} ≤
              P_M.toOuterMeasure (⋃ s ∈ Finset.Icc 2 (min d m), badCore s) := by
          rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
          refine Finset.sum_le_sum fun M _ ↦ ?_
          by_cases hM : M ∈ spMatFinset F n m k
          · by_cases hnot : ¬ InformationTheory.HasDualDistanceAtLeast M (d + 1)
            · obtain ⟨s, hsI, hsB⟩ := h2core_cover M hM hnot
              have hcov : M ∈ ⋃ s ∈ Finset.Icc 2 (min d m), badCore s :=
                Set.mem_iUnion₂.mpr ⟨s, hsI, hsB⟩
              rw [Set.indicator_of_mem hnot, Set.indicator_of_mem hcov]
            · rw [Set.indicator_of_notMem hnot]
              exact zero_le
          · have hz : P_M M = 0 := by
              simp [P_M, randomKSparseMatrixPMF, PMF.uniformOfFinset_apply, hM]
            refine (Set.indicator_le_self _ _ M).trans ?_
            rw [hz]
            exact zero_le
        have hun := hsupp_eq.trans
          (measure_biUnion_finset_le (μ := P_M.toOuterMeasure) (Finset.Icc 2 (min d m)) badCore)
        have hfin : (∑ s ∈ Finset.Icc 2 (min d m), P_M.toOuterMeasure (badCore s)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ ↦
            ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
        exact (ENNReal.toReal_mono hfin hun).trans
          ((ENNReal.toReal_sum fun _ _ ↦
            ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)).trans_le
              (Finset.sum_le_sum hbadCore_le))
      -- Bound each term `T(s) := (A_k * (s / n ^ δ) ^ (k / 2 - 1)) ^ s` in the 3 ranges:
      set B_fn := fun s : ℕ ↦ A_k * ((s : ℝ) / (n : ℝ) ^ δ) ^ ((k : ℝ) / 2 - 1)
      have hB_half : ∀ s ≤ d, B_fn s ≤ 1 / 2 := by
        intro s hs
        dsimp [B_fn]
        have hs_le : (s : ℝ) / (n : ℝ) ^ δ ≤ c := by
          rw [div_le_iff₀ hnd_pos]
          exact (Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity))
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hs_le hk_half_pos.le) hAk_pos.le).trans hAk_c_half
      let S_log : ℕ := ⌈a_log * Real.log (n : ℝ)⌉₊
      -- Partition `Icc 2 (min d m)` into `s ≤ 4`, `5 ≤ s ≤ S_log`, and `s > S_log`!
      let I_all := Finset.Icc 2 (min d m)
      let I1 := I_all.filter fun s ↦ s ≤ 4
      let I2 := I_all.filter fun s ↦ 5 ≤ s ∧ s ≤ S_log
      let I3 := I_all.filter fun s ↦ S_log < s
      have hsplit_sum :
          (∑ s ∈ I_all, (B_fn s) ^ s) ≤
            (∑ s ∈ I1, (B_fn s) ^ s) + (∑ s ∈ I2, (B_fn s) ^ s) + (∑ s ∈ I3, (B_fn s) ^ s) := by
        have hcov : I_all ⊆ I1 ∪ (I2 ∪ I3) := by
          intro s hs
          simp only [Finset.mem_union, Finset.mem_filter, I1, I2, I3]
          by_cases h4 : s ≤ 4
          · exact Or.inl ⟨hs, h4⟩
          · right
            by_cases hS : s ≤ S_log
            · exact Or.inl ⟨hs, by omega, hS⟩
            · exact Or.inr ⟨hs, by omega⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov
          fun s _ _ ↦ by dsimp [B_fn]; positivity).trans ?_
        have hdisj1 : Disjoint I1 (I2 ∪ I3) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs23
          simp only [Finset.mem_filter, Finset.mem_union, I1, I2, I3] at hs1 hs23
          rcases hs23 with ⟨_, h5, _⟩ | ⟨_, hgt⟩
          · omega
          · have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
              have hexp1 : Real.exp 1 ≤ (n : ℝ) :=
                (Nat.le_ceil (Real.exp 1)).trans
                  (by exact_mod_cast (by omega : ⌈Real.exp 1⌉₊ ≤ n))
              simpa using Real.log_le_log (Real.exp_pos 1) hexp1
            have halog_gt4 : 4 < a_log := by
              have hlog2_le1 : Real.log 2 ≤ 1 := by
                simpa using Real.log_le_log zero_lt_two
                  (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
              dsimp [a_log]
              rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
              linarith
            have : 4 < (S_log : ℝ) := lt_of_lt_of_le (by nlinarith) (Nat.le_ceil _)
            have : 4 < S_log := by exact_mod_cast this
            omega
        have hdisj2 : Disjoint I2 I3 := by
          rw [Finset.disjoint_left]
          intro s hs2 hs3
          simp only [Finset.mem_filter, I2, I3] at hs2 hs3
          omega
        rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, add_assoc]
      -- Bound `I1` (`2 ≤ s ≤ 4`, at most 3 elements `{2, 3, 4}`):
      have hI1 : (∑ s ∈ I1, (B_fn s) ^ s) ≤
          3 * A_k ^ 2 * 4 ^ (k - 2) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
        have hterm1 : ∀ s ∈ I1,
            (B_fn s) ^ s ≤ A_k ^ 2 * (4 ^ (k - 2) : ℝ) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
          intro s hs1
          obtain ⟨hs_all, hs4⟩ := Finset.mem_filter.mp hs1
          obtain ⟨hs2, hs_min⟩ := Finset.mem_Icc.mp hs_all
          have hB1 : B_fn s ≤ 1 := (hB_half s (hs_min.trans (min_le_left _ _))).trans (by norm_num)
          have hpow2 : (B_fn s) ^ s ≤ (B_fn s) ^ 2 :=
            pow_le_pow_of_le_one (by dsimp [B_fn]; positivity) hB1 hs2
          have hB2_eq : (B_fn s) ^ 2 = A_k ^ 2 * ((s : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
            dsimp [B_fn]
            rw [mul_pow, ← Real.rpow_natCast (((s : ℝ) / (n : ℝ) ^ δ) ^ _) 2,
              ← Real.rpow_mul (by positivity),
              show ((k : ℝ) / 2 - 1) * (2 : ℕ) = ((k - 2 : ℕ) : ℝ) by
                rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring,
              Real.rpow_natCast]
          rw [hB2_eq] at hpow2
          refine hpow2.trans ?_
          have hs_le_4k : (s : ℝ) ≤ 4 * (k : ℝ) := by
            have hs4R : (s : ℝ) ≤ 4 := by exact_mod_cast hs4
            linarith
          have hpow_le :
              ((s : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) ≤
                (4 : ℝ) ^ (k - 2) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
            rw [← mul_pow, ← mul_div_assoc]
            exact pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right hs_le_4k hnd_pos.le) _
          calc
            A_k ^ 2 * ((s : ℝ) / (n : ℝ) ^ δ) ^ (k - 2)
                ≤ A_k ^ 2 * ((4 : ℝ) ^ (k - 2) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2)) :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = A_k ^ 2 * (4 ^ (k - 2) : ℝ) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by ring
        have hcard1 : I1.card ≤ 3 := by
          have hsub : I1 ⊆ {2, 3, 4} := by
            intro s hs
            obtain ⟨hs_all, hs4⟩ := Finset.mem_filter.mp hs
            obtain ⟨hs2, _⟩ := Finset.mem_Icc.mp hs_all
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          exact (Finset.card_le_card hsub).trans (by decide)
        calc
          (∑ s ∈ I1, (B_fn s) ^ s)
              ≤ ∑ _s ∈ I1, (A_k ^ 2 * (4 ^ (k - 2) : ℝ) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2)) :=
                Finset.sum_le_sum hterm1
          _ = (I1.card : ℝ) * (A_k ^ 2 * (4 ^ (k - 2) : ℝ) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k -
            2)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (A_k ^ 2 * (4 ^ (k - 2) : ℝ) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (by positivity)
          _ = 3 * A_k ^ 2 * 4 ^ (k - 2) * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by ring
      -- Bound `I2` (`5 ≤ s ≤ S_log`): `(B_fn s) ^ s ≤ (B_fn s) ^ 4 = A_k ^ 4 * (s / n ^ δ) ^ (2 *
      -- (k - 2))`!
      have hI2 : (∑ s ∈ I2, (B_fn s) ^ s) ≤
          A_k ^ 4 * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
        have hS_le : (S_log : ℝ) ≤ a_log * Real.log (n : ℝ) + 1 := by
          dsimp [S_log]
          linarith [Nat.ceil_lt_add_one (mul_nonneg halog_pos.le
            (Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n))))]
        have hS_ge1 : (1 : ℝ) ≤ (S_log : ℝ) := by
          have hlog1 : 1 ≤ Real.log (n : ℝ) := by
            have hexp1 : Real.exp 1 ≤ (n : ℝ) :=
              (Nat.le_ceil (Real.exp 1)).trans
                (by exact_mod_cast (by omega : ⌈Real.exp 1⌉₊ ≤ n))
            simpa using Real.log_le_log (Real.exp_pos 1) hexp1
          have halog1 : 1 ≤ a_log := by
            have hlog2_le1 : Real.log 2 ≤ 1 := by
              simpa using Real.log_le_log zero_lt_two
                (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
            dsimp [a_log]
            rw [one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
            linarith
          have h1 : (1 : ℝ) ≤ a_log * Real.log (n : ℝ) := by nlinarith
          exact h1.trans (Nat.le_ceil _)
        have hS3_le1 : (S_log : ℝ) ^ 3 / (n : ℝ) ^ δ ≤ 1 := by
          have h1 : (S_log : ℝ) ^ 3 / (n : ℝ) ^ δ ≤
              (a_log * Real.log (n : ℝ) + 1) ^ 3 / (n : ℝ) ^ δ :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS_le 3) hnd_pos.le
          exact h1.trans hlog3_small.le
        have hterm2 : ∀ s ∈ I2,
            (B_fn s) ^ s ≤ A_k ^ 4 * ((S_log : ℝ) ^ 2 / (n : ℝ) ^ δ) ^ (k - 2) *
              ((1 : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
          intro s hs2_mem
          obtain ⟨hs_all, hs5, hsS⟩ := Finset.mem_filter.mp hs2_mem
          obtain ⟨_, hs_min⟩ := Finset.mem_Icc.mp hs_all
          have hB1 : B_fn s ≤ 1 := (hB_half s (hs_min.trans (min_le_left _ _))).trans (by norm_num)
          have hpow4 : (B_fn s) ^ s ≤ (B_fn s) ^ 4 :=
            pow_le_pow_of_le_one (by dsimp [B_fn]; positivity) hB1 (by omega)
          have hB4_eq : (B_fn s) ^ 4 =
              A_k ^ 4 * (((s : ℝ) / (n : ℝ) ^ δ) ^ 2) ^ (k - 2) := by
            dsimp [B_fn]
            rw [mul_pow,
              ← Real.rpow_natCast (((s : ℝ) / (n : ℝ) ^ δ) ^ _) 4,
              ← Real.rpow_mul (by positivity),
              show ((k : ℝ) / 2 - 1) * (4 : ℕ) = ((2 * (k - 2) : ℕ) : ℝ) by
                push_cast [Nat.cast_sub (by omega : 2 ≤ k)]; ring,
              Real.rpow_natCast, pow_mul]
          rw [hB4_eq] at hpow4
          refine hpow4.trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ (k - 2)
          rw [div_pow, div_mul_div_comm, mul_one, ← sq]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsS) 2) (by positivity)
        have hcard2 : (I2.card : ℝ) ≤ (S_log : ℝ) := by
          have hsub : I2 ⊆ Finset.range (S_log + 1) := by
            intro s hs
            have hsS := (Finset.mem_filter.mp hs).2.2
            exact Finset.mem_range.mpr (by omega)
          have h5 : 0 ∉ I2 := by simp [I2]
          have hssub : I2 ⊆ (Finset.range (S_log + 1)).erase 0 := by
            intro s hs
            have hne0 : s ≠ 0 := by
              have := (Finset.mem_filter.mp hs).2.1
              omega
            exact Finset.mem_erase.mpr ⟨hne0, hsub hs⟩
          have hc := Finset.card_le_card hssub
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hc
          exact_mod_cast (by omega : I2.card ≤ S_log)
        have hprod_S :
            (S_log : ℝ) * ((S_log : ℝ) ^ 2 / (n : ℝ) ^ δ) ^ (k - 2) ≤ 1 := by
          have h1 : (S_log : ℝ) ≤ (S_log : ℝ) ^ (k - 2) :=
            le_self_pow₀ hS_ge1 (by omega)
          calc
            (S_log : ℝ) * ((S_log : ℝ) ^ 2 / (n : ℝ) ^ δ) ^ (k - 2)
                ≤ (S_log : ℝ) ^ (k - 2) * ((S_log : ℝ) ^ 2 / (n : ℝ) ^ δ) ^ (k - 2) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ((S_log : ℝ) ^ 3 / (n : ℝ) ^ δ) ^ (k - 2) := by
                  rw [← mul_pow]; congr 1; ring
            _ ≤ 1 := pow_le_one₀ (by positivity) hS3_le1
        have h1_le_k : ((1 : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) ≤ ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (by linarith) hnd_pos.le) _
        calc
          (∑ s ∈ I2, (B_fn s) ^ s)
              ≤ ∑ _s ∈ I2, (A_k ^ 4 * ((S_log : ℝ) ^ 2 / (n : ℝ) ^ δ) ^ (k - 2) *
                  ((1 : ℝ) / (n : ℝ) ^ δ) ^ (k - 2)) := Finset.sum_le_sum hterm2
          _ = (I2.card : ℝ) * (A_k ^ 4 * ((S_log : ℝ) ^ 2 / (n : ℝ) ^ δ) ^ (k - 2) *
                ((1 : ℝ) / (n : ℝ) ^ δ) ^ (k - 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (S_log : ℝ) * (A_k ^ 4 * ((S_log : ℝ) ^ 2 / (n : ℝ) ^ δ) ^ (k - 2) *
                ((1 : ℝ) / (n : ℝ) ^ δ) ^ (k - 2)) :=
              mul_le_mul_of_nonneg_right hcard2 (by positivity)
          _ = A_k ^ 4 * ((S_log : ℝ) * ((S_log : ℝ) ^ 2 / (n : ℝ) ^ δ) ^ (k - 2)) *
                ((1 : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by ring
          _ ≤ A_k ^ 4 * 1 * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hprod_S (by positivity)) h1_le_k
                (by positivity) (by positivity)
          _ = A_k ^ 4 * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by ring
      -- Bound `I3` (`S_log < s ≤ min d m`): `(B_fn s) ^ s ≤ (1 / 2) ^ S_log ≤ n ^ (-(k + 2))`!
      have hI3 : (∑ s ∈ I3, (B_fn s) ^ s) ≤ ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
        have hhalf_S : (1 / 2 : ℝ) ^ S_log ≤ (n : ℝ) ^ (-((k : ℝ) + 2)) := by
          rw [show (1 / 2 : ℝ) ^ S_log = Real.exp (-(S_log : ℝ) * Real.log 2) by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) S_log,
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              one_div, Real.log_inv]
            congr 1; ring,
            Real.rpow_def_of_pos hn_pos]
          apply Real.exp_le_exp.mpr
          have hge : a_log * Real.log (n : ℝ) ≤ (S_log : ℝ) := Nat.le_ceil _
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          have hmul := mul_le_mul_of_nonneg_right hge hlog2_pos.le
          dsimp [a_log] at hmul
          rw [mul_right_comm, div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
          rw [show Real.log (n : ℝ) * -((k : ℝ) + 2) = -(((k : ℝ) + 2) * Real.log (n : ℝ)) by ring]
          linarith
        have hterm3 : ∀ s ∈ I3, (B_fn s) ^ s ≤ (n : ℝ) ^ (-((k : ℝ) + 2)) := by
          intro s hs3
          obtain ⟨hs_all, hgt⟩ := Finset.mem_filter.mp hs3
          have hs_d := (Finset.mem_Icc.mp hs_all).2.trans (min_le_left _ _)
          calc
            (B_fn s) ^ s ≤ (1 / 2 : ℝ) ^ s :=
              pow_le_pow_left₀ (by dsimp [B_fn]; positivity) (hB_half s hs_d) s
            _ ≤ (1 / 2 : ℝ) ^ S_log :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt.le
            _ ≤ (n : ℝ) ^ (-((k : ℝ) + 2)) := hhalf_S
        have hcard3 : (I3.card : ℝ) ≤ (n : ℝ) := by
          have hd_le_n : d ≤ n := by
            have := hkd_le_n
            have : 3 * d ≤ k * d := Nat.mul_le_mul_right d hk
            omega
          have hsub : I3 ⊆ Finset.Icc 1 d := by
            intro s hs
            obtain ⟨hs_all, _⟩ := Finset.mem_filter.mp hs
            obtain ⟨hs2, hs_min⟩ := Finset.mem_Icc.mp hs_all
            exact Finset.mem_Icc.mpr ⟨by omega, hs_min.trans (min_le_left _ _)⟩
          have hc : I3.card ≤ d := by
            have := Finset.card_le_card hsub
            rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
          exact_mod_cast hc.trans hd_le_n
        calc
          (∑ s ∈ I3, (B_fn s) ^ s)
              ≤ (I3.card : ℝ) * (n : ℝ) ^ (-((k : ℝ) + 2)) := by
                refine (Finset.sum_le_sum hterm3).trans_eq ?_
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (n : ℝ) ^ (-((k : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_right hcard3 (by positivity)
          _ = (n : ℝ) ^ (-((k : ℝ) + 1)) := by
              rw [show (n : ℝ) * (n : ℝ) ^ (-((k : ℝ) + 2)) =
                (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((k : ℝ) + 2)) by rw [Real.rpow_one],
                ← Real.rpow_add hn_pos]
              congr 1; ring
          _ ≤ (n : ℝ) ^ (-δ * ((k - 2 : ℕ) : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ n)) ?_
              rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
              nlinarith
          _ = (1 / (n : ℝ) ^ δ) ^ (k - 2) := by
              rw [one_div, ← Real.rpow_natCast _ (k - 2), Real.inv_rpow hnd_pos.le,
                ← Real.rpow_mul hn_pos.le, neg_mul, Real.rpow_neg hn_pos.le]
          _ ≤ ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) :=
              pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (by linarith) hnd_pos.le) _
      calc
        (P_M.toOuterMeasure {M | ¬ InformationTheory.HasDualDistanceAtLeast M (d + 1)}).toReal
            ≤ (∑ s ∈ I1, (B_fn s) ^ s) + (∑ s ∈ I2, (B_fn s) ^ s) + (∑ s ∈ I3, (B_fn s) ^ s) :=
              htot_union.trans hsplit_sum
        _ ≤ C_hi * ((k : ℝ) / (n : ℝ) ^ δ) ^ (k - 2) := by
            dsimp [C_hi]
            linarith [hI1, hI2, hI3]

end Papers.arxiv_2402_03633

end
