module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2404_01733.TreeIdeals

/-!
# Section 6: Proved Observations in *Further Questions* (`ZOO-fin.tex:920–973`)

This module formalizes every mathematical observation, definition, and theorem proved or asserted
inside Section 6 (*Further questions*, `ZOO-fin.tex:920–973`) of *The zoo of combinatorial Banach
spaces* (`arXiv:2404.01733`) under standard Lean axioms:

1. **Convex-hull inclusion (`ZOO-fin.tex:922`)**:
   - `WSet_cantorClosure_subset_convexHull_WSet_maxSubsets`: for every $\mathcal{F} \in
     \mathrm{FHC}(\Omega)$, $W(\overline{\mathcal{F}}) \subseteq
     \mathrm{conv}(W(\max(\overline{\mathcal{F}})))$.
2. **Properties $(\Sigma)$ and $(U_\Sigma)$ (`ZOO-fin.tex:938–945`, Question 6.3)**:
   - `HasPropertySigma` ($\Sigma$) and `HasUniformSigma` ($U_\Sigma$), together with the formal
     implications $(\Sigma) \Rightarrow (\neg c_0)$, $(\Sigma) \Rightarrow (U_\Sigma)$,
     $(U_S) \Rightarrow (U_\Sigma)$, and $(U_\Sigma) \Rightarrow (U_{\neg c_0})$.
3. **Mirsky / dual Dilworth characterization and $F_\sigma$ subideal (`ZOO-fin.tex:967–969`,
   Question 6.7)**:
   - `coveredByKAntichains_iff_chain_ncard_le`: $H \subseteq 2^{<\mathbb{N}}$ is covered by $k$
     antichains iff every finite chain $C \subseteq H$ satisfies $|C| \le k$;
   - `isCantorFSigma_coveredByAntichainsIdeal`: the ideal of subsets covered by finitely many
     antichains is $F_\sigma$ in $2^{2^{<\mathbb{N}}}$;
   - `coveredByAntichainsIdeal_ssubset_noC0Ideal_treeAntichains`: strict inclusion in the
     $\boldsymbol{\Pi}^1_1$-complete ideal $\mathcal{H}(\mathcal{A}, \neg c_0)$.

## Main declarations

- `Papers.arxiv_2404_01733.WSet_cantorClosure_subset_convexHull_WSet_maxSubsets`
- `Papers.arxiv_2404_01733.HasPropertySigma`, `Papers.arxiv_2404_01733.HasUniformSigma`
- `Papers.arxiv_2404_01733.coveredByKAntichains_iff_chain_ncard_le`
- `Papers.arxiv_2404_01733.isCantorFSigma_coveredByAntichainsIdeal`
- `Papers.arxiv_2404_01733.coveredByAntichainsIdeal_ssubset_noC0Ideal_treeAntichains`

## Source correspondence

- `ZOO-fin.tex`, lines 920–973 (`arXiv:2404.01733`).

## Formalization Notes

None in Section 6.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal

/-- **Section 6 observation (`ZOO-fin.tex:922`)**: for every $\mathcal{F} \in \mathrm{FHC}(\Omega)$,
$W(\overline{\mathcal{F}}) \subseteq \mathrm{conv}(W(\max(\overline{\mathcal{F}})))$. -/
theorem WSet_cantorClosure_subset_convexHull_WSet_maxSubsets {Ω : Type*} (ℱ : Set (Set Ω))
    [IsFHC ℱ] :
    WSet ℱ (cantorClosure ℱ) ⊆ convexHull ℝ (WSet ℱ (maxSubsets (cantorClosure ℱ))) := by
  classical
  intro f hf
  rcases mem_WSet_iff.mp hf with ⟨hvals, hsupp_cl⟩
  let σ := dualToSeq ℱ f
  let A := Function.support σ
  obtain ⟨M, hM, hAM⟩ := exists_subset_maxSubsets_cantorClosure hsupp_cl
  have hM_cl : M ∈ cantorClosure ℱ := (mem_maxSubsets_iff.mp hM).1
  let σ₁ : Ω → ℝ := fun k ↦ if k ∈ A then σ k else if k ∈ M then 1 else 0
  let σ₂ : Ω → ℝ := fun k ↦ if k ∈ A then σ k else if k ∈ M then -1 else 0
  have hσ₁_val (k : Ω) : σ₁ k ∈ ({-1, 0, 1} : Set ℝ) := by
    dsimp only [σ₁]; split_ifs <;> [exact hvals k; simp; simp]
  have hσ₂_val (k : Ω) : σ₂ k ∈ ({-1, 0, 1} : Set ℝ) := by
    dsimp only [σ₂]; split_ifs <;> [exact hvals k; simp; simp]
  have hsupp₁ : Function.support σ₁ = M := by
    ext k; dsimp only [σ₁, Function.mem_support]
    by_cases hkA : k ∈ A
    · have hkM : k ∈ M := hAM hkA
      have hne : σ k ≠ 0 := hkA
      simp [hkA, hkM, hne]
    · by_cases hkM : k ∈ M <;> simp [hkA, hkM]
  have hsupp₂ : Function.support σ₂ = M := by
    ext k; dsimp only [σ₂, Function.mem_support]
    by_cases hkA : k ∈ A
    · have hkM : k ∈ M := hAM hkA
      have hne : σ k ≠ 0 := hkA
      simp [hkA, hkM, hne]
    · by_cases hkM : k ∈ M <;> simp [hkA, hkM]
  let f₁ := signedFunc ℱ σ₁ hσ₁_val (hsupp₁ ▸ hM_cl)
  let f₂ := signedFunc ℱ σ₂ hσ₂_val (hsupp₂ ▸ hM_cl)
  have hf₁ : f₁ ∈ WSet ℱ (maxSubsets (cantorClosure ℱ)) :=
    signedFunc_mem_WSet hσ₁_val (hsupp₁ ▸ hM_cl) (hsupp₁ ▸ hM)
  have hf₂ : f₂ ∈ WSet ℱ (maxSubsets (cantorClosure ℱ)) :=
    signedFunc_mem_WSet hσ₂_val (hsupp₂ ▸ hM_cl) (hsupp₂ ▸ hM)
  have havg : f = (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ := by
    apply dualToSeq_injective ℱ
    ext k
    rw [dualToSeq_add, dualToSeq_smul, dualToSeq_smul,
      dualToSeq_signedFunc, dualToSeq_signedFunc]
    change σ k = (1 / 2 : ℝ) * σ₁ k + (1 / 2 : ℝ) * σ₂ k
    dsimp only [σ₁, σ₂]
    by_cases hkA : k ∈ A
    · simp [hkA]; ring
    · have hk0 : σ k = 0 := Function.notMem_support.mp hkA
      by_cases hkM : k ∈ M <;> simp [hkA, hkM, hk0]
  rw [havg, mem_convexHull_iff]
  intro C hCSub hCConv
  exact hCConv (hCSub hf₁) (hCSub hf₂) (by positivity) (by positivity) (by norm_num)

/-- **Property $(\Sigma)$ (`ZOO-fin.tex:941`, Question 6.3)**: for every $\mathcal{F}$-supported
normalized block basic sequence $(x_n)$ in $X_{\mathcal{F}}$, there exists $A \in
\overline{\mathcal{F}}$ such that $\sum_{n=0}^\infty \|P_A(x_n)\|_1 = \infty$. -/
def HasPropertySigma (ℱ : Set (Set ℕ)) [IsCover ℱ] : Prop :=
  ∀ (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ), IsFSuppNormBlockSeq ℱ x m →
    ∃ A ∈ cantorClosure ℱ,
      ∑' n : ℕ, ENNReal.ofReal (∑ k ∈ (IsFHC.finite (ℱ := finiteSubsets ℕ)
        (mem_finiteSubsets_iff.mpr ((Finset.Ico (m n) (m (n + 1))).finite_toSet))).toFinset,
          A.indicator (fun j ↦ |x n j|) k) = ⊤

theorem hasPropertySigma_def (ℱ : Set (Set ℕ)) [IsCover ℱ] :
    HasPropertySigma ℱ =
      (∀ (x : ℕ → CombSpace ℱ) (m : ℕ → ℕ), IsFSuppNormBlockSeq ℱ x m →
        ∃ A ∈ cantorClosure ℱ,
          ∑' n : ℕ, ENNReal.ofReal (∑ k ∈ (IsFHC.finite (ℱ := finiteSubsets ℕ)
            (mem_finiteSubsets_iff.mpr ((Finset.Ico (m n) (m (n + 1))).finite_toSet))).toFinset,
              A.indicator (fun j ↦ |x n j|) k) = ⊤) := by
  rfl

/-- **Uniform property $(U_\Sigma)$ (`ZOO-fin.tex:943`, Question 6.3)**: for every pairwise disjoint
sequence $(F_n)$ in $\mathcal{F} \setminus \{\emptyset\}$, there exists $A \in
\overline{\mathcal{F}}$ such that $\sum_{n=0}^\infty |A \cap F_n| / |F_n| = \infty$. -/
def HasUniformSigma (ℱ : Set (Set ℕ)) : Prop :=
  ∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ ∧ F n ≠ ∅) →
    ∃ A ∈ cantorClosure ℱ,
      ∑' n : ℕ, ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ)) = ⊤

theorem hasUniformSigma_def (ℱ : Set (Set ℕ)) :
    HasUniformSigma ℱ =
      (∀ F : ℕ → Set ℕ, Pairwise (Disjoint on F) → (∀ n, F n ∈ ℱ ∧ F n ≠ ∅) →
        ∃ A ∈ cantorClosure ℱ,
          ∑' n : ℕ, ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ)) = ⊤) := by
  rfl

/-- **Section 6 observation (`ZOO-fin.tex:940–941`)**: $(\Sigma)$ implies $(\neg c_0)$. -/
theorem HasPropertySigma.hasNoC0Property {ℱ : Set (Set ℕ)} [IsFHC ℱ]
    (hSigma : HasPropertySigma ℱ) : HasNoC0Property ℱ := by
  rw [hasNoC0Property_def]
  intro x m hx
  obtain ⟨A, hA_cl, htop⟩ := hSigma x m hx
  rcases isFSuppNormBlockSeq_def ℱ x m ▸ hx with ⟨hx_blk, hx_supp⟩
  refine top_unique (htop ▸ le_iSup₂_of_le A hA_cl (le_of_eq ?_))
  refine tsum_congr fun n ↦ congrArg ENNReal.ofReal ?_
  rw [norm_projCLM_eq_sum_of_support_mem (hx_supp n) A]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hj ↦ ?_)
  · rw [Finite.mem_toFinset] at hj ⊢
    by_contra hnot
    exact hj (hx_blk.apply_eq_zero_of_notMem (Finset.mem_coe.not.mp hnot))
  · rw [Finite.mem_toFinset] at hj
    have h0 : x n j = 0 := not_not.mp hj
    simp [h0]

/-- **Section 6 observation (`ZOO-fin.tex:941–943`)**: $(\Sigma)$ implies $(U_\Sigma)$. -/
theorem HasPropertySigma.hasUniformSigma {ℱ : Set (Set ℕ)} [IsFHC ℱ]
    (hSigma : HasPropertySigma ℱ) : HasUniformSigma ℱ := by
  classical
  intro F hdisj hF
  let G (n : ℕ) : Finset ℕ := (IsFHC.finite (hF n).1).toFinset
  have hG_coe (n : ℕ) : (G n : Set ℕ) = F n := (IsFHC.finite (hF n).1).coe_toFinset
  have hG_ne (n : ℕ) : (G n).Nonempty := by
    rw [← Finset.coe_nonempty, hG_coe]
    exact nonempty_iff_ne_empty.mpr (hF n).2
  have hnext (idx top : ℕ) :
      ∃ r' top' : ℕ, idx < r' ∧ top < top' ∧ G r' ⊆ Finset.Ico top top' := by
    let hit : Set ℕ := ⋃ j ∈ Finset.range top, {r : ℕ | j ∈ F r}
    have hhit_fin : hit.Finite :=
      (Finset.range top).finite_toSet.biUnion fun j _ ↦
        Set.Subsingleton.finite fun r₁ hr₁ r₂ hr₂ ↦
          by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hr₁ hr₂
    have hcompl_inf : (Set.univ \ (hit ∪ Set.Iic idx)).Infinite :=
      Set.infinite_univ.sdiff (hhit_fin.union (Set.finite_Iic idx))
    obtain ⟨r', ⟨_, hr'⟩⟩ := hcompl_inf.nonempty
    rw [Set.mem_union, Set.mem_Iic, not_or, not_le] at hr'
    let top' : ℕ := (G r').sup id + 1
    obtain ⟨j₀, hj₀⟩ := hG_ne r'
    have hj₀F : j₀ ∈ F r' := hG_coe r' ▸ Finset.mem_coe.mpr hj₀
    have htop_le_j₀ : top ≤ j₀ := by
      by_contra hlt
      exact hr'.1 (Set.mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) hj₀F)
    have hj₀_lt : j₀ < top' :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hj₀)
    refine ⟨r', top', hr'.2, lt_of_le_of_lt htop_le_j₀ hj₀_lt, fun j hjG ↦ ?_⟩
    have hjF : j ∈ F r' := hG_coe r' ▸ Finset.mem_coe.mpr hjG
    have htop_le : top ≤ j := by
      by_contra hlt
      exact hr'.1 (Set.mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) hjF)
    exact Finset.mem_Ico.mpr ⟨htop_le, Nat.lt_succ_of_le (Finset.le_sup (f := id) hjG)⟩
  let stepPair (p : ℕ × ℕ) : ℕ × ℕ :=
    ((hnext p.1 p.2).choose, (hnext p.1 p.2).choose_spec.choose)
  have hstepPair (p : ℕ × ℕ) :
      p.1 < (stepPair p).1 ∧ p.2 < (stepPair p).2 ∧
        G (stepPair p).1 ⊆ Finset.Ico p.2 (stepPair p).2 :=
    (hnext p.1 p.2).choose_spec.choose_spec
  let seqP : ℕ → ℕ × ℕ := fun k ↦ Nat.rec (0, 0) (fun _ p ↦ stepPair p) k
  let φ : ℕ → ℕ := fun k ↦ (seqP (k + 1)).1
  let m : ℕ → ℕ := fun k ↦ (seqP k).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hstepPair (seqP (k + 1))).1
  have hm_lt (k : ℕ) : m k < m (k + 1) := (hstepPair (seqP k)).2.1
  have hG_sub (k : ℕ) : G (φ k) ⊆ Finset.Ico (m k) (m (k + 1)) := (hstepPair (seqP k)).2.2
  let c (k : ℕ) : ℝ := ((G (φ k)).card : ℝ)⁻¹
  have hc_pos (k : ℕ) : 0 < c k := inv_pos.mpr (Nat.cast_pos.mpr (hG_ne (φ k)).card_pos)
  let x (k : ℕ) : CombSpace ℱ :=
    ⟨(F (φ k)).indicator (fun _ ↦ c k), by
      refine isExhMem_iff_forall_pos.mpr fun ε hε ↦ ⟨G (φ k), ?_⟩
      have hzero : coordProj (G (φ k) : Set ℕ)ᶜ ((F (φ k)).indicator (fun _ ↦ c k)) = 0 := by
        ext i
        by_cases hi : i ∈ (G (φ k) : Set ℕ)ᶜ
        · rw [coordProj_apply_of_mem hi, Pi.zero_apply]
          have hiF : i ∉ F (φ k) := by rwa [← hG_coe (φ k), ← mem_compl_iff]
          exact indicator_of_notMem hiF _
        · rw [coordProj_apply_of_notMem hi, Pi.zero_apply]
      rw [hzero, combENorm_zero]
      exact ENNReal.ofReal_pos.mpr hε⟩
  have hx_supp (k : ℕ) : Function.support (x k : ℕ → ℝ) = F (φ k) := by
    ext i
    change (F (φ k)).indicator (fun _ ↦ c k) i ≠ 0 ↔ i ∈ F (φ k)
    by_cases hi : i ∈ F (φ k) <;> simp [hi, (hc_pos k).ne']
  have hx_supp_mem (k : ℕ) : Function.support (x k : ℕ → ℝ) ∈ ℱ :=
    (hx_supp k).symm ▸ (hF (φ k)).1
  have hx_norm (k : ℕ) : ‖x k‖ = 1 := by
    have huniv : CombSpace.projCLM ℱ univ (x k) = x k := by ext i; simp
    rw [← huniv, norm_projCLM_eq_sum_of_support_mem (hx_supp_mem k) univ]
    have hfin_eq : (IsFHC.finite (hx_supp_mem k)).toFinset = G (φ k) := by
      ext i; simp [G, hx_supp]
    rw [hfin_eq]
    have hsum : (∑ j ∈ G (φ k), (univ : Set ℕ).indicator (fun i ↦ |x k i|) j) =
        ∑ _j ∈ G (φ k), c k := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjF : j ∈ F (φ k) := hG_coe (φ k) ▸ Finset.mem_coe.mpr hj
      change (univ : Set ℕ).indicator (fun i ↦ |(F (φ k)).indicator (fun _ ↦ c k) i|) j = c k
      simp [hjF, abs_of_pos (hc_pos k)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hG_ne (φ k)).card_pos.ne')
  have hx_blk_proj (k : ℕ) :
      CombSpace.projCLM ℱ (Finset.Ico (m k) (m (k + 1)) : Set ℕ) (x k) = x k := by
    ext i
    rw [CombSpace.coe_projCLM]
    by_cases hi : i ∈ (Finset.Ico (m k) (m (k + 1)) : Set ℕ)
    · exact coordProj_apply_of_mem hi
    · rw [coordProj_apply_of_notMem hi]
      have hiG : i ∉ G (φ k) := fun h ↦ hi (Finset.mem_coe.mpr (hG_sub k h))
      have hiF : i ∉ F (φ k) := fun h ↦ hiG (by rwa [← Finset.mem_coe, hG_coe])
      change 0 = (F (φ k)).indicator (fun _ ↦ c k) i
      exact (indicator_of_notMem hiF _).symm
  have hx : IsFSuppNormBlockSeq ℱ x m := by
    rw [isFSuppNormBlockSeq_def, isNormBlockSeq_def]
    exact ⟨⟨hm_lt, hx_norm, hx_blk_proj⟩, hx_supp_mem⟩
  obtain ⟨A, hA_cl, htop⟩ := hSigma x m hx
  refine ⟨A, hA_cl, top_unique (htop ▸ ?_)⟩
  let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))
  have hterm (k : ℕ) : ENNReal.ofReal (∑ j ∈ (IsFHC.finite (ℱ := finiteSubsets ℕ)
      (mem_finiteSubsets_iff.mpr ((Finset.Ico (m k) (m (k + 1))).finite_toSet))).toFinset,
        A.indicator (fun i ↦ |x k i|) j) = g (φ k) := by
    congr 1
    have hIco : (IsFHC.finite (ℱ := finiteSubsets ℕ)
        (mem_finiteSubsets_iff.mpr ((Finset.Ico (m k) (m (k + 1))).finite_toSet))).toFinset =
        Finset.Ico (m k) (m (k + 1)) := by
      ext j; simp
    rw [hIco, ← Finset.sum_subset (hG_sub k) (fun j _ hjG ↦ by
      have hjF : j ∉ F (φ k) := fun h ↦ hjG (by rwa [← Finset.mem_coe, hG_coe])
      change A.indicator (fun i ↦ |(F (φ k)).indicator (fun _ ↦ c k) i|) j = 0
      simp [hjF])]
    have hfilter : (∑ j ∈ G (φ k), A.indicator (fun i ↦ |x k i|) j) =
        ∑ _j ∈ (G (φ k)).filter (· ∈ A), c k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hjG ↦ ?_
      have hjF : j ∈ F (φ k) := hG_coe (φ k) ▸ Finset.mem_coe.mpr hjG
      change A.indicator (fun i ↦ |(F (φ k)).indicator (fun _ ↦ c k) i|) j =
        if j ∈ A then c k else 0
      by_cases hjA : j ∈ A <;> simp [hjA, hjF, abs_of_pos (hc_pos k)]
    have hncard_F : (F (φ k)).ncard = (G (φ k)).card := by
      rw [← hG_coe, Set.ncard_coe_finset]
    have hncard_AF : (A ∩ F (φ k)).ncard = ((G (φ k)).filter (· ∈ A)).card := by
      have heq : (((G (φ k)).filter (· ∈ A) : Finset ℕ) : Set ℕ) = A ∩ F (φ k) := by
        ext j; simp [← hG_coe, and_comm]
      rw [← heq, Set.ncard_coe_finset]
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, hncard_AF, hncard_F]
    exact div_eq_mul_inv _ _
  calc ∑' k : ℕ, ENNReal.ofReal (∑ j ∈ (IsFHC.finite (ℱ := finiteSubsets ℕ)
        (mem_finiteSubsets_iff.mpr ((Finset.Ico (m k) (m (k + 1))).finite_toSet))).toFinset,
          A.indicator (fun i ↦ |x k i|) j)
      = ∑' k : ℕ, g (φ k) := tsum_congr hterm
    _ ≤ ∑' n : ℕ, g n := tsum_comp_le_tsum_of_injective hφ_mono.injective g

/-- **Section 6 observation (`ZOO-fin.tex:943–944`)**: $(U_\Sigma)$ implies $(U_{\neg c_0})$. -/
theorem HasUniformSigma.hasUniformNoC0 {ℱ : Set (Set ℕ)} (hUSigma : HasUniformSigma ℱ) :
    HasUniformNoC0 ℱ := by
  rw [hasUniformNoC0_def]
  intro F hdisj hF
  obtain ⟨A, hA_cl, htop⟩ := hUSigma F hdisj hF
  exact top_unique (htop ▸ le_iSup₂
    (f := fun (B : Set ℕ) _ ↦
      ∑' n : ℕ, ENNReal.ofReal (((B ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))) A hA_cl)

/-- **Section 6 observation**: $(U_S)$ implies $(U_\Sigma)$. -/
theorem HasUniformSchur.hasUniformSigma {ℱ : Set (Set ℕ)} (hU : HasUniformSchur ℱ) :
    HasUniformSigma ℱ := by
  intro F hdisj hF
  obtain ⟨A, hA_cl, δ, hδ, hfreq⟩ := (hasUniformSchur_iff_frequently ℱ).mp hU F hdisj hF
  have hex_ge : ∀ N : ℕ, ∃ n ≥ N, δ ≤ ((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ) :=
    Filter.frequently_atTop.mp hfreq
  let ψ : ℕ → ℕ := fun k ↦
    Nat.rec (hex_ge 0).choose (fun _ prev ↦ (hex_ge (prev + 1)).choose) k
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    (hex_ge (ψ k + 1)).choose_spec.1
  have hψ_ge : ∀ k, δ ≤ ((A ∩ F (ψ k)).ncard : ℝ) / ((F (ψ k)).ncard : ℝ) := fun k ↦ by
    cases k with
    | zero => exact (hex_ge 0).choose_spec.2
    | succ k => exact (hex_ge (ψ k + 1)).choose_spec.2
  let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((A ∩ F n).ncard : ℝ) / ((F n).ncard : ℝ))
  refine ⟨A, hA_cl, top_unique ?_⟩
  calc (⊤ : ℝ≥0∞)
      = ∑' _ : ℕ, ENNReal.ofReal δ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hδ).ne').symm
    _ ≤ ∑' k : ℕ, g (ψ k) := tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hψ_ge k)
    _ ≤ ∑' n : ℕ, g n := tsum_comp_le_tsum_of_injective hψ_mono.injective g

/-- Coverage of $H \subseteq 2^{<\mathbb{N}}$ by $k$ antichains (`ZOO-fin.tex:968`). -/
def IsCoveredByKAntichains (k : ℕ) (H : Set (List Bool)) : Prop :=
  ∃ A : Fin k → Set (List Bool),
    (∀ i : Fin k, (A i).Pairwise NodesIncomparable) ∧ H ⊆ ⋃ i : Fin k, A i

/-- The ideal of subsets of $2^{<\mathbb{N}}$ covered by finitely many antichains
(`ZOO-fin.tex:968`). -/
def coveredByAntichainsIdeal : Set (Set (List Bool)) :=
  {H : Set (List Bool) | ∃ k : ℕ, IsCoveredByKAntichains k H}

/-- **Mirsky / dual Dilworth equivalence (`ZOO-fin.tex:968–969`, Question 6.7)**: a subset
$H \subseteq 2^{<\mathbb{N}}$ can be covered by $k$ antichains if and only if every finite chain
$C \subseteq H$ has cardinality $|C| \le k$. -/
theorem coveredByKAntichains_iff_chain_ncard_le (k : ℕ) (H : Set (List Bool)) :
    IsCoveredByKAntichains k H ↔ ∀ C ∈ treeChains, C ⊆ H → C.ncard ≤ k := by
  classical
  refine ⟨fun ⟨A, hA, hsub⟩ C hC hCH ↦ ?_, fun hbound ↦ ?_⟩
  · rcases mem_treeChains_iff.mp hC with ⟨hCfin, hCch⟩
    have _ : Fintype C := hCfin.fintype
    choose pick hpick using fun z : C ↦ mem_iUnion.mp (hsub (hCH z.2))
    have hpick_inj : Injective pick := fun z₁ z₂ heq ↦ by
      by_contra hne
      have hval_ne : z₁.1 ≠ z₂.1 := fun hv ↦ hne (Subtype.ext hv)
      have hinc : NodesIncomparable z₁.1 z₂.1 :=
        hA (pick z₁) (hpick z₁) (heq ▸ hpick z₂) hval_ne
      exact hinc.not_comparable (hCch z₁.1 z₁.2 z₂.1 z₂.2)
    have hcard_le : Fintype.card C ≤ Fintype.card (Fin k) :=
      Fintype.card_le_of_injective pick hpick_inj
    have hcoe : (hCfin.toFinset : Set (List Bool)) = C := hCfin.coe_toFinset
    rw [← hcoe, Set.ncard_coe_finset, Set.Finite.card_toFinset, Fintype.card_fin] at *
    exact hcard_le
  · rcases H.eq_empty_or_nonempty with rfl | hHne
    · exact ⟨fun _ ↦ ∅, fun _ ↦ pairwise_empty _, empty_subset _⟩
    · let preds (s : List Bool) : Finset (List Bool) :=
        s.inits.toFinset.filter (· ∈ H)
      have hmem_preds {u s : List Bool} : u ∈ preds s ↔ u <+: s ∧ u ∈ H := by
        simp [preds, List.mem_inits]
      have hpreds_chain (s : List Bool) : (preds s : Set (List Bool)) ∈ treeChains := by
        refine mem_treeChains_iff.mpr ⟨(preds s).finite_toSet, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        rw [nodesComparable_def]
        exact prefix_comparable_of_prefix
          (hmem_preds.mp (Finset.mem_coe.mp hu₁)).1
          (hmem_preds.mp (Finset.mem_coe.mp hu₂)).1
      have hpreds_sub (s : List Bool) : (preds s : Set (List Bool)) ⊆ H :=
        fun u hu ↦ (hmem_preds.mp (Finset.mem_coe.mp hu)).2
      have hpreds_card_le {s : List Bool} (hs : s ∈ H) : (preds s).card ≤ k := by
        have hle := hbound (preds s : Set (List Bool)) (hpreds_chain s) (hpreds_sub s)
        rwa [Set.ncard_coe_finset] at hle
      have hpreds_pos {s : List Bool} (hs : s ∈ H) : 1 ≤ (preds s).card :=
        Finset.one_le_card.mpr ⟨s, hmem_preds.mpr ⟨List.prefix_refl s, hs⟩⟩
      let A (i : Fin k) : Set (List Bool) := {s ∈ H | (preds s).card - 1 = i.1}
      refine ⟨A, fun i s₁ hs₁ s₂ hs₂ hne ↦ ?_, fun s hs ↦ ?_⟩
      · have hnot_pref {u v : List Bool} (hu : u ∈ A i) (hv : v ∈ A i) (huv : u <+: v) :
            u = v := by
          by_contra huv_ne
          have hssub : preds u ⊂ preds v := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
            · rcases hmem_preds.mp hw with ⟨hwu, hwH⟩
              exact hmem_preds.mpr ⟨hwu.trans huv, hwH⟩
            · have hv_mem : v ∈ preds u := heq ▸ hmem_preds.mpr ⟨List.prefix_refl v, hv.1⟩
              have hvu : v <+: u := (hmem_preds.mp hv_mem).1
              exact huv_ne (eq_of_prefix_of_length_eq huv
                (le_antisymm huv.length_le hvu.length_le))
          have hlt : (preds u).card < (preds v).card := Finset.card_lt_card hssub
          have h1 := hpreds_pos hu.1
          have h2 := hpreds_pos hv.1
          have eq1 : (preds u).card - 1 = i.1 := hu.2
          have eq2 : (preds v).card - 1 = i.1 := hv.2
          omega
        exact (nodesIncomparable_def s₁ s₂).mpr
          ⟨fun h12 ↦ hne (hnot_pref hs₁ hs₂ h12),
            fun h21 ↦ hne (hnot_pref hs₂ hs₁ h21).symm⟩
      · have hpos := hpreds_pos hs
        have hle := hpreds_card_le hs
        exact mem_iUnion.mpr ⟨⟨(preds s).card - 1, by omega⟩, hs, rfl⟩

/-- **$F_\sigma$ complexity of the ideal of subsets covered by finitely many antichains
(`ZOO-fin.tex:968–969`, Question 6.7)**. -/
theorem isCantorFSigma_coveredByAntichainsIdeal :
    IsCantorFSigma coveredByAntichainsIdeal := by
  have heq : coveredByAntichainsIdeal =
      {H : Set (List Bool) | ∃ k : ℕ, ∀ C ∈ treeChains, C ⊆ H → C.ncard ≤ k} := by
    ext H
    simp [coveredByAntichainsIdeal, coveredByKAntichains_iff_chain_ncard_le]
  rw [heq]
  exact isCantorFSigma_bddSliceFamily treeChains

/-- **Strict inclusion (`ZOO-fin.tex:967–968`, Question 6.7)**: the $F_\sigma$ ideal of subsets
covered by finitely many antichains is a proper subset of the $\boldsymbol{\Pi}^1_1$-complete ideal
$\mathcal{H}(\mathcal{A}, \neg c_0)$. -/
theorem coveredByAntichainsIdeal_ssubset_noC0Ideal_treeAntichains :
    coveredByAntichainsIdeal ⊂ noC0Ideal treeAntichains := by
  rw [ssubset_iff_subset_ne]
  refine ⟨fun H ⟨k, hk⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hbound := (coveredByKAntichains_iff_chain_ncard_le k H).mp hk
    rw [noC0Ideal_treeAntichains_eq, mem_ofPred_eq]
    rintro ⟨C, hCH, hCinf, hCch⟩
    obtain ⟨F, hFC, hFcard⟩ := hCinf.exists_subset_card_eq (k + 1)
    have hF_mem : (F : Set (List Bool)) ∈ treeChains :=
      mem_treeChains_iff.mpr
        ⟨F.finite_toSet, fun s hs t ht ↦ hCch s (hFC hs) t (hFC ht)⟩
    have hle := hbound (F : Set (List Bool)) hF_mem (hFC.trans hCH)
    rw [Set.ncard_coe_finset, hFcard] at hle
    omega
  · let node (m j : ℕ) : List Bool :=
      List.replicate m false ++ [true] ++ List.replicate j false
    let W : Set (List Bool) := {w | ∃ m : ℕ, ∃ j ≤ m, w = node m j}
    have hlen (m j : ℕ) : (node m j).length = m + 1 + j := by
      simp [node]; omega
    have hget_true (m j : ℕ) : (node m j)[m]'(by simp [node]) = true := by
      simp [node, List.append_assoc]
    have hget_before (m j i : ℕ) (hi : i < m) : (node m j)[i]'(by simp [node]; omega) = false := by
      simp [node, List.append_assoc, List.getElem_append_left, hi]
    have hsame_m {m₁ j₁ m₂ j₂ : ℕ} (hpref : node m₁ j₁ <+: node m₂ j₂) : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · have h1 := hpref.getElem (i := m₁) (by simp [node])
        rw [hget_true m₁ j₁, hget_before m₂ j₂ m₁ hlt] at h1
        simp at h1
      · rfl
      · have hlen_le := hpref.length_le
        rw [hlen, hlen] at hlen_le
        have h1 := hpref.getElem (i := m₂) (by simp [node]; omega)
        rw [hget_before m₁ j₁ m₂ hgt, hget_true m₂ j₂] at h1
        simp at h1
    have hW_mem : W ∈ noC0Ideal treeAntichains := by
      rw [noC0Ideal_treeAntichains_eq, mem_ofPred_eq]
      rintro ⟨C, hCW, hCinf, hCch⟩
      obtain ⟨u₀, hu₀C⟩ := hCinf.nonempty
      rcases hCW hu₀C with ⟨m₀, j₀, _, rfl⟩
      have hsub_fin : C ⊆ (Finset.range (m₀ + 1)).image (node m₀) := fun v hvC ↦ by
        rcases hCW hvC with ⟨m, j, hjm, rfl⟩
        have hm : m = m₀ := by
          rcases (nodesComparable_def _ _).mp
              (hCch (node m₀ j₀) hu₀C (node m j) hvC) with h12 | h21
          · exact (hsame_m h12).symm
          · exact hsame_m h21
        subst hm
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
      exact hCinf (((Finset.range (m₀ + 1)).image (node m₀)).finite_toSet.subset hsub_fin)
    have hW_not : W ∉ coveredByAntichainsIdeal := by
      rintro ⟨k, hk⟩
      have hbound := (coveredByKAntichains_iff_chain_ncard_le k W).mp hk
      let F : Finset (List Bool) := (Finset.range (k + 1)).image (node k)
      have hinj : InjOn (node k) (Finset.range (k + 1) : Set ℕ) := fun j₁ _ j₂ _ heq ↦ by
        have hl := congrArg List.length heq
        rw [hlen, hlen] at hl
        omega
      have hcard : F.card = k + 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hpref_j {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) : node k j₁ <+: node k j₂ := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        refine ⟨List.replicate d false, ?_⟩
        dsimp only [node]
        rw [List.replicate_add, List.append_assoc, List.append_assoc]
      have hF_chain : (F : Set (List Bool)) ∈ treeChains := by
        refine mem_treeChains_iff.mpr ⟨F.finite_toSet, fun u hu v hv ↦ ?_⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j₂, _, rfl⟩
        rw [nodesComparable_def]
        rcases le_total j₁ j₂ with h12 | h21
        · exact Or.inl (hpref_j h12)
        · exact Or.inr (hpref_j h21)
      have hF_sub : (F : Set (List Bool)) ⊆ W := fun u hu ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨j, hj, rfl⟩
        exact ⟨k, j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), rfl⟩
      have hle := hbound (F : Set (List Bool)) hF_chain hF_sub
      rw [Set.ncard_coe_finset, hcard] at hle
      omega
    exact hW_not (heq ▸ hW_mem)

end Papers.arxiv_2404_01733
