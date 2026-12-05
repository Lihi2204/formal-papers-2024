module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
"The multilayer garbage disposal game", arXiv:2412.15942 (v1),
https://arxiv.org/abs/2412.15942. Original paper copyright (c) 2024 Hsin-Lun Li,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2412_15942.Defs
public import Papers.arxiv_2412_15942.SpectralLemmas

/-!
# Convergence of the Multilayer Garbage Disposal Game

This module formalizes the spectral gap analysis, matrix power limits, main trajectory convergence
theorem, winner/loser characterizations, and intended-domain non-vacuity and sharpness witnesses
for Hsin-Lun Li, *The multilayer garbage disposal game* (`arXiv:2412.15942v1`, Sections 2 and 3),
under standard Lean axioms:

1. **Summed Laplacians and spectral gap of `averagedLayerMatrix`**: `sumNormLapMatrix`
   ($\sum_{r=1}^m \frac{1}{|E_r|} \mathscr{L}_r$) and the product-cleared multigraph Laplacian sum
   ($\sum_{i=1}^m \frac{\prod_{j=1}^m |E_j|}{|E_i|} \mathscr{L}_i$) as generalized Laplacians on
   the connected union graph `⨆ r : Fin m, G r`, simplicity of the ground-state eigenvalue `0`,
   upper bound `m * n / (n - 1)` on the largest ascending eigenvalue of `sumNormLapMatrix G`,
   simplicity of the dominant eigenvalue `1` of `averagedLayerMatrix G`, lower bound
   `-1 / (n - 1)` on its smallest ascending eigenvalue, and strict spectral gap `|λₖ(C)| < 1` for
   all `k ≠ n - 1` when `3 ≤ n`.
2. **Matrix power convergence**: convergence as `t → ∞` of `averagedLayerMatrix G ^ t` and
   `layerTransitionMatrix (G j) * averagedLayerMatrix G ^ s` to `(1 / n) • J`, and of the rescaled
   block powers `((1 / m) ^ t) • (multilayerBlockMatrix G ^ t)` to `(1 / (m * n)) • J`.
3. **Main convergence theorem and asymptotic corollaries**: convergence of `multilayerOrbit G x₀`
   and any `IsMultilayerTrajectory G` to the initial global average across all layers and agents
   when all social layers are connected and `3 ≤ n`, convergence of per-agent cross-layer averages
   and total garbage across layers, necessary and sufficient characterizations of winners and
   losers, and the single-layer (`m = 1`) specialization for `singleLayerOrbit`.
4. **Intended-domain non-vacuity and hypothesis-sharpness witnesses**: a genuine two-layer,
   three-agent witness (`P_3` and `K_3`) with distinct connected topologies and an explicit
   nonnegative initial profile exhibiting convergence and a strict winner, plus sharpness
   counterexamples for `3 ≤ n` (`K_2` on `Fin 2`) and layer connectedness
   (`isolatedZeroGraphFinThree` on `Fin 3`, with positive edge count).

## Main declarations

- **Summed Laplacians and spectral gap**: `sumNormLapMatrix`, `sumNormLapMatrix_def`,
  `sumNormLapMatrix_eq`, `isSymm_sumNormLapMatrix`, `sumNormLapMatrix_mulVec_one`,
  `averagedLayerMatrix_eq_one_sub_smul_sumNormLapMatrix`, `card_edgeFinset_pos_of_connected`,
  `connected_iSup_layers`, `isGeneralizedLaplacian_sum_prod_div_lapMatrix`,
  `symmEigenvalue_zero_sum_prod_div_lapMatrix`, `isGeneralizedLaplacian_sumNormLapMatrix`,
  `symmEigenvalue_zero_sumNormLapMatrix`, `rootMultiplicity_zero_charpoly_sumNormLapMatrix`,
  `symmEigenvalue_pos_sumNormLapMatrix_of_ne_zero`, `symmEigenvalue_last_sumNormLapMatrix_le`,
  `symmEigenvalue_averagedLayerMatrix_eq`, `symmEigenvalue_last_averagedLayerMatrix`,
  `symmEigenvalue_averagedLayerMatrix_lt_one_of_ne_last`,
  `rootMultiplicity_one_charpoly_averagedLayerMatrix`, `symmEigenvalue_zero_averagedLayerMatrix_ge`,
  `neg_one_lt_symmEigenvalue_zero_averagedLayerMatrix`,
  `abs_symmEigenvalue_averagedLayerMatrix_lt_one`.
- **Matrix power convergence**: `tendsto_averagedLayerMatrix_pow`, `layerTransitionMatrix_mul_ones`,
  `tendsto_layerTransitionMatrix_mul_averagedLayerMatrix_pow`,
  `tendsto_smul_multilayerBlockMatrix_pow`.
- **Main theorem and corollaries**: `tendsto_multilayerOrbit`, `IsMultilayerTrajectory.tendsto`,
  `tendsto_layerAverage_multilayerOrbit`, `tendsto_sum_layers_multilayerOrbit`,
  `exists_pos_eventually_sum_layers_le_sub_iff`, `eventually_sum_layers_lt_initial`,
  `exists_pos_eventually_add_le_sum_layers_iff`, `tendsto_singleLayerOrbit_layerTransitionMatrix`.
- **Non-vacuity and sharpness witnesses**: `pathGraphFinThree`, `connected_pathGraphFinThree`,
  `twoLayerThreeAgentGraphs`, `twoLayerThreeAgentInitial`, `nonvacuity_twoLayerThreeAgent`,
  `not_tendsto_multilayerOrbit_fin_two_top`, `isolatedZeroGraphFinThree`,
  `instDecidableRelIsolatedZeroGraphFinThreeAdj`,
  `not_tendsto_multilayerOrbit_fin_three_disconnected`.

## Source correspondence

Corresponds to Hsin-Lun Li, *The multilayer garbage disposal game*, `arXiv:2412.15942v1`
(`main.tex`):
- Section 3, lines 206–237: `sumNormLapMatrix`,
  `averagedLayerMatrix_eq_one_sub_smul_sumNormLapMatrix`, `connected_iSup_layers`,
  `isGeneralizedLaplacian_sum_prod_div_lapMatrix`, `symmEigenvalue_zero_sum_prod_div_lapMatrix`,
  `isGeneralizedLaplacian_sumNormLapMatrix`, `symmEigenvalue_zero_sumNormLapMatrix`,
  `rootMultiplicity_zero_charpoly_sumNormLapMatrix`,
  `symmEigenvalue_pos_sumNormLapMatrix_of_ne_zero`, `symmEigenvalue_last_sumNormLapMatrix_le`,
  `symmEigenvalue_last_averagedLayerMatrix`, `symmEigenvalue_averagedLayerMatrix_lt_one_of_ne_last`,
  `rootMultiplicity_one_charpoly_averagedLayerMatrix`, `symmEigenvalue_zero_averagedLayerMatrix_ge`,
  `neg_one_lt_symmEigenvalue_zero_averagedLayerMatrix`,
  `abs_symmEigenvalue_averagedLayerMatrix_lt_one`.
- Section 3, lines 243–249: `tendsto_averagedLayerMatrix_pow`, `layerTransitionMatrix_mul_ones`,
  `tendsto_layerTransitionMatrix_mul_averagedLayerMatrix_pow`,
  `tendsto_smul_multilayerBlockMatrix_pow`.
- Section 2, `\label{Thm:multilayer}` (lines 112–114) and Section 3, lines 250–254:
  `tendsto_multilayerOrbit`, `IsMultilayerTrajectory.tendsto`.
- Abstract (line 68) and Section 2 prose (lines 108–111): `tendsto_layerAverage_multilayerOrbit`,
  `tendsto_sum_layers_multilayerOrbit`, `exists_pos_eventually_sum_layers_le_sub_iff`,
  `eventually_sum_layers_lt_initial`, `exists_pos_eventually_add_le_sum_layers_iff`,
  `tendsto_singleLayerOrbit_layerTransitionMatrix`.

-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2412_15942

/-! ### 1. Summed Laplacians and Spectral Gap of `averagedLayerMatrix` -/

section SummedLaplacians

/-- Edge-normalized sum $\sum_{r=1}^m \frac{1}{|E_r|} \mathscr{L}_r$ of the combinatorial graph
Laplacians across all `m` social layers on `Fin n`. -/
noncomputable def sumNormLapMatrix {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let _ := fun r ↦ Classical.decRel (G r).Adj
  ∑ r : Fin m, (1 / ((G r).edgeFinset.card : ℝ)) • (G r).lapMatrix ℝ

/-- Definitional formula for `sumNormLapMatrix`. -/
theorem sumNormLapMatrix_def {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    sumNormLapMatrix G =
      let _ := fun r ↦ Classical.decRel (G r).Adj
      ∑ r : Fin m, (1 / ((G r).edgeFinset.card : ℝ)) • (G r).lapMatrix ℝ :=
  rfl

/-- Explicit formula for `sumNormLapMatrix` under any decidability instances on `(G r).Adj`. -/
theorem sumNormLapMatrix_eq {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    [∀ r, DecidableRel (G r).Adj] :
    sumNormLapMatrix G =
      ∑ r : Fin m, (1 / ((G r).edgeFinset.card : ℝ)) • (G r).lapMatrix ℝ := by
  rw [sumNormLapMatrix_def]
  exact Finset.sum_congr rfl fun r _ ↦ by congr!

/-- The edge-normalized Laplacian sum `sumNormLapMatrix G` is symmetric. -/
theorem isSymm_sumNormLapMatrix {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    (sumNormLapMatrix G).IsSymm := by
  classical
  rw [sumNormLapMatrix_eq]
  exact isSymm_sum Finset.univ _ fun r _ ↦ ((G r).isSymm_lapMatrix ℝ).smul _

/-- Right-multiplying `sumNormLapMatrix G` by the all-ones vector yields `0`. -/
theorem sumNormLapMatrix_mulVec_one {m n : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    sumNormLapMatrix G *ᵥ 1 = 0 := by
  classical
  rw [sumNormLapMatrix_eq, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [Matrix.smul_mulVec, (G r).lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]

/-- For `0 < m`, the layer-averaged operator `averagedLayerMatrix G` decomposes as
`1 - (1 / m) • sumNormLapMatrix G`. -/
theorem averagedLayerMatrix_eq_one_sub_smul_sumNormLapMatrix {m n : ℕ}
    (G : Fin m → SimpleGraph (Fin n)) (hm : 0 < m) :
    averagedLayerMatrix G = 1 - (1 / (m : ℝ)) • sumNormLapMatrix G := by
  classical
  rw [averagedLayerMatrix_eq_one_sub_avg_lapMatrix G hm, sumNormLapMatrix_eq]

/-- Every connected social graph on `Fin n` with `2 ≤ n` has strictly positive edge count. -/
theorem card_edgeFinset_pos_of_connected {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H.Connected) (hn : 2 ≤ n) [DecidableRel H.Adj] :
    0 < H.edgeFinset.card := by
  have hle := Connected.sub_one_le_card_edgeFinset hH
  omega

/-- When `0 < m` and every layer `G r` is connected, the union graph `⨆ r : Fin m, G r` is
connected. -/
theorem connected_iSup_layers {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hm : 0 < m) (hG : ∀ k, (G k).Connected) :
    (⨆ r : Fin m, G r).Connected :=
  SimpleGraph.connected_iSup_of_exists_connected (hG ⟨0, hm⟩)

/-- When all layers `G k` on `Fin n` (`2 ≤ n`) are connected, the product-cleared multigraph
Laplacian sum $\sum_{i=1}^m \frac{\prod_{j=1}^m |E_j|}{|E_i|} \mathscr{L}_i$ is a generalized
Laplacian of the union graph `⨆ r : Fin m, G r` and annihilates the all-ones vector. -/
theorem isGeneralizedLaplacian_sum_prod_div_lapMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n)
    [∀ r, DecidableRel (G r).Adj] :
    (⨆ r : Fin m, G r).IsGeneralizedLaplacian
      (∑ i : Fin m,
        ((∏ j : Fin m, ((G j).edgeFinset.card : ℝ)) / ((G i).edgeFinset.card : ℝ)) •
          (G i).lapMatrix ℝ) ∧
    (∑ i : Fin m,
      ((∏ j : Fin m, ((G j).edgeFinset.card : ℝ)) / ((G i).edgeFinset.card : ℝ)) •
        (G i).lapMatrix ℝ) *ᵥ 1 = 0 := by
  have hpos : ∀ r : Fin m, (0 : ℝ) < ((G r).edgeFinset.card : ℝ) := fun r ↦
    Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected (hG r) hn)
  have hprod : (0 : ℝ) < ∏ j : Fin m, ((G j).edgeFinset.card : ℝ) :=
    Finset.prod_pos fun j _ ↦ hpos j
  refine ⟨SimpleGraph.isGeneralizedLaplacian_sum_smul_lapMatrix G fun i ↦
    div_pos hprod (hpos i), ?_⟩
  rw [Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Matrix.smul_mulVec, (G i).lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]

/-- When `0 < m`, all layers `G k` are connected, and `2 ≤ n`, the product-cleared multigraph
Laplacian sum has simple smallest ascending eigenvalue `0` and strictly positive remaining
ascending eigenvalues. -/
theorem symmEigenvalue_zero_sum_prod_div_lapMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n)
    [∀ r, DecidableRel (G r).Adj] :
    let M := ∑ i : Fin m,
      ((∏ j : Fin m, ((G j).edgeFinset.card : ℝ)) / ((G i).edgeFinset.card : ℝ)) •
        (G i).lapMatrix ℝ
    have hM := (isGeneralizedLaplacian_sum_prod_div_lapMatrix hG hn).1
    symmEigenvalue hM.isSymm ⟨0, by omega⟩ = 0 ∧
      Polynomial.rootMultiplicity 0 M.charpoly = 1 ∧
      ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → 0 < symmEigenvalue hM.isSymm k := by
  intro M hM
  have hconn := connected_iSup_layers hm hG
  have hone := (isGeneralizedLaplacian_sum_prod_div_lapMatrix hG hn).2
  obtain ⟨h0, hpos⟩ := symmEigenvalue_zero_eq_zero_and_pos_of_mulVec_one_eq_zero hconn hM hone
  obtain ⟨hmult, _, _⟩ := perronFrobenius_generalizedLaplacian_fin hconn hM
  have hidx : (⟨0, Fin.pos_iff_nonempty.mpr hconn.nonempty⟩ : Fin n) = ⟨0, by omega⟩ := rfl
  rw [hidx] at h0 hmult
  rw [h0] at hmult
  exact ⟨h0, hmult, fun k hk ↦ hpos k hk⟩

/-- When all layers `G k` on `Fin n` (`2 ≤ n`) are connected, `sumNormLapMatrix G` is a
generalized Laplacian of the union graph `⨆ r : Fin m, G r`. -/
theorem isGeneralizedLaplacian_sumNormLapMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n) :
    (⨆ r : Fin m, G r).IsGeneralizedLaplacian (sumNormLapMatrix G) := by
  classical
  rw [sumNormLapMatrix_eq]
  refine SimpleGraph.isGeneralizedLaplacian_sum_smul_lapMatrix G fun r ↦ ?_
  have hpos : (0 : ℝ) < ((G r).edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected (hG r) hn)
  positivity

/-- When `0 < m`, all layers `G k` are connected, and `2 ≤ n`, the smallest ascending eigenvalue
of `sumNormLapMatrix G` equals `0`. -/
theorem symmEigenvalue_zero_sumNormLapMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n) :
    symmEigenvalue (isSymm_sumNormLapMatrix G) ⟨0, by omega⟩ = 0 := by
  have hconn := connected_iSup_layers hm hG
  have hgen := isGeneralizedLaplacian_sumNormLapMatrix hG hn
  obtain ⟨h0, _⟩ := symmEigenvalue_zero_eq_zero_and_pos_of_mulVec_one_eq_zero
    hconn hgen (sumNormLapMatrix_mulVec_one G)
  rw [symmEigenvalue_congr rfl (isSymm_sumNormLapMatrix G) hgen.isSymm]
  exact h0

/-- When `0 < m`, all layers `G k` are connected, and `2 ≤ n`, `0` has algebraic multiplicity `1`
as a root of `(sumNormLapMatrix G).charpoly`. -/
theorem rootMultiplicity_zero_charpoly_sumNormLapMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n) :
    Polynomial.rootMultiplicity 0 (sumNormLapMatrix G).charpoly = 1 := by
  have hconn := connected_iSup_layers hm hG
  have hgen := isGeneralizedLaplacian_sumNormLapMatrix hG hn
  obtain ⟨hmult, _, _⟩ := perronFrobenius_generalizedLaplacian_fin hconn hgen
  have h0 : symmEigenvalue hgen.isSymm ⟨0, Fin.pos_iff_nonempty.mpr hconn.nonempty⟩ = 0 := by
    rw [symmEigenvalue_congr rfl hgen.isSymm (isSymm_sumNormLapMatrix G)]
    exact symmEigenvalue_zero_sumNormLapMatrix hm hG hn
  simpa only [h0] using hmult

/-- When `0 < m`, all layers `G k` are connected, and `2 ≤ n`, every ascending eigenvalue of
`sumNormLapMatrix G` at an index `k ≠ 0` is strictly positive. -/
theorem symmEigenvalue_pos_sumNormLapMatrix_of_ne_zero {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n)
    {k : Fin n} (hk : k ≠ ⟨0, by omega⟩) :
    0 < symmEigenvalue (isSymm_sumNormLapMatrix G) k := by
  have hconn := connected_iSup_layers hm hG
  have hgen := isGeneralizedLaplacian_sumNormLapMatrix hG hn
  obtain ⟨_, hpos⟩ := symmEigenvalue_zero_eq_zero_and_pos_of_mulVec_one_eq_zero
    hconn hgen (sumNormLapMatrix_mulVec_one G)
  rw [symmEigenvalue_congr rfl (isSymm_sumNormLapMatrix G) hgen.isSymm]
  exact hpos k hk

/-- Upper bound on the largest ascending eigenvalue of `sumNormLapMatrix G`: when all layers `G r`
are connected and `2 ≤ n`, `λₙ(sumNormLapMatrix G) ≤ m * n / (n - 1)`. -/
theorem symmEigenvalue_last_sumNormLapMatrix_le {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n) :
    symmEigenvalue (isSymm_sumNormLapMatrix G) ⟨n - 1, by omega⟩ ≤
      (m : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) := by
  classical
  have hn0 : 0 < n := by omega
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let M : Fin m → Matrix (Fin n) (Fin n) ℝ := fun r ↦
    (1 / ((G r).edgeFinset.card : ℝ)) • (G r).lapMatrix ℝ
  have hM_symm : ∀ r, (M r).IsSymm := fun r ↦ ((G r).isSymm_lapMatrix ℝ).smul _
  have heq : sumNormLapMatrix G = ∑ r : Fin m, M r := sumNormLapMatrix_eq G
  rw [symmEigenvalue_congr heq (isSymm_sumNormLapMatrix G)
    (isSymm_sum Finset.univ M fun r _ ↦ hM_symm r)]
  refine (symmEigenvalue_last_sum_le hn0 M hM_symm).trans ?_
  have hterm : ∀ r : Fin m,
      symmEigenvalue (hM_symm r) ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ ≤
        (n : ℝ) / ((n : ℝ) - 1) := fun r ↦ by
    have hc_nonneg : (0 : ℝ) ≤ 1 / ((G r).edgeFinset.card : ℝ) := by positivity
    rw [show hM_symm r = ((G r).isSymm_lapMatrix ℝ).smul (1 / ((G r).edgeFinset.card : ℝ)) from rfl,
      symmEigenvalue_smul_of_nonneg ((G r).isSymm_lapMatrix ℝ) hc_nonneg]
    have hlap : symmEigenvalue ((G r).isSymm_lapMatrix ℝ) ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ ≤
        (n : ℝ) := symmEigenvalue_last_lapMatrix_le_natCast hn0 (G r)
    have hedge_nat : n - 1 ≤ (G r).edgeFinset.card :=
      Connected.sub_one_le_card_edgeFinset (hG r)
    have hedge : (n : ℝ) - 1 ≤ ((G r).edgeFinset.card : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((G r).edgeFinset.card : ℝ) := by exact_mod_cast hedge_nat
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    have hinv : 1 / ((G r).edgeFinset.card : ℝ) ≤ 1 / ((n : ℝ) - 1) :=
      one_div_le_one_div_of_le hn1 hedge
    calc
      (1 / ((G r).edgeFinset.card : ℝ)) *
          symmEigenvalue ((G r).isSymm_lapMatrix ℝ) ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩
        ≤ (1 / ((G r).edgeFinset.card : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlap hc_nonneg
      _ ≤ (1 / ((n : ℝ) - 1)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg n)
      _ = (n : ℝ) / ((n : ℝ) - 1) := one_div_mul_eq_div _ _
  calc
    ∑ r : Fin m, symmEigenvalue (hM_symm r) ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩
      ≤ ∑ _ : Fin m, (n : ℝ) / ((n : ℝ) - 1) := Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (m : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For `0 < m`, `k : Fin n`th ascending eigenvalue formula of `averagedLayerMatrix G` in terms of
`sumNormLapMatrix G`: `λₖ(C) = 1 - (1 / m) * λ_{rev k}(sumNormLapMatrix G)`. -/
theorem symmEigenvalue_averagedLayerMatrix_eq {m n : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (hm : 0 < m) (k : Fin n) :
    symmEigenvalue (isSymm_averagedLayerMatrix G) k =
      1 - (1 / (m : ℝ)) * symmEigenvalue (isSymm_sumNormLapMatrix G) k.rev := by
  have heq := averagedLayerMatrix_eq_one_sub_smul_sumNormLapMatrix G hm
  have hc : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  rw [symmEigenvalue_congr heq (isSymm_averagedLayerMatrix G)
    (isSymm_one_sub_smul (isSymm_sumNormLapMatrix G) (1 / (m : ℝ))) k,
    symmEigenvalue_one_sub_smul_of_nonneg (isSymm_sumNormLapMatrix G) hc k]

/-- When `0 < m`, all layers `G k` are connected, and `2 ≤ n`, the largest ascending eigenvalue
of `averagedLayerMatrix G` equals `1`. -/
theorem symmEigenvalue_last_averagedLayerMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n) :
    symmEigenvalue (isSymm_averagedLayerMatrix G) ⟨n - 1, by omega⟩ = 1 := by
  rw [symmEigenvalue_averagedLayerMatrix_eq G hm]
  have hrev : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hrev, symmEigenvalue_zero_sumNormLapMatrix hm hG hn, mul_zero, sub_zero]

/-- When `0 < m`, all layers `G k` are connected, and `2 ≤ n`, every ascending eigenvalue of
`averagedLayerMatrix G` at an index `k ≠ n - 1` is strictly less than `1`. -/
theorem symmEigenvalue_averagedLayerMatrix_lt_one_of_ne_last {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n)
    {k : Fin n} (hk : k ≠ ⟨n - 1, by omega⟩) :
    symmEigenvalue (isSymm_averagedLayerMatrix G) k < 1 := by
  rw [symmEigenvalue_averagedLayerMatrix_eq G hm]
  have hrev_ne : k.rev ≠ ⟨0, by omega⟩ := fun h ↦ hk <| Fin.ext <| by
    have hval := congrArg Fin.val h
    simp only [Fin.val_rev] at hval ⊢
    have := k.isLt
    omega
  have hpos := symmEigenvalue_pos_sumNormLapMatrix_of_ne_zero hm hG hn hrev_ne
  have hm_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  linarith [mul_pos hm_pos hpos]

/-- When `0 < m`, all layers `G k` are connected, and `2 ≤ n`, the dominant eigenvalue `1` of
`averagedLayerMatrix G` has algebraic multiplicity `1` in `(averagedLayerMatrix G).charpoly`. -/
theorem rootMultiplicity_one_charpoly_averagedLayerMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n) :
    Polynomial.rootMultiplicity 1 (averagedLayerMatrix G).charpoly = 1 := by
  classical
  have hCH : (averagedLayerMatrix G).IsHermitian := isHermitian_averagedLayerMatrix G
  rw [← Polynomial.count_roots, hCH.roots_charpoly_eq_eigenvalues₀]
  have hcomp : (RCLike.ofReal : ℝ → ℝ) ∘ hCH.eigenvalues₀ = hCH.eigenvalues₀ := rfl
  rw [hcomp, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  let z₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  have hfilt :
      Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) ↦ (1 : ℝ) = hCH.eigenvalues₀ j) =
        {z₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ← hCH.eigenvaluesInc_rev_eq_eigenvalues₀]
    let k : Fin n := (Fin.cast (Fintype.card_fin n) j).rev
    have hjk : hCH.eigenvaluesInc j.rev = symmEigenvalue (isSymm_averagedLayerMatrix G) k := by
      rw [symmEigenvalue_def,
        Matrix.IsHermitian.eigenvaluesInc_congr rfl
          (Matrix.isHermitian_iff_isSymm.mpr (isSymm_averagedLayerMatrix G)) hCH]
      exact congrArg hCH.eigenvaluesInc (Fin.ext (by simp [k]))
    rw [hjk]
    refine ⟨fun heq ↦ ?_, fun hj ↦ ?_⟩
    · by_contra hj
      have hk_ne : k ≠ ⟨n - 1, by omega⟩ := fun hk ↦ hj <| Fin.ext <| by
        have hval := congrArg Fin.val hk
        simp only [k, Fin.val_rev, Fin.val_cast, z₀] at hval ⊢
        have := j.isLt
        simp only [Fintype.card_fin] at this
        omega
      exact (symmEigenvalue_averagedLayerMatrix_lt_one_of_ne_last hm hG hn hk_ne).ne' heq
    · subst hj
      have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by simp [k, z₀])
      rw [hk_eq, symmEigenvalue_last_averagedLayerMatrix hm hG hn]
  rw [hfilt, Finset.card_singleton]

/-- When `0 < m`, all layers `G k` are connected, and `2 ≤ n`, the smallest ascending eigenvalue
of `averagedLayerMatrix G` is bounded below by `-1 / (n - 1)`. -/
theorem symmEigenvalue_zero_averagedLayerMatrix_ge {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 2 ≤ n) :
    -(1 / ((n : ℝ) - 1)) ≤ symmEigenvalue (isSymm_averagedLayerMatrix G) ⟨0, by omega⟩ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [symmEigenvalue_averagedLayerMatrix_eq G hm]
  have hrev : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ :=
    Fin.ext (by simp)
  rw [hrev]
  have hle := symmEigenvalue_last_sumNormLapMatrix_le hG hn
  have hm_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hmul : (1 / (m : ℝ)) * symmEigenvalue (isSymm_sumNormLapMatrix G) ⟨n - 1, by omega⟩ ≤
      (n : ℝ) / ((n : ℝ) - 1) := by
    calc (1 / (m : ℝ)) * symmEigenvalue (isSymm_sumNormLapMatrix G) ⟨n - 1, by omega⟩
        ≤ (1 / (m : ℝ)) * ((m : ℝ) * ((n : ℝ) / ((n : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hle hm_nonneg
      _ = (n : ℝ) / ((n : ℝ) - 1) := by rw [← mul_assoc, one_div_mul_cancel hm', one_mul]
  have hid : 1 - (n : ℝ) / ((n : ℝ) - 1) = -(1 / ((n : ℝ) - 1)) := by field_simp; ring
  linarith

/-- When `0 < m`, all layers `G k` are connected, and `3 ≤ n`, the smallest ascending eigenvalue
of `averagedLayerMatrix G` is strictly greater than `-1`. -/
theorem neg_one_lt_symmEigenvalue_zero_averagedLayerMatrix {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n) :
    -1 < symmEigenvalue (isSymm_averagedLayerMatrix G) ⟨0, by omega⟩ := by
  have hge := symmEigenvalue_zero_averagedLayerMatrix_ge hm hG (by omega : 2 ≤ n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (1 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdiv : 1 / ((n : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr hpos
  linarith

/-- **Strict spectral gap of `averagedLayerMatrix G`**: when `0 < m`, all layers `G k` are
connected, and `3 ≤ n`, every ascending eigenvalue of `averagedLayerMatrix G` except the last one
has absolute value strictly less than `1`. -/
theorem abs_symmEigenvalue_averagedLayerMatrix_lt_one {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n)
    {k : Fin n} (hk : k ≠ ⟨n - 1, by omega⟩) :
    |symmEigenvalue (isSymm_averagedLayerMatrix G) k| < 1 := by
  rw [abs_lt]
  refine ⟨?_, symmEigenvalue_averagedLayerMatrix_lt_one_of_ne_last hm hG (by omega) hk⟩
  exact (neg_one_lt_symmEigenvalue_zero_averagedLayerMatrix hm hG hn).trans_le
    (symmEigenvalue_mono (isSymm_averagedLayerMatrix G)
      (show (⟨0, by omega⟩ : Fin n) ≤ k from Nat.zero_le k.val))

end SummedLaplacians

/-! ### 2. Matrix Power Convergence -/

section MatrixPowerConvergence

/-- When `0 < m`, all social layers `G k` are connected, and `3 ≤ n`, the powers
`averagedLayerMatrix G ^ t` converge as `t → ∞` to `(1 / n) • J`, where `J` is the `n × n`
all-ones matrix. -/
theorem tendsto_averagedLayerMatrix_pow {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n) :
    Filter.Tendsto (fun t : ℕ ↦ averagedLayerMatrix G ^ t) Filter.atTop
      (nhds ((1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ))) :=
  tendsto_pow_const_of_symmEigenvalue_one (by omega)
    (isSymm_averagedLayerMatrix G)
    (averagedLayerMatrix_mulVec_one G hm)
    (symmEigenvalue_last_averagedLayerMatrix hm hG (by omega))
    fun _ hk ↦ abs_symmEigenvalue_averagedLayerMatrix_lt_one hm hG hn hk

/-- Right-multiplying `layerTransitionMatrix H` by the `n × n` all-ones matrix yields the
all-ones matrix. -/
theorem layerTransitionMatrix_mul_ones {n : ℕ} (H : SimpleGraph (Fin n)) :
    layerTransitionMatrix H * Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) =
      Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) := by
  ext i ℓ
  have h1 := congrFun (layerTransitionMatrix_mulVec_one H) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1

/-- When `0 < m`, all social layers `G k` are connected, and `3 ≤ n`, left-multiplying
`averagedLayerMatrix G ^ s` by `layerTransitionMatrix (G j)` converges as `s → ∞` to
`(1 / n) • J`. -/
theorem tendsto_layerTransitionMatrix_mul_averagedLayerMatrix_pow {m n : ℕ}
    {G : Fin m → SimpleGraph (Fin n)} (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n)
    (j : Fin m) :
    Filter.Tendsto (fun s : ℕ ↦ layerTransitionMatrix (G j) * averagedLayerMatrix G ^ s)
      Filter.atTop (nhds ((1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ))) := by
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ layerTransitionMatrix (G j) * M) :=
    continuous_const.mul continuous_id
  have hlim := (hcont.tendsto _).comp (tendsto_averagedLayerMatrix_pow hm hG hn)
  have heq : layerTransitionMatrix (G j) *
      ((1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) =
      (1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ) := by
    rw [Algebra.mul_smul_comm, layerTransitionMatrix_mul_ones]
  rwa [heq] at hlim

/-- When `0 < m`, all social layers `G k` are connected, and `3 ≤ n`, the rescaled powers
`((1 / m) ^ t) • (multilayerBlockMatrix G ^ t)` of the `mn × mn` block operator converge as
`t → ∞` to `(1 / (m * n)) • J`, where `J` is the `mn × mn` all-ones matrix. -/
theorem tendsto_smul_multilayerBlockMatrix_pow {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n) :
    Filter.Tendsto (fun t : ℕ ↦ ((1 / (m : ℝ)) ^ t) • (multilayerBlockMatrix G ^ t))
      Filter.atTop (nhds ((1 / ((m : ℝ) * (n : ℝ))) • Matrix.of fun _ _ : Fin m × Fin n ↦ (1 : ℝ)))
    := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  let Φ : (Fin m → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
    fun F ↦ Matrix.of fun p q ↦ (1 / (m : ℝ)) * F p.1 p.2 q.2
  have hΦ : Continuous Φ :=
    continuous_matrix fun p q ↦
      continuous_const.mul ((continuous_apply p.1).matrix_elem p.2 q.2)
  have hF : Filter.Tendsto
      (fun s : ℕ ↦ fun j : Fin m ↦ layerTransitionMatrix (G j) * averagedLayerMatrix G ^ s)
      Filter.atTop
      (nhds (fun _ : Fin m ↦ (1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ))) :=
    tendsto_pi_nhds.mpr fun j ↦
      tendsto_layerTransitionMatrix_mul_averagedLayerMatrix_pow hm hG hn j
  have hlim := (hΦ.tendsto _).comp hF
  have htarget : Φ (fun _ : Fin m ↦ (1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) =
      (1 / ((m : ℝ) * (n : ℝ))) • Matrix.of fun _ _ : Fin m × Fin n ↦ (1 : ℝ) := by
    ext p q
    simp only [Φ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
    ring
  rw [htarget] at hlim
  refine hlim.congr fun s ↦ ?_
  ext p q
  rw [Function.comp_apply, smul_multilayerBlockMatrix_pow_succ_apply]
  simp [Φ]

end MatrixPowerConvergence

/-! ### 3. Main Convergence Theorem and Asymptotic Corollaries -/

section MainConvergence

private lemma ones_mulVec_apply {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) (i : ι) :
    (((c • Matrix.of fun _ _ : ι ↦ (1 : ℝ)) *ᵥ v) i) = c * ∑ ℓ : ι, v ℓ := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- **Convergence of the multilayer garbage disposal game**: when every social graph `G k` across
all layers is connected and has at least three agents (`3 ≤ n`), the garbage amount
`multilayerOrbit G x₀ t j i` of every agent `i` on every layer `j` converges as `t → ∞` to the
initial average `(1 / (m * n)) * ∑ k, ∑ ℓ, x₀ k ℓ` across all layers and agents. -/
theorem tendsto_multilayerOrbit {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n) (x₀ : Fin m → Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    Filter.Tendsto (fun t : ℕ ↦ multilayerOrbit G x₀ t j i) Filter.atTop
      (nhds ((1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ)) := by
  have hm : 0 < m := Fin.pos j
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hcont : Continuous
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M *ᵥ layerAverage x₀) i) :=
    (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
  have hlim := (hcont.tendsto _).comp
    (tendsto_layerTransitionMatrix_mul_averagedLayerMatrix_pow hm hG hn j)
  have hval : (((1 / (n : ℝ)) • Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ layerAverage x₀) i =
      (1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ := by
    rw [ones_mulVec_apply]
    have hsum : ∑ ℓ : Fin n, layerAverage x₀ ℓ =
        (1 / (m : ℝ)) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ := by
      have hsa := sum_layerAverage hm x₀
      calc
        ∑ ℓ : Fin n, layerAverage x₀ ℓ
          = (1 / (m : ℝ)) * ((m : ℝ) * ∑ ℓ : Fin n, layerAverage x₀ ℓ) := by
              rw [← mul_assoc, one_div_mul_cancel hm', one_mul]
        _ = (1 / (m : ℝ)) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ := by rw [hsa]
    rw [hsum]
    ring
  rw [Function.comp_def] at hlim
  simp_rw [← multilayerOrbit_succ_eq_layerTransitionMatrix_mul_averagedLayerMatrix_pow G x₀ _ j]
    at hlim
  rwa [hval] at hlim

/-- Pointwise trajectory convergence: any trajectory `x` satisfying `IsMultilayerTrajectory G x`
on connected social graphs `G k` of order `3 ≤ n` converges in every layer `j` and agent `i` to
`(1 / (m * n)) * ∑ k, ∑ ℓ, x 0 k ℓ`. -/
theorem IsMultilayerTrajectory.tendsto {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n) {x : ℕ → Fin m → Fin n → ℝ}
    (hx : IsMultilayerTrajectory G x) (j : Fin m) (i : Fin n) :
    Filter.Tendsto (fun t : ℕ ↦ x t j i) Filter.atTop
      (nhds ((1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x 0 k ℓ)) :=
  (tendsto_multilayerOrbit hG hn (x 0) j i).congr fun t ↦
    congrFun (congrFun (hx.eq_multilayerOrbit t).symm j) i

/-- When `0 < m`, all layers `G k` are connected, and `3 ≤ n`, the cross-layer average garbage
`layerAverage (multilayerOrbit G x₀ t) i` of agent `i` converges as `t → ∞` to the global initial
average `(1 / (m * n)) * ∑ k, ∑ ℓ, x₀ k ℓ`. -/
theorem tendsto_layerAverage_multilayerOrbit {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n)
    (x₀ : Fin m → Fin n → ℝ) (i : Fin n) :
    Filter.Tendsto (fun t : ℕ ↦ layerAverage (multilayerOrbit G x₀ t) i) Filter.atTop
      (nhds ((1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp_rw [layerAverage_def]
  have hsum : Filter.Tendsto (fun t : ℕ ↦ ∑ j : Fin m, multilayerOrbit G x₀ t j i) Filter.atTop
      (nhds (∑ _ : Fin m, ((1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ))) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_multilayerOrbit hG hn x₀ j i
  have hmul := hsum.const_mul (1 / (m : ℝ))
  have hconst : (1 / (m : ℝ)) *
      (∑ _ : Fin m, ((1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ)) =
      (1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hm', one_mul]
  rwa [hconst] at hmul

/-- When `0 < m`, all layers `G k` are connected, and `3 ≤ n`, the total garbage
`∑ j : Fin m, multilayerOrbit G x₀ t j i` of agent `i` across all `m` layers converges as `t → ∞`
to the per-agent average `(1 / n) * ∑ ℓ : Fin n, ∑ j : Fin m, x₀ j ℓ` of initial total garbage. -/
theorem tendsto_sum_layers_multilayerOrbit {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n)
    (x₀ : Fin m → Fin n → ℝ) (i : Fin n) :
    Filter.Tendsto (fun t : ℕ ↦ ∑ j : Fin m, multilayerOrbit G x₀ t j i) Filter.atTop
      (nhds ((1 / (n : ℝ)) * ∑ ℓ : Fin n, ∑ j : Fin m, x₀ j ℓ)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : Filter.Tendsto (fun t : ℕ ↦ ∑ j : Fin m, multilayerOrbit G x₀ t j i) Filter.atTop
      (nhds (∑ _ : Fin m, ((1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ))) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_multilayerOrbit hG hn x₀ j i
  have hconst : (∑ _ : Fin m, ((1 / ((m : ℝ) * (n : ℝ))) * ∑ k : Fin m, ∑ ℓ : Fin n, x₀ k ℓ)) =
      (1 / (n : ℝ)) * ∑ ℓ : Fin n, ∑ j : Fin m, x₀ j ℓ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
    field_simp
  rwa [hconst] at hsum

/-- **Characterization of winners in the multilayer garbage disposal game**: when `0 < m`, all
layers `G k` are connected, and `3 ≤ n`, agent `i` eventually reduces their total garbage strictly
below their initial total by a uniform positive margin `δ > 0` if and only if their initial total
garbage `∑ j, x₀ j i` strictly exceeds the population average `(1 / n) * ∑ ℓ, ∑ j, x₀ j ℓ`. -/
theorem exists_pos_eventually_sum_layers_le_sub_iff {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n)
    (x₀ : Fin m → Fin n → ℝ) (i : Fin n) :
    (∃ δ > 0, ∀ᶠ t in Filter.atTop,
        ∑ j : Fin m, multilayerOrbit G x₀ t j i ≤ (∑ j : Fin m, x₀ j i) - δ) ↔
      (1 / (n : ℝ)) * (∑ ℓ : Fin n, ∑ j : Fin m, x₀ j ℓ) < ∑ j : Fin m, x₀ j i := by
  have htend := tendsto_sum_layers_multilayerOrbit hm hG hn x₀ i
  set L := (1 / (n : ℝ)) * (∑ ℓ : Fin n, ∑ j : Fin m, x₀ j ℓ)
  set S₀ := ∑ j : Fin m, x₀ j i
  constructor
  · rintro ⟨δ, hδ, hev⟩
    have hle : L ≤ S₀ - δ := le_of_tendsto htend hev
    linarith
  · intro hlt
    refine ⟨(S₀ - L) / 2, by linarith, ?_⟩
    have hlt' : L < S₀ - (S₀ - L) / 2 := by linarith
    exact (htend.eventually (gt_mem_nhds hlt')).mono fun _ ht ↦ ht.le

/-- If agent `i`'s initial total garbage strictly exceeds the population average total garbage,
then for all sufficiently large times `t`, agent `i`'s total garbage is strictly less than their
initial total garbage. -/
theorem eventually_sum_layers_lt_initial {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n)
    (x₀ : Fin m → Fin n → ℝ) (i : Fin n)
    (hwinner : (1 / (n : ℝ)) * (∑ ℓ : Fin n, ∑ j : Fin m, x₀ j ℓ) < ∑ j : Fin m, x₀ j i) :
    ∀ᶠ t in Filter.atTop, ∑ j : Fin m, multilayerOrbit G x₀ t j i < ∑ j : Fin m, x₀ j i := by
  obtain ⟨δ, hδ, hev⟩ := (exists_pos_eventually_sum_layers_le_sub_iff hm hG hn x₀ i).mpr hwinner
  exact hev.mono fun _ ht ↦ by linarith

/-- **Characterization of losers in the multilayer garbage disposal game**: when `0 < m`, all
layers `G k` are connected, and `3 ≤ n`, agent `i` eventually accumulates at least `δ > 0` more
total garbage than their initial total if and only if their initial total garbage `∑ j, x₀ j i` is
strictly below the population average `(1 / n) * ∑ ℓ, ∑ j, x₀ j ℓ`. -/
theorem exists_pos_eventually_add_le_sum_layers_iff {m n : ℕ} {G : Fin m → SimpleGraph (Fin n)}
    (hm : 0 < m) (hG : ∀ k, (G k).Connected) (hn : 3 ≤ n)
    (x₀ : Fin m → Fin n → ℝ) (i : Fin n) :
    (∃ δ > 0, ∀ᶠ t in Filter.atTop,
        (∑ j : Fin m, x₀ j i) + δ ≤ ∑ j : Fin m, multilayerOrbit G x₀ t j i) ↔
      ∑ j : Fin m, x₀ j i < (1 / (n : ℝ)) * (∑ ℓ : Fin n, ∑ j : Fin m, x₀ j ℓ) := by
  have htend := tendsto_sum_layers_multilayerOrbit hm hG hn x₀ i
  set L := (1 / (n : ℝ)) * (∑ ℓ : Fin n, ∑ j : Fin m, x₀ j ℓ)
  set S₀ := ∑ j : Fin m, x₀ j i
  constructor
  · rintro ⟨δ, hδ, hev⟩
    have hge : S₀ + δ ≤ L := ge_of_tendsto htend hev
    linarith
  · intro hlt
    refine ⟨(L - S₀) / 2, by linarith, ?_⟩
    have hgt' : S₀ + (L - S₀) / 2 < L := by linarith
    exact (htend.eventually (lt_mem_nhds hgt')).mono fun _ ht ↦ ht.le

/-- **Single-layer garbage disposal convergence**: on a connected social graph `H` with `3 ≤ n`
agents, the time-homogeneous single-layer orbit driven by `layerTransitionMatrix H` converges for
every agent `i` to the initial average `(1 / n) * ∑ ℓ, x₀ ℓ`. -/
theorem tendsto_singleLayerOrbit_layerTransitionMatrix {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : H.Connected) (hn : 3 ≤ n) (x₀ : Fin n → ℝ) (i : Fin n) :
    Filter.Tendsto (fun t : ℕ ↦ singleLayerOrbit (fun _ ↦ layerTransitionMatrix H) x₀ t i)
      Filter.atTop (nhds ((1 / (n : ℝ)) * ∑ ℓ : Fin n, x₀ ℓ)) := by
  let G : Fin 1 → SimpleGraph (Fin n) := fun _ ↦ H
  let y₀ : Fin 1 → Fin n → ℝ := fun _ ↦ x₀
  have htend := tendsto_multilayerOrbit (G := G) (fun _ ↦ hH) hn y₀ 0 i
  have heq_lim : (1 / (((1 : ℕ) : ℝ) * (n : ℝ))) * ∑ k : Fin 1, ∑ ℓ : Fin n, y₀ k ℓ =
      (1 / (n : ℝ)) * ∑ ℓ : Fin n, x₀ ℓ := by simp [y₀]
  rw [heq_lim] at htend
  exact htend.congr fun t ↦
    by simpa [G, y₀] using congrFun (multilayerOrbit_fin_one_eq_singleLayerOrbit G y₀ t) i

end MainConvergence

/-! ### 4. Concrete Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Path social graph $P_3$ on three agents `Fin 3`, with edges `{0, 1}` and `{1, 2}`. -/
def pathGraphFinThree : SimpleGraph (Fin 3) where
  Adj u v :=
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
      (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- The path graph `pathGraphFinThree` on `Fin 3` is connected. -/
theorem connected_pathGraphFinThree : pathGraphFinThree.Connected := by
  have hreach1 : ∀ u : Fin 3, pathGraphFinThree.Reachable u 1 := fun u ↦ by
    fin_cases u
    · exact SimpleGraph.Adj.reachable (by simp [pathGraphFinThree])
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (by simp [pathGraphFinThree])
  exact ⟨fun u v ↦ (hreach1 u).trans (hreach1 v).symm⟩

/-- Two-layer, three-agent social network with distinct connected topologies: layer `0` is the
path graph `pathGraphFinThree` ($P_3$) and layer `1` is the complete graph `⊤` ($K_3$). -/
def twoLayerThreeAgentGraphs : Fin 2 → SimpleGraph (Fin 3)
  | 0 => pathGraphFinThree
  | 1 => ⊤

/-- Explicit nonnegative initial garbage profile across two layers and three agents:
layer `0` carries `(6, 0, 0)` and layer `1` carries `(6, 3, 3)` (total garbage `18`, population
average total `6`, and global layer-agent average `3`). -/
def twoLayerThreeAgentInitial : Fin 2 → Fin 3 → ℝ
  | 0 => ![6, 0, 0]
  | 1 => ![6, 3, 3]

/-- **Intended-domain non-vacuity witness (`m = 2`, `n = 3`)**: the two social layers
`twoLayerThreeAgentGraphs 0 = P_3` and `twoLayerThreeAgentGraphs 1 = K_3` are distinct and
connected, the initial profile `twoLayerThreeAgentInitial` is entrywise nonnegative, every
layer-agent garbage trajectory converges to `3`, and agent `0` (initial total `12 > 6`) is a
strict winner who eventually holds at least `δ > 0` less total garbage than initially. -/
theorem nonvacuity_twoLayerThreeAgent :
    twoLayerThreeAgentGraphs 0 ≠ twoLayerThreeAgentGraphs 1 ∧
      (∀ k : Fin 2, (twoLayerThreeAgentGraphs k).Connected) ∧
      (∀ j : Fin 2, ∀ i : Fin 3, 0 ≤ twoLayerThreeAgentInitial j i) ∧
      (∀ j : Fin 2, ∀ i : Fin 3,
        Filter.Tendsto
          (fun t : ℕ ↦ multilayerOrbit twoLayerThreeAgentGraphs twoLayerThreeAgentInitial t j i)
          Filter.atTop (nhds 3)) ∧
      ∃ δ > 0, ∀ᶠ t in Filter.atTop,
        ∑ j : Fin 2, multilayerOrbit twoLayerThreeAgentGraphs twoLayerThreeAgentInitial t j 0 ≤
          (∑ j : Fin 2, twoLayerThreeAgentInitial j 0) - δ := by
  have hdist : twoLayerThreeAgentGraphs 0 ≠ twoLayerThreeAgentGraphs 1 := fun heq ↦ by
    have hadj : (twoLayerThreeAgentGraphs 0).Adj 0 2 := by
      rw [heq]; change (⊤ : SimpleGraph (Fin 3)).Adj 0 2; decide
    change pathGraphFinThree.Adj 0 2 at hadj
    simp [pathGraphFinThree] at hadj
  have hconn : ∀ k : Fin 2, (twoLayerThreeAgentGraphs k).Connected := fun k ↦ by
    fin_cases k
    · exact connected_pathGraphFinThree
    · exact SimpleGraph.connected_top
  have hnonneg : ∀ j : Fin 2, ∀ i : Fin 3, 0 ≤ twoLayerThreeAgentInitial j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> norm_num [twoLayerThreeAgentInitial]
  have hsum_all : (∑ k : Fin 2, ∑ ℓ : Fin 3, twoLayerThreeAgentInitial k ℓ) = 18 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [twoLayerThreeAgentInitial]
  have htend : ∀ j : Fin 2, ∀ i : Fin 3,
      Filter.Tendsto
        (fun t : ℕ ↦ multilayerOrbit twoLayerThreeAgentGraphs twoLayerThreeAgentInitial t j i)
        Filter.atTop (nhds 3) := fun j i ↦ by
    have h := tendsto_multilayerOrbit hconn (by decide : 3 ≤ 3) twoLayerThreeAgentInitial j i
    have hlim : (1 / (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))) *
        (∑ k : Fin 2, ∑ ℓ : Fin 3, twoLayerThreeAgentInitial k ℓ) = 3 := by
      rw [hsum_all]; norm_num
    rwa [hlim] at h
  have hwin : ∃ δ > 0, ∀ᶠ t in Filter.atTop,
      ∑ j : Fin 2, multilayerOrbit twoLayerThreeAgentGraphs twoLayerThreeAgentInitial t j 0 ≤
        (∑ j : Fin 2, twoLayerThreeAgentInitial j 0) - δ := by
    rw [exists_pos_eventually_sum_layers_le_sub_iff (by decide : 0 < 2) hconn (by decide : 3 ≤ 3),
      Finset.sum_comm, hsum_all, Fin.sum_univ_two]
    norm_num [twoLayerThreeAgentInitial]
  exact ⟨hdist, hconn, hnonneg, htend, hwin⟩

/-- **Sharpness of the `3 ≤ n` hypothesis**: on `n = 2` agents with a single connected social
layer `G 0 = ⊤` ($K_2$) and nonnegative initial profile `x₀ 0 = ![1, 0]`, every step swaps the two
agents' garbage amounts (`1, 0, 1, 0, ...`), so `multilayerOrbit G x₀ t 0 0` does not converge to
the initial average `1 / 2`. -/
theorem not_tendsto_multilayerOrbit_fin_two_top :
    let G : Fin 1 → SimpleGraph (Fin 2) := fun _ ↦ ⊤
    let x₀ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    (∀ k : Fin 1, (G k).Connected) ∧
      ¬ Filter.Tendsto (fun t : ℕ ↦ multilayerOrbit G x₀ t 0 0) Filter.atTop
          (nhds ((1 / ((1 : ℝ) * (2 : ℝ))) * ∑ k : Fin 1, ∑ ℓ : Fin 2, x₀ k ℓ)) := by
  intro G x₀
  refine ⟨fun _ ↦ SimpleGraph.connected_top, ?_⟩
  classical
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have hnbhd0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have hnbhd1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  have hstep : ∀ a b : ℝ, multilayerStep G (fun _ ↦ ![a, b]) 0 = ![b, a] := fun a b ↦ by
    ext i; fin_cases i
    · rw [multilayerStep_fin_one]
      change a * (1 - (((⊤ : SimpleGraph (Fin 2)).neighborFinset 0).card : ℝ) /
          (((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ))) +
        (1 / (((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ))) *
          ∑ ℓ ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0, (![a, b] : Fin 2 → ℝ) ℓ = b
      rw [hedge, hnbhd0]; norm_num
    · rw [multilayerStep_fin_one]
      change b * (1 - (((⊤ : SimpleGraph (Fin 2)).neighborFinset 1).card : ℝ) /
          (((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ))) +
        (1 / (((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ))) *
          ∑ ℓ ∈ (⊤ : SimpleGraph (Fin 2)).neighborFinset 1, (![a, b] : Fin 2 → ℝ) ℓ = a
      rw [hedge, hnbhd1]; norm_num
  have horbit : ∀ s : ℕ,
      multilayerOrbit G x₀ (2 * s) 0 = ![1, 0] ∧
        multilayerOrbit G x₀ (2 * s + 1) 0 = ![0, 1] := fun s ↦ by
    induction s with
    | zero => exact ⟨rfl, by simpa [x₀] using hstep 1 0⟩
    | succ s ih =>
      have h1 : multilayerOrbit G x₀ (2 * s + 2) 0 = ![1, 0] := by
        have hprev : multilayerOrbit G x₀ (2 * s + 1) = fun _ ↦ ![0, 1] :=
          funext fun k ↦ Subsingleton.elim k 0 ▸ ih.2
        rw [show 2 * s + 2 = (2 * s + 1) + 1 from rfl, multilayerOrbit_succ, hprev, hstep]
      have h2 : multilayerOrbit G x₀ (2 * (s + 1) + 1) 0 = ![0, 1] := by
        have hprev : multilayerOrbit G x₀ (2 * s + 2) = fun _ ↦ ![1, 0] :=
          funext fun k ↦ Subsingleton.elim k 0 ▸ h1
        rw [show 2 * (s + 1) + 1 = (2 * s + 2) + 1 from by omega, multilayerOrbit_succ, hprev,
          hstep]
      exact ⟨by simpa [Nat.mul_succ] using h1, h2⟩
  intro htend
  have hmul2 : Filter.Tendsto (fun s : ℕ ↦ 2 * s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun s hs ↦ by omega⟩
  have heven := htend.comp hmul2
  have hconst1 : (fun s : ℕ ↦ multilayerOrbit G x₀ (2 * s) 0 0) = fun _ ↦ (1 : ℝ) :=
    funext fun s ↦ by rw [(horbit s).1]; rfl
  rw [Function.comp_def, hconst1] at heven
  have heq := tendsto_nhds_unique heven tendsto_const_nhds
  rw [Fin.sum_univ_one, Fin.sum_univ_two] at heq
  norm_num [x₀] at heq

/-- Disconnected social graph on three agents `Fin 3` with single edge `{1, 2}` and isolated
agent `0`. -/
def isolatedZeroGraphFinThree : SimpleGraph (Fin 3) where
  Adj u v := (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidability of adjacency in `isolatedZeroGraphFinThree`. -/
instance instDecidableRelIsolatedZeroGraphFinThreeAdj :
    DecidableRel isolatedZeroGraphFinThree.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)))

/-- **Sharpness of the connectedness hypothesis**: on `n = 3` agents with the disconnected social
layer `G 0 = isolatedZeroGraphFinThree` (which has positive edge count `|E| = 1` via `{1, 2}` and
isolated agent `0`) and nonnegative initial profile `x₀ 0 = ![3, 0, 0]`, agent `0` has empty
neighborhood so `multilayerOrbit G x₀ t 0 0 = 3` for all `t`, and therefore does not converge to
the global initial average `1`. -/
theorem not_tendsto_multilayerOrbit_fin_three_disconnected :
    let G : Fin 1 → SimpleGraph (Fin 3) := fun _ ↦ isolatedZeroGraphFinThree
    let x₀ : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![3, 0, 0]
    ¬ isolatedZeroGraphFinThree.Connected ∧
      0 < isolatedZeroGraphFinThree.edgeFinset.card ∧
      ¬ Filter.Tendsto (fun t : ℕ ↦ multilayerOrbit G x₀ t 0 0) Filter.atTop
          (nhds ((1 / ((1 : ℝ) * (3 : ℝ))) * ∑ k : Fin 1, ∑ ℓ : Fin 3, x₀ k ℓ)) := by
  intro G x₀
  have hedge : isolatedZeroGraphFinThree.edgeFinset.card = 1 := by decide
  have hnbhd0 : isolatedZeroGraphFinThree.neighborFinset 0 = ∅ := by decide
  refine ⟨fun hconn ↦ ?_, by omega, ?_⟩
  · have hle := Connected.sub_one_le_card_edgeFinset hconn
    omega
  · have horbit0 : ∀ t : ℕ, multilayerOrbit G x₀ t 0 0 = 3 := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [multilayerOrbit_succ, multilayerStep_fin_one]
        change multilayerOrbit G x₀ t 0 0 *
            (1 - ((isolatedZeroGraphFinThree.neighborFinset 0).card : ℝ) /
              (isolatedZeroGraphFinThree.edgeFinset.card : ℝ)) +
          (1 / (isolatedZeroGraphFinThree.edgeFinset.card : ℝ)) *
            ∑ ℓ ∈ isolatedZeroGraphFinThree.neighborFinset 0, multilayerOrbit G x₀ t 0 ℓ = 3
        rw [ih, hedge, hnbhd0]
        norm_num
    intro htend
    have hconst3 : (fun t : ℕ ↦ multilayerOrbit G x₀ t 0 0) = fun _ ↦ (3 : ℝ) :=
      funext horbit0
    rw [hconst3] at htend
    have heq := tendsto_nhds_unique htend tendsto_const_nhds
    rw [Fin.sum_univ_one, Fin.sum_univ_three] at heq
    norm_num [x₀] at heq

end Witnesses

end Papers.arxiv_2412_15942
