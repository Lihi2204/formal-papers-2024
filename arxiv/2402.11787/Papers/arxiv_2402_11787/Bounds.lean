module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, "Spherical two-distance sets
   and graph eigenvalues", arXiv:2402.11787, https://arxiv.org/abs/2402.11787. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11787.BoundsSetup
public import Papers.arxiv_2402_11787.Preliminaries
public import Papers.arxiv_2402_11787.SphericalCodes

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Papers.arxiv_2402_11787.AlphaGraph

/-!
# Extremal Bounds on Spherical Two-Distance Sets

This module formalizes Section 5 of Jiang Zhou's paper *Spherical two-distance sets and graph
eigenvalues* (`arXiv:2402.11787`), establishing upper and lower bounds on the maximum size
`N_{α,β}(d)` of a spherical `{α, β}`-code in `ℝᵈ` via spectral properties of the associated
`α`-graph.

## Main declarations

* `theorem_5_1`: for `μ > 1`, bounds `max_{((1 - β)/(α - β) = μ)} N_{α,β}(d)` between the
  `𝒢_{μ, d+1} \ {K_{d+1}}` quotient-replicate construction and `(d + 1)` times the maximum
  vertex-to-rank ratio over `𝒢_{μ, d+1}`.
* `maxSphericalCodeSize_eq_max_spectral`: expresses `N_{α,β}(d)` as
  `max (N(d, (α - β)/(-β), μ)) (N*(d + 1, (α - β)/(-β), μ))`.
* `localStructureBound`, `theorem_5_2`: bounds `N_{α,β}(d)` via the local neighborhood bound
  `f(α, β, d)` and compares `f(α, β, d)` with `N_{α₀, β₀}(d)`.
* `theorem_5_3`: Turán-type upper bound on `N_{α,β}(d)` when `2 ≤ d` and
  `(α - β)/(-β) < 1 + 1 / (d - 1)`.
* `theorem_5_4`: iterative neighborhood/non-neighborhood upper bound `2^k * (d + 2 - k) - 1` when
  `(1 - β)/(α - β) > √(⌊(d + 2 - k)/2⌋ * ⌈(d + 2 - k)/2⌉)` for `k ≤ d + 1`.
* `octahedron_theorem_5_3_witness`, `octahedron_theorem_5_4_witness`: concrete non-vacuity
  witnesses on the regular octahedron in `ℝ³`.
-/

@[expose] public section

open Matrix
open scoped Finset InnerProductSpace

namespace Papers.arxiv_2402_11787

/-! ### 1. Embedding Spherical Codes into Higher Dimension and Spectral Rank Helpers -/

section Helpers

private lemma exists_isSphericalCode_embed_of_le {r d : ℕ} (hrd : r ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin r))} {α β : ℝ} (hS : IsSphericalCode S α β) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card = S.card ∧ IsSphericalCode T α β := by
  let f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
        if h : i.1 < r then x.ofLp ⟨i.1, h⟩ else 0
      map_add' := fun x y ↦ by
        ext i
        by_cases h : i.1 < r <;> simp [h]
      map_smul' := fun c x ↦ by
        ext i
        by_cases h : i.1 < r <;> simp [h] }
  let emb : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := f
      norm_map' := fun x ↦ by
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hfin :
              (∑ i : Fin d, ‖(f x).ofLp i‖ ^ 2) = ∑ j : Fin r, ‖x.ofLp j‖ ^ 2 := by
            have hsum_d :
                (∑ i : Fin d, ‖(f x).ofLp i‖ ^ 2) =
                  ∑ k ∈ Finset.range d,
                    if h : k < r then ‖x.ofLp ⟨k, h⟩‖ ^ 2 else 0 := by
              rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
                if h : k < r then ‖x.ofLp ⟨k, h⟩‖ ^ 2 else 0)]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [f]
              by_cases hkr : i.1 < r <;> simp [hkr]
            rw [hsum_d, ← Finset.sum_range_add_sum_Ico _ hrd]
            have hhi :
                ∑ k ∈ Finset.Ico r d, (if h : k < r then ‖x.ofLp ⟨k, h⟩‖ ^ 2 else 0) = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                have hge : r ≤ k := (Finset.mem_Ico.mp hk).1
                simp [not_lt.mpr hge]
            rw [hhi, add_zero, ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
              if h : j < r then ‖x.ofLp ⟨j, h⟩‖ ^ 2 else 0)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [j.2]
          simpa using hfin
        nlinarith [norm_nonneg x, norm_nonneg (f x)] }
  refine ⟨S.image emb, Finset.card_image_of_injective S emb.injective, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [emb.norm_map]
    exact hS.norm_eq_one hx
  · intro y₁ hy₁ y₂ hy₂ hne
    rw [Finset.mem_image] at hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := hy₂
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg emb h)
    rw [emb.inner_map_map]
    exact hS.inner_eq_or hx₁ hx₂ hxne

private lemma rank_pos_of_allOnes_mem_range {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hmem : allOnes (Fin n) ∈ Set.range M.mulVec) : 1 ≤ M.rank := by
  by_contra hlt
  have h0 : M.rank = 0 := by omega
  have hM0 : M = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    ext i j
    have hi : M.mulVecLin (Pi.single j 1) = 0 := by rw [h0]; rfl
    have hii := congrFun hi i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
      Matrix.col_apply, Pi.zero_apply] at hii
    exact hii
  rcases hmem with ⟨x, hx⟩
  rw [hM0, Matrix.zero_mulVec] at hx
  have h0x := congrFun hx ⟨0, hn⟩
  simp only [Pi.zero_apply, allOnes_apply] at h0x
  norm_num at h0x

private lemma card_pos_of_isInSpectralFamily {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {μ : ℝ} {r : ℕ} (hG : IsInSpectralFamily G μ r) :
    0 < n ∧ 1 ≤ (G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank := by
  rw [isInSpectralFamily_def] at hG
  have hpos : 0 < n := by
    obtain ⟨⟨i, hi⟩⟩ := hG.1.nonempty
    exact Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  exact ⟨hpos, rank_pos_of_allOnes_mem_range hpos _ hG.2.2.1⟩

private lemma rank_eq_card_of_neg_lt_minEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hmin : -μ < G.isHermitian_adjMatrix_real.minEigenvalue) :
    (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank = Fintype.card V := by
  let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hdot_pos : 0 < x ⬝ᵥ x := by
      rw [dotProduct]
      have hnn : ∀ i : V, 0 ≤ x i * x i := fun i ↦ mul_self_nonneg (x i)
      by_contra hle
      have hle0 : (∑ i : V, x i * x i) ≤ 0 := not_lt.mp hle
      have hsum0 : ∑ i : V, x i * x i = 0 :=
        le_antisymm hle0 (Finset.sum_nonneg fun i _ ↦ hnn i)
      have hzero : ∀ i ∈ (Finset.univ : Finset V), x i * x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hsum0
      apply hx0
      ext i
      exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))
    have hAx : G.adjMatrix ℝ *ᵥ x = (-μ) • x := by
      have h1 : G.adjMatrix ℝ *ᵥ x + μ • x = 0 := by
        simpa [M, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec] using hx
      exact eq_neg_of_add_eq_zero_left h1 |>.trans (neg_smul μ x).symm
    have hray : G.isHermitian_adjMatrix_real.minEigenvalue * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) :=
      G.isHermitian_adjMatrix_real.minEigenvalue_mul_dotProduct_le x
    rw [hAx, dotProduct_smul, smul_eq_mul] at hray
    nlinarith
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hrn
  exact hrn

private lemma floor_half_mul_ceil_half_mono {m n : ℕ} (hmn : m ≤ n) :
    (⌊(m : ℝ) / 2⌋ : ℝ) * (⌈(m : ℝ) / 2⌉ : ℝ) ≤
      (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ) := by
  have hfl : (⌊(m : ℝ) / 2⌋ : ℝ) ≤ (⌊(n : ℝ) / 2⌋ : ℝ) := by
    exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast hmn) (by norm_num))
  have hcl : (⌈(m : ℝ) / 2⌉ : ℝ) ≤ (⌈(n : ℝ) / 2⌉ : ℝ) := by
    exact_mod_cast Int.ceil_mono (div_le_div_of_nonneg_right (by exact_mod_cast hmn) (by norm_num))
  have hm1 : (0 : ℝ) ≤ ⌊(m : ℝ) / 2⌋ := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  have hm2 : (0 : ℝ) ≤ ⌈(m : ℝ) / 2⌉ := by
    exact_mod_cast Int.ceil_nonneg (by positivity)
  have hn1 : (0 : ℝ) ≤ ⌊(n : ℝ) / 2⌋ := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  exact mul_le_mul hfl hcl hm2 hn1

end Helpers

/-! ### 2. Theorem 5.1: Spectral Family Bounds for Fixed `μ > 1` -/

section Theorem51

private lemma completeGraph_isInSpectralFamily_one (d : ℕ) {μ : ℝ} (hμ : 1 < μ) :
    IsInSpectralFamily (SimpleGraph.completeGraph (Fin 1)) μ (d + 1) := by
  rw [isInSpectralFamily_def]
  have hconn : (SimpleGraph.completeGraph (Fin 1)).Connected :=
    SimpleGraph.Connected.of_subsingleton
  let M : Matrix (Fin 1) (Fin 1) ℝ :=
    (SimpleGraph.completeGraph (Fin 1)).adjMatrix ℝ + μ • 1
  have hM_eq : M = Matrix.diagonal (fun _ : Fin 1 ↦ μ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [M]
  have hM_psd : M.PosSemidef := by
    rw [hM_eq, Matrix.posSemidef_diagonal_iff]
    intro _
    linarith
  have hM_mem : allOnes (Fin 1) ∈ Set.range M.mulVec := by
    refine ⟨fun _ ↦ μ⁻¹, funext fun i ↦ ?_⟩
    fin_cases i
    simp [hM_eq, (zero_lt_one.trans hμ).ne']
  have hM_rank : M.rank ≤ d + 1 := by
    calc M.rank ≤ Fintype.card (Fin 1) := by simpa using M.rank_le_card_width
      _ = 1 := Fintype.card_fin 1
      _ ≤ d + 1 := Nat.le_add_left 1 d
  exact ⟨hconn, hM_psd, hM_mem, hM_rank⟩

private lemma exists_params_of_one_lt_mu {μ : ℝ} (hμ : 1 < μ) :
    ∃ α β : ℝ, -1 ≤ β ∧ β < α ∧ α < 1 ∧ β < 0 ∧ (1 - β) / (α - β) = μ := by
  refine ⟨2 / μ - 1, -1, le_rfl, ?_, ?_, by norm_num, ?_⟩
  · have hpos : 0 < 2 / μ := div_pos (by norm_num) (zero_lt_one.trans hμ)
    linarith
  · have hlt : 2 / μ < 2 := by
      rw [div_lt_iff₀ (zero_lt_one.trans hμ)]
      linarith
    linarith
  · have hμ0 : μ ≠ 0 := (zero_lt_one.trans hμ).ne'
    field_simp
    ring

private lemma exists_indepSet_two_disjointReplicatePlusComplete {d n k q : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {μ : ℝ} (hμ : 1 < μ) (hn_pos : 0 < n)
    (hnotK : IsEmpty (G ≃g SimpleGraph.completeGraph (Fin (d + 1))))
    (hk_pos : 1 ≤ k)
    (hkq : k * (G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank + q = d + 1) :
    ∃ I : Finset ((Fin k × Fin n) ⊕ Fin q),
      I.card = 2 ∧ (disjointReplicatePlusComplete G k q).IsIndepSet (I : Set _) := by
  let H := disjointReplicatePlusComplete G k q
  let VH := (Fin k × Fin n) ⊕ Fin q
  let rk := (G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank
  change k * rk + q = d + 1 at hkq
  by_cases hk2 : 2 ≤ k
  · let u : VH := Sum.inl (⟨0, hk_pos⟩, ⟨0, hn_pos⟩)
    let v : VH := Sum.inl (⟨1, hk2⟩, ⟨0, hn_pos⟩)
    have huv : u ≠ v := fun h ↦ by
      have h1 := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj h))
      norm_num at h1
    refine ⟨{u, v}, Finset.card_pair huv, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · rw [Finset.mem_singleton] at hy'; subst hy'
        intro hadj
        have h01 : (0 : ℕ) = 1 := congrArg Fin.val hadj.1
        norm_num at h01
    · rw [Finset.mem_singleton] at hx'; subst hx'
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · intro hadj
        have h10 : (1 : ℕ) = 0 := congrArg Fin.val hadj.1
        norm_num at h10
      · rw [Finset.mem_singleton] at hy'; exact (hxy hy'.symm).elim
  · have hk1 : k = 1 := by omega
    by_cases hq_pos : 1 ≤ q
    · let u : VH := Sum.inl (⟨0, hk_pos⟩, ⟨0, hn_pos⟩)
      let v : VH := Sum.inr ⟨0, hq_pos⟩
      refine ⟨{u, v}, Finset.card_pair Sum.inl_ne_inr, ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · rw [Finset.mem_singleton] at hy'; subst hy'
          exact not_disjointReplicatePlusComplete_adj_inl_inr G k q _ _
      · rw [Finset.mem_singleton] at hx'; subst hx'
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact not_disjointReplicatePlusComplete_adj_inr_inl G k q _ _
        · rw [Finset.mem_singleton] at hy'; exact (hxy hy'.symm).elim
    · have hq0 : q = 0 := by omega
      have hrk_eq : rk = d + 1 := by nlinarith
      have hnot_top : G ≠ ⊤ := by
        intro htop
        let MG : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ + μ • 1
        have hMG_eq : MG = allOnesMatrix (Fin n) + (μ - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp [MG]
          · have hadj : G.Adj a b := by rw [htop]; exact hab
            simp [MG, hab, hadj]
        have hMG_pd : MG.PosDef := by
          rw [hMG_eq, add_comm]
          have h1_psd : (allOnesMatrix (Fin n)).PosSemidef := by
            rw [← vecMulVec_allOnes]
            simpa [Pi.star_def, star_trivial] using
              Matrix.posSemidef_vecMulVec_self_star (allOnes (Fin n))
          exact (Matrix.PosDef.one.smul (sub_pos.mpr hμ)).add_posSemidef h1_psd
        have hMG_rk : rk = n := by
          change MG.rank = n
          rw [Matrix.rank_of_isUnit MG hMG_pd.isUnit, Fintype.card_fin]
        have hn_eq : n = d + 1 := hMG_rk.symm.trans hrk_eq
        exact hnotK.false
          { toEquiv := Equiv.cast (congrArg Fin hn_eq)
            map_rel_iff' := by intro a b; rw [htop]; simp }
      have hex_non : ∃ x y : Fin n, x ≠ y ∧ ¬ G.Adj x y := by
        by_contra hall; push Not at hall
        apply hnot_top; ext x y
        exact ⟨fun h ↦ G.ne_of_adj h, fun h ↦ hall x y h⟩
      obtain ⟨x, y, hxy, hnadj⟩ := hex_non
      let u : VH := Sum.inl (⟨0, hk_pos⟩, x)
      let v : VH := Sum.inl (⟨0, hk_pos⟩, y)
      have huv : u ≠ v := fun h ↦ hxy (congrArg Prod.snd (Sum.inl.inj h))
      refine ⟨{u, v}, Finset.card_pair huv, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · rw [Finset.mem_singleton] at hb'; subst hb'
          exact fun hadj ↦ hnadj hadj.2
      · rw [Finset.mem_singleton] at ha'; subst ha'
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact fun hadj ↦ hnadj hadj.2.symm
        · rw [Finset.mem_singleton] at hb'; exact (hab hb'.symm).elim

private lemma theorem_5_1_left_aux {d n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 1 < μ) (hG : IsInSpectralFamily G μ (d + 1))
    (hnotK : IsEmpty (G ≃g SimpleGraph.completeGraph (Fin (d + 1)))) :
    let rk := (G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank
    let k := (d + 1) / rk
    let q := d + 1 - rk * k
    ∃ α β : ℝ, -1 ≤ β ∧ β < α ∧ α < 1 ∧ β < 0 ∧ (1 - β) / (α - β) = μ ∧
      k * n + q ≤ maxSphericalCodeSize α β d := by
  intro rk k q
  obtain ⟨hn_pos, hrk_pos⟩ := card_pos_of_isInSpectralFamily G hG
  rw [isInSpectralFamily_def] at hG
  rcases hG with ⟨_, hMG_psd, hMG_mem, hrk_le⟩
  change rk ≤ d + 1 at hrk_le
  have hk_pos : 1 ≤ k := Nat.div_pos hrk_le hrk_pos
  have hkq_eq : k * rk + q = d + 1 := by
    have hmul : rk * k ≤ d + 1 := Nat.mul_div_le (d + 1) rk
    dsimp only [q]
    rw [Nat.mul_comm k rk]
    exact Nat.add_sub_of_le hmul
  let H := disjointReplicatePlusComplete G k q
  let VH := (Fin k × Fin n) ⊕ Fin q
  obtain ⟨I, hI_card, hI_indep⟩ :=
    exists_indepSet_two_disjointReplicatePlusComplete G hμ hn_pos hnotK hk_pos hkq_eq
  obtain ⟨hMH_psd, hMH_mem, hMH_rank⟩ :=
    disjointReplicatePlusComplete_spectral_props G hμ hMG_psd hMG_mem k q
  change (H.adjMatrix ℝ + μ • (1 : Matrix VH VH ℝ)).PosSemidef at hMH_psd
  change allOnes VH ∈ Set.range (H.adjMatrix ℝ + μ • (1 : Matrix VH VH ℝ)).mulVec at hMH_mem
  change (H.adjMatrix ℝ + μ • (1 : Matrix VH VH ℝ)).rank = k * rk + q at hMH_rank
  rw [hkq_eq] at hMH_rank
  let MH : Matrix VH VH ℝ := H.adjMatrix ℝ + μ • 1
  let p₀ : ℝ := allOnes VH ⬝ᵥ (drazinInverse MH *ᵥ allOnes VH)
  have h2_le : 2 ≤ μ * p₀ := by
    have h := card_indepSet_le_of_posSemidef_mem_range H (zero_lt_one.trans hμ) hMH_psd hMH_mem I
      hI_indep
    rwa [hI_card, Nat.cast_ofNat] at h
  have hp₀_pos : 0 < p₀ := by
    by_contra hle
    have hmul : μ * p₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (zero_lt_one.trans hμ).le (not_lt.mp hle)
    linarith
  have hdenom_ge : 1 ≤ μ * p₀ - 1 := by linarith
  have hdenom_pos : 0 < μ * p₀ - 1 := by linarith
  let β₀ : ℝ := -1 / (μ * p₀ - 1)
  let α₀ : ℝ := (p₀ - 1) / (μ * p₀ - 1)
  have hβ₀_ge : -1 ≤ β₀ := by
    dsimp only [β₀]
    rw [neg_div, neg_le_iff_add_nonneg]
    linarith [(div_le_one hdenom_pos).mpr hdenom_ge]
  have hβ₀_neg : β₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hdenom_pos
  have hβ₀α₀ : β₀ < α₀ := by
    dsimp only [β₀, α₀]; rw [div_lt_div_iff_of_pos_right hdenom_pos]; linarith
  have hα₀_lt : α₀ < 1 := by
    dsimp only [α₀]; rw [div_lt_one hdenom_pos]; nlinarith
  have hμ₀ : μ = (1 - β₀) / (α₀ - β₀) := by
    dsimp only [α₀, β₀]
    have hden_ne : μ * p₀ - 1 ≠ 0 := hdenom_pos.ne'
    have hnum : (1 - (-1 / (μ * p₀ - 1))) = (μ * p₀) / (μ * p₀ - 1) := by field_simp; ring
    have hden : ((p₀ - 1) / (μ * p₀ - 1) - (-1 / (μ * p₀ - 1))) = p₀ / (μ * p₀ - 1) := by
      field_simp; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hden_ne, mul_div_cancel_right₀ _ hp₀_pos.ne']
  have hp₀_eq : p₀ = (α₀ - β₀) / (-β₀) := by
    dsimp only [α₀, β₀]
    have hden_ne : μ * p₀ - 1 ≠ 0 := hdenom_pos.ne'
    have hnum : ((p₀ - 1) / (μ * p₀ - 1) - (-1 / (μ * p₀ - 1))) = p₀ / (μ * p₀ - 1) := by
      field_simp; ring
    have hden : -(-1 / (μ * p₀ - 1)) = 1 / (μ * p₀ - 1) := by ring
    rw [hnum, hden, div_div_div_cancel_right₀ hden_ne, div_one]
  have hne_VH : Nonempty VH := ⟨Sum.inl (⟨0, hk_pos⟩, ⟨0, hn_pos⟩)⟩
  have hmin_H : -μ ≤ H.isHermitian_adjMatrix_real.minEigenvalue :=
    (posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue H μ).mp hMH_psd
  have hrk_if : MH.rank = if p₀ = (α₀ - β₀) / (-β₀) then d + 1 else d := by
    rw [ite_eq_left_iff.mpr fun h ↦ (h hp₀_eq).elim]
    exact hMH_rank
  obtain ⟨S, hS_code, hS_card, _, _⟩ :=
    theorem_3_1_converse_minEigenvalue H hβ₀α₀ hα₀_lt hβ₀_neg hμ₀ d hmin_H hMH_mem
      hp₀_eq.le hrk_if
  refine ⟨α₀, β₀, hβ₀_ge, hβ₀α₀, hα₀_lt, hβ₀_neg, hμ₀.symm, ?_⟩
  have hcard_VH : Fintype.card VH = k * n + q := by
    simp [VH, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [← hcard_VH, ← hS_card]
  exact card_le_maxSphericalCodeSize hα₀_lt (hβ₀α₀.trans hα₀_lt) hS_code

private lemma bddAbove_theorem_5_1_rhs (d : ℕ) {μ : ℝ} (hμ : 1 < μ) :
    BddAbove {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      IsInSpectralFamily G μ (d + 1) ∧
        x = (n : ℝ) /
          ((@SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1).rank : ℝ)} := by
  refine ⟨1 + (d + 1 : ℝ) + (d + 1 : ℝ) * (d + 1 : ℝ), ?_⟩
  rintro x ⟨n, G, instG, hG, rfl⟩
  obtain ⟨_, hrk_pos⟩ := card_pos_of_isInSpectralFamily G hG
  rw [isInSpectralFamily_def] at hG
  have hn_le := card_le_of_posSemidef_rank_le G hμ hG.2.1 hG.2.2.2
  rw [Fintype.card_fin] at hn_le
  have hrk_ge1 : (1 : ℝ) ≤ ((G.adjMatrix ℝ + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank : ℝ) := by
    exact_mod_cast hrk_pos
  have hn_real : (n : ℝ) ≤ 1 + (d + 1 : ℝ) + (d + 1 : ℝ) * (d + 1 : ℝ) := by exact_mod_cast hn_le
  exact (div_le_self (Nat.cast_nonneg n) hrk_ge1).trans hn_real

private lemma theorem_5_1_right_aux {d : ℕ} {α β μ : ℝ}
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hμ_eq : (1 - β) / (α - β) = μ) :
    (maxSphericalCodeSize α β d : ℝ) ≤ (d + 1 : ℝ) *
      sSup {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        IsInSpectralFamily G μ (d + 1) ∧
          x = (n : ℝ) /
            ((@SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1).rank : ℝ)} := by
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  have h1_lt_μ : 1 < μ := by rw [← hμ_eq, one_lt_div hdiff_pos]; linarith
  let rhsSet : Set ℝ :=
    {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      IsInSpectralFamily G μ (d + 1) ∧
        x = (n : ℝ) /
          ((@SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1).rank : ℝ)}
  have hbdd : BddAbove rhsSet := bddAbove_theorem_5_1_rhs d h1_lt_μ
  have hR_nn : 0 ≤ sSup rhsSet := by
    have hK1 := completeGraph_isInSpectralFamily_one d h1_lt_μ
    have hmemK1 :
        (1 : ℝ) / (((SimpleGraph.completeGraph (Fin 1)).adjMatrix ℝ +
          μ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).rank : ℝ) ∈ rhsSet :=
      ⟨1, SimpleGraph.completeGraph (Fin 1), inferInstance, hK1, by simp⟩
    have h0_le : (0 : ℝ) ≤ 1 / (((SimpleGraph.completeGraph (Fin 1)).adjMatrix ℝ +
        μ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).rank : ℝ) := by positivity
    exact h0_le.trans (le_csSup hbdd hmemK1)
  obtain ⟨S, hS_card, hS_code⟩ :=
    exists_isSphericalCode_card_eq_maxSphericalCodeSize hα (hβα.trans hα) d
  rw [← hS_card]
  by_cases hne : S.Nonempty
  · classical
    let G := alphaGraph S α
    let M : Matrix S S ℝ := G.adjMatrix ℝ + μ • 1
    obtain ⟨hM_psd, hM_mem, _, hM_rank⟩ :=
      alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg hμ_eq.symm hS_code
    have hM_rank_le : M.rank ≤ d + 1 := by
      have hcr : codeRank S ≤ d := codeRank_le_dim S
      change M.rank =
        if allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) = (α - β) / (-β)
        then codeRank S + 1 else codeRank S at hM_rank
      rw [hM_rank]
      split_ifs <;> omega
    let e := G.verticesEquivSigmaConnectedComponent
    let Mcomp : ∀ c : G.ConnectedComponent, Matrix c c ℝ :=
      fun c ↦ (G.induce c.supp).adjMatrix ℝ + μ • 1
    have hM_re : M.reindex e e = Matrix.blockDiagonal' Mcomp :=
      adjMatrix_add_smul_one_eq_blockDiagonal' G μ
    have hM_rk_sum : M.rank = ∑ c : G.ConnectedComponent, (Mcomp c).rank := by
      have hre : (M.reindex e e).rank = M.rank := Matrix.rank_submatrix M e.symm e.symm
      rw [← hre, hM_re, rank_blockDiagonal']
    have hS_card_sum : S.card = ∑ c : G.ConnectedComponent, Fintype.card c := by
      rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_sigma]
    have hcomp_le : ∀ c : G.ConnectedComponent,
        (Fintype.card c : ℝ) ≤ sSup rhsSet * ((Mcomp c).rank : ℝ) := by
      intro c
      let Gc := G.induce c.supp
      have hGc_conn : Gc.Connected := c.connected_toSimpleGraph
      obtain ⟨hMc_psd, hMc_mem, hMc_rk, _⟩ :=
        induce_posSemidef_and_mem_range G hM_psd hM_mem c.supp
      have hGc_fam : IsInSpectralFamily Gc μ (d + 1) :=
        ⟨hGc_conn, hMc_psd, hMc_mem, hMc_rk.trans hM_rank_le⟩
      let ec : ↥c.supp ≃ Fin (Fintype.card c) := Fintype.equivFin c
      let Hc : SimpleGraph (Fin (Fintype.card c)) := Gc.map ec.toEmbedding
      let iso : Gc ≃g Hc :=
        { toEquiv := ec
          map_rel_iff' := by
            intro u v
            change (Gc.map ec.toEmbedding).Adj (ec u) (ec v) ↔ Gc.Adj u v
            rw [SimpleGraph.map_adj]
            exact ⟨by
              rintro ⟨x, y, hxy, hx, hy⟩
              rw [← ec.injective hx, ← ec.injective hy]
              exact hxy, fun h ↦ ⟨u, v, h, rfl, rfl⟩⟩ }
      have hHc_fam : IsInSpectralFamily Hc μ (d + 1) :=
        (Iso.isInSpectralFamily_iff iso μ (d + 1)).mp hGc_fam
      obtain ⟨_, _, hrk_eq, _⟩ := adjMatrix_add_smul_one_transfer iso μ
      change (Mcomp c).rank =
        (Hc.adjMatrix ℝ + μ • (1 : Matrix (Fin (Fintype.card c)) (Fin (Fintype.card c)) ℝ)).rank
        at hrk_eq
      obtain ⟨_, hrk_pos⟩ := card_pos_of_isInSpectralFamily Hc hHc_fam
      have hMc_rk_pos : 0 < (Mcomp c).rank := hrk_eq ▸ hrk_pos
      have hmem_c :
          (Fintype.card c : ℝ) / ((Mcomp c).rank : ℝ) ∈ rhsSet :=
        ⟨Fintype.card c, Hc, inferInstance, hHc_fam, by rw [hrk_eq]⟩
      have hle_sup := le_csSup hbdd hmem_c
      have hposR : (0 : ℝ) < ((Mcomp c).rank : ℝ) := by exact_mod_cast hMc_rk_pos
      exact (div_le_iff₀ hposR).mp hle_sup
    calc (S.card : ℝ)
        = ∑ c : G.ConnectedComponent, (Fintype.card c : ℝ) := by exact_mod_cast hS_card_sum
      _ ≤ ∑ c : G.ConnectedComponent, sSup rhsSet * ((Mcomp c).rank : ℝ) :=
          Finset.sum_le_sum fun c _ ↦ hcomp_le c
      _ = sSup rhsSet * ∑ c : G.ConnectedComponent, ((Mcomp c).rank : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ = sSup rhsSet * (M.rank : ℝ) := by
          congr 1
          exact_mod_cast hM_rk_sum.symm
      _ ≤ sSup rhsSet * (d + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hM_rank_le) hR_nn
      _ = (d + 1 : ℝ) * sSup rhsSet := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) hR_nn

/-- Bounds on the maximum size of spherical `{α, β}`-codes in `ℝᵈ` with fixed ratio
`(1 - β) / (α - β) = μ > 1` in terms of the spectral graph family `𝒢_{μ, d+1}`. -/
theorem theorem_5_1 (d : ℕ) {μ : ℝ} (hμ : 1 < μ) :
    let lhs := sSup {m : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      IsInSpectralFamily G μ (d + 1) ∧
        IsEmpty (G ≃g SimpleGraph.completeGraph (Fin (d + 1))) ∧
        let rk := (@SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1).rank
        m = (d + 1) / rk * n + (d + 1 - rk * ((d + 1) / rk))}
    let mid := sSup {m : ℕ | ∃ α β : ℝ,
      -1 ≤ β ∧ β < α ∧ α < 1 ∧ β < 0 ∧ (1 - β) / (α - β) = μ ∧
        m = maxSphericalCodeSize α β d}
    let rhs := (d + 1 : ℝ) * sSup {x : ℝ |
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        IsInSpectralFamily G μ (d + 1) ∧
          x = (n : ℝ) /
            ((@SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1).rank : ℝ)}
    lhs ≤ mid ∧ (mid : ℝ) ≤ rhs := by
  intro lhs mid rhs
  have hmid_bdd : BddAbove {m : ℕ | ∃ α β : ℝ,
      -1 ≤ β ∧ β < α ∧ α < 1 ∧ β < 0 ∧ (1 - β) / (α - β) = μ ∧
        m = maxSphericalCodeSize α β d} := by
    refine ⟨1 + d + d * d, ?_⟩
    rintro m ⟨α, β, _, hβα, hα, _, _, rfl⟩
    exact maxSphericalCodeSize_le_bound hα (hβα.trans hα) d
  have hmid_ne : {m : ℕ | ∃ α β : ℝ,
      -1 ≤ β ∧ β < α ∧ α < 1 ∧ β < 0 ∧ (1 - β) / (α - β) = μ ∧
        m = maxSphericalCodeSize α β d}.Nonempty := by
    obtain ⟨α, β, h1, h2, h3, h4, h5⟩ := exists_params_of_one_lt_mu hμ
    exact ⟨maxSphericalCodeSize α β d, α, β, h1, h2, h3, h4, h5, rfl⟩
  refine ⟨?_, ?_⟩
  · by_cases hlhs_ne : {m : ℕ |
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
          IsInSpectralFamily G μ (d + 1) ∧
            IsEmpty (G ≃g SimpleGraph.completeGraph (Fin (d + 1))) ∧
            let rk := (@SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ + μ • 1).rank
            m = (d + 1) / rk * n + (d + 1 - rk * ((d + 1) / rk))}.Nonempty
    · refine csSup_le hlhs_ne ?_
      rintro m ⟨n, G, instG, hG, hnotK, rfl⟩
      obtain ⟨α, β, h1, h2, h3, h4, h5, hle⟩ := theorem_5_1_left_aux G hμ hG hnotK
      exact hle.trans (le_csSup hmid_bdd ⟨α, β, h1, h2, h3, h4, h5, rfl⟩)
    · have hlhs_eq0 : lhs = 0 := by
        dsimp only [lhs]
        rw [Set.not_nonempty_iff_eq_empty.mp hlhs_ne, csSup_empty]
        rfl
      rw [hlhs_eq0]
      exact Nat.zero_le _
  · have hmid_mem : mid ∈ {m : ℕ | ∃ α β : ℝ,
        -1 ≤ β ∧ β < α ∧ α < 1 ∧ β < 0 ∧ (1 - β) / (α - β) = μ ∧
          m = maxSphericalCodeSize α β d} :=
      Nat.sSup_mem hmid_ne hmid_bdd
    rcases hmid_mem with ⟨α, β, _, h2, h3, h4, h5, hm_eq⟩
    rw [hm_eq]
    exact theorem_5_1_right_aux h2 h3 h4 h5

end Theorem51

/-! ### 3. Characterization of `N_{α,β}(d)` and Theorem 5.2 (Local Structure Bounds) -/

section Theorem52

/-- Characterization of `maxSphericalCodeSize α β d` (`N_{α,β}(d)`) in terms of the extremal
spectral graph sizes `maxSpectralSize` (`N`) and `maxSpectralSizeEq` (`N*`) for `β < α < 1`,
`β < 0`. -/
theorem maxSphericalCodeSize_eq_max_spectral {α β : ℝ} (d : ℕ)
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0) :
    let μ := (1 - β) / (α - β)
    maxSphericalCodeSize α β d =
      max (maxSpectralSize d ((α - β) / (-β)) μ)
        (maxSpectralSizeEq (d + 1) ((α - β) / (-β)) μ) := by
  intro μ
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  have h1_lt_μ : 1 < μ := by
    dsimp only [μ]
    rw [one_lt_div hdiff_pos]
    linarith
  have hp_pos : 0 < (α - β) / (-β) := div_pos hdiff_pos (neg_pos.mpr hβ_neg)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_card, hS_code⟩ :=
      exists_isSphericalCode_card_eq_maxSphericalCodeSize hα (hβα.trans hα) d
    rw [← hS_card]
    by_cases hne : S.Nonempty
    · obtain ⟨hM_psd, hM_mem, hM_le, hM_rank⟩ :=
        alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg rfl hS_code
      let G := alphaGraph S α
      let M : Matrix S S ℝ := G.adjMatrix ℝ + μ • 1
      change M.PosSemidef at hM_psd
      change allOnes S ∈ Set.range M.mulVec at hM_mem
      change allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) ≤ (α - β) / (-β) at hM_le
      change M.rank = if allOnes S ⬝ᵥ (drazinInverse M *ᵥ allOnes S) = (α - β) / (-β)
        then codeRank S + 1 else codeRank S at hM_rank
      have hcr : codeRank S ≤ d := codeRank_le_dim S
      rcases eq_or_lt_of_le hM_le with hdot_eq | hdot_lt
      · have hrk : M.rank ≤ d + 1 := by
          rw [hM_rank, ite_eq_left_iff.mpr fun h ↦ (h hdot_eq).elim]
          omega
        have hle := card_le_maxSpectralSizeEq G h1_lt_μ hM_psd hM_mem hrk hdot_eq
        rw [Fintype.card_coe] at hle
        exact hle.trans (le_max_right _ _)
      · have hrk : M.rank ≤ d := by
          rw [hM_rank, ite_eq_right_iff.mpr fun h ↦ (hdot_lt.ne h).elim]
          exact hcr
        have hle := card_le_maxSpectralSize G h1_lt_μ hM_psd hM_mem hrk hdot_lt
        rw [Fintype.card_coe] at hle
        exact hle.trans (le_max_left _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  · refine max_le ?_ ?_
    · by_cases hpos : 0 < maxSpectralSize d ((α - β) / (-β)) μ
      · obtain ⟨G, instG, hM_psd, hM_mem, hrk_le, hdot_lt⟩ :=
          exists_graph_card_eq_maxSpectralSize hp_pos h1_lt_μ (r := d)
        let M : Matrix (Fin (maxSpectralSize d ((α - β) / (-β)) μ))
            (Fin (maxSpectralSize d ((α - β) / (-β)) μ)) ℝ := G.adjMatrix ℝ + μ • 1
        have hne : Nonempty (Fin (maxSpectralSize d ((α - β) / (-β)) μ)) := ⟨⟨0, hpos⟩⟩
        let r := M.rank
        have hmin : -μ ≤ G.isHermitian_adjMatrix_real.minEigenvalue :=
          (posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue G μ).mp hM_psd
        have hrk_if :
            M.rank = if allOnes (Fin (maxSpectralSize d ((α - β) / (-β)) μ)) ⬝ᵥ
                  (drazinInverse M *ᵥ allOnes (Fin (maxSpectralSize d ((α - β) / (-β)) μ))) =
                (α - β) / (-β)
              then r + 1 else r := by
          rw [ite_eq_right_iff.mpr fun h ↦ (hdot_lt.ne h).elim]
        obtain ⟨S, hS_code, hS_card, _, _⟩ :=
          theorem_3_1_converse_minEigenvalue G hβα hα hβ_neg rfl r hmin hM_mem hdot_lt.le
            hrk_if
        obtain ⟨T, hT_card, hT_code⟩ := exists_isSphericalCode_embed_of_le hrk_le hS_code
        have hcard_eq : maxSpectralSize d ((α - β) / (-β)) μ = T.card := by
          rw [hT_card, hS_card, Fintype.card_fin]
        rw [hcard_eq]
        exact card_le_maxSphericalCodeSize hα (hβα.trans hα) hT_code
      · have h0 : maxSpectralSize d ((α - β) / (-β)) μ = 0 := by omega
        rw [h0]
        exact Nat.zero_le _
    · by_cases hpos : 0 < maxSpectralSizeEq (d + 1) ((α - β) / (-β)) μ
      · obtain ⟨G, instG, hM_psd, hM_mem, hrk_le, hdot_eq⟩ :=
          exists_graph_card_eq_maxSpectralSizeEq h1_lt_μ hpos
        let n := maxSpectralSizeEq (d + 1) ((α - β) / (-β)) μ
        have hne : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
        let M : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ + μ • 1
        have hconn_rank_pos : 1 ≤ M.rank :=
          rank_pos_of_allOnes_mem_range hpos M hM_mem
        let r := M.rank - 1
        have hMrk : M.rank ≤ d + 1 := hrk_le
        have hrd : r ≤ d := by omega
        have hmin : -μ ≤ G.isHermitian_adjMatrix_real.minEigenvalue :=
          (posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue G μ).mp hM_psd
        have hrk_if :
            M.rank = if allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) =
                (α - β) / (-β)
              then r + 1 else r := by
          rw [ite_eq_left_iff.mpr fun h ↦ (h hdot_eq).elim]
          omega
        obtain ⟨S, hS_code, hS_card, _, _⟩ :=
          theorem_3_1_converse_minEigenvalue G hβα hα hβ_neg rfl r hmin hM_mem hdot_eq.le
            hrk_if
        obtain ⟨T, hT_card, hT_code⟩ := exists_isSphericalCode_embed_of_le hrd hS_code
        have hcard_eq : maxSpectralSizeEq (d + 1) ((α - β) / (-β)) μ = T.card := by
          rw [hT_card, hS_card, Fintype.card_fin]
        rw [hcard_eq]
        exact card_le_maxSphericalCodeSize hα (hβα.trans hα) hT_code
      · have h0 : maxSpectralSizeEq (d + 1) ((α - β) / (-β)) μ = 0 := by omega
        rw [h0]
        exact Nat.zero_le _

/-- Local-structure bound function
`f(α, β, d) = max { N(d, (α - β)/(α^2 - β), (1 - β)/(α - β)),`
`N*(d, (α - β)/(α^2 - β), (1 - β)/(α - β)) }`. -/
noncomputable def localStructureBound (α β : ℝ) (d : ℕ) : ℕ :=
  max (maxSpectralSize d ((α - β) / (α ^ 2 - β)) ((1 - β) / (α - β)))
    (maxSpectralSizeEq d ((α - β) / (α ^ 2 - β)) ((1 - β) / (α - β)))

/-- Definitional expansion of `localStructureBound`. -/
theorem localStructureBound_def (α β : ℝ) (d : ℕ) :
    localStructureBound α β d =
      max (maxSpectralSize d ((α - β) / (α ^ 2 - β)) ((1 - β) / (α - β)))
        (maxSpectralSizeEq d ((α - β) / (α ^ 2 - β)) ((1 - β) / (α - β))) :=
  rfl

private lemma theorem_5_2_left {α β : ℝ} (d : ℕ)
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0) :
    (maxSphericalCodeSize α β d : ℝ) ≤
      ((α - β) / (-β)) * ((localStructureBound α β d : ℝ) + (1 - β) / (α - β)) := by
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  let μ : ℝ := (1 - β) / (α - β)
  have h1_lt_μ : 1 < μ := by dsimp only [μ]; rw [one_lt_div hdiff_pos]; linarith
  obtain ⟨S, hS_card, hS_code⟩ :=
    exists_isSphericalCode_card_eq_maxSphericalCodeSize hα (hβα.trans hα) d
  rw [← hS_card]
  by_cases hne : S.Nonempty
  · let G := alphaGraph S α
    have huniv_ne : (Finset.univ : Finset S).Nonempty := by
      obtain ⟨x, hx⟩ := hne; exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    obtain ⟨u, -, hu_max⟩ := Finset.exists_max_image Finset.univ (fun v : S ↦ G.degree v) huniv_ne
    obtain ⟨hM_psd, hM_mem, _, hM_rank⟩ :=
      alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg rfl hS_code
    have hM_rank_le : (G.adjMatrix ℝ + μ • (1 : Matrix S S ℝ)).rank ≤ d + 1 := by
      have hcr : codeRank S ≤ d := codeRank_le_dim S
      change (G.adjMatrix ℝ + μ • (1 : Matrix S S ℝ)).rank =
        if allOnes S ⬝ᵥ
            (drazinInverse (G.adjMatrix ℝ + μ • (1 : Matrix S S ℝ)) *ᵥ allOnes S) =
            (α - β) / (-β)
        then codeRank S + 1 else codeRank S at hM_rank
      rw [hM_rank]; split_ifs <;> omega
    obtain ⟨hGu_psd, hGu_mem, _, _⟩ :=
      induce_posSemidef_and_mem_range G hM_psd hM_mem (openNeighborhood G u)
    obtain ⟨hquad_le, hrk_le, _, _⟩ := theorem_3_5 hβα hα hβ_neg rfl hS_code u
    have hrk_d : ((neighborhoodSubgraph G u).adjMatrix ℝ +
        μ • (1 : Matrix (openNeighborhood G u) (openNeighborhood G u) ℝ)).rank ≤ d := by
      change ((neighborhoodSubgraph G u).adjMatrix ℝ +
          μ • (1 : Matrix (openNeighborhood G u) (openNeighborhood G u) ℝ)).rank ≤
        (G.adjMatrix ℝ + μ • (1 : Matrix S S ℝ)).rank - 1 at hrk_le
      omega
    have hdeg_le_f : G.degree u ≤ localStructureBound α β d := by
      rw [← card_openNeighborhood_eq_degree G u, localStructureBound_def]
      rcases eq_or_lt_of_le hquad_le with heq | hlt
      · exact (card_le_maxSpectralSizeEq (neighborhoodSubgraph G u) h1_lt_μ hGu_psd hGu_mem
          hrk_d heq).trans (le_max_right _ _)
      · exact (card_le_maxSpectralSize (neighborhoodSubgraph G u) h1_lt_μ hGu_psd hGu_mem
          hrk_d hlt).trans (le_max_left _ _)
    have h2E_le : 2 * #G.edgeFinset ≤ S.card * G.degree u := by
      calc 2 * #G.edgeFinset
          = ∑ v : S, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
        _ ≤ ∑ _v : S, G.degree u := Finset.sum_le_sum fun v _ ↦ hu_max v (Finset.mem_univ v)
        _ = S.card * G.degree u := by simp
    obtain ⟨h32_1, h32_2⟩ := theorem_3_2 hβα hβ_neg rfl hS_code Set.univ
    have hcard_univ : Fintype.card (Set.univ : Set S) = S.card := by simp
    have hcard_edges : #(G.induce (Set.univ : Set S)).edgeFinset = #G.edgeFinset := by
      let e : G.induce (Set.univ : Set S) ≃g G :=
        { toEquiv := Equiv.Set.univ S, map_rel_iff' := by intro a b; rfl }
      exact e.card_edgeFinset_eq
    rw [hcard_univ, hcard_edges] at h32_1 h32_2
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hne.card_pos
    have hquad_le' : (S.card : ℝ) ^ 2 ≤
        ((α - β) / (-β)) * (2 * (#G.edgeFinset : ℝ) + (S.card : ℝ) * μ) := h32_1.trans h32_2
    have h2E_real : 2 * (#G.edgeFinset : ℝ) ≤ (S.card : ℝ) * (localStructureBound α β d : ℝ) := by
      exact_mod_cast h2E_le.trans (Nat.mul_le_mul_left S.card hdeg_le_f)
    have hcoef_nn : 0 ≤ (α - β) / (-β) := (div_pos hdiff_pos (neg_pos.mpr hβ_neg)).le
    have hstep : (S.card : ℝ) ^ 2 ≤
        (S.card : ℝ) * (((α - β) / (-β)) *
          ((localStructureBound α β d : ℝ) + (1 - β) / (α - β))) := by
      calc (S.card : ℝ) ^ 2
          ≤ ((α - β) / (-β)) * (2 * (#G.edgeFinset : ℝ) + (S.card : ℝ) * μ) := hquad_le'
        _ ≤ ((α - β) / (-β)) *
            ((S.card : ℝ) * (localStructureBound α β d : ℝ) + (S.card : ℝ) * μ) :=
            mul_le_mul_of_nonneg_left (add_le_add h2E_real le_rfl) hcoef_nn
        _ = (S.card : ℝ) * (((α - β) / (-β)) *
            ((localStructureBound α β d : ℝ) + (1 - β) / (α - β))) := by dsimp only [μ]; ring
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have h1 : 0 ≤ (α - β) / (-β) := (div_pos hdiff_pos (neg_pos.mpr hβ_neg)).le
    have h2 : 0 ≤ (localStructureBound α β d : ℝ) + (1 - β) / (α - β) := by
      have hμ_pos : 0 < (1 - β) / (α - β) := zero_lt_one.trans h1_lt_μ
      linarith [Nat.cast_nonneg (α := ℝ) (localStructureBound α β d)]
    exact mul_nonneg h1 h2

private lemma theorem_5_2_right {α β : ℝ} (d : ℕ)
    (hβ_ge : -1 ≤ β) (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0) :
    localStructureBound α β d ≤
      maxSphericalCodeSize (α / (1 + α)) ((β - α ^ 2) / (1 - α ^ 2)) d := by
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  let μ : ℝ := (1 - β) / (α - β)
  have h1_lt_μ : 1 < μ := by dsimp only [μ]; rw [one_lt_div hdiff_pos]; linarith
  have hdenom_pos : 0 < α ^ 2 - β := add_pos_of_nonneg_of_pos (sq_nonneg α) (neg_pos.mpr hβ_neg)
  have hp_pos : 0 < (α - β) / (α ^ 2 - β) := div_pos hdiff_pos hdenom_pos
  let α₀ : ℝ := α / (1 + α)
  let β₀ : ℝ := (β - α ^ 2) / (1 - α ^ 2)
  have h1pa_pos : 0 < 1 + α := by linarith
  have h1ma_pos : 0 < 1 - α := sub_pos.mpr hα
  have h1ma2_pos : 0 < 1 - α ^ 2 := by nlinarith
  have h1ma2_fac : 1 - α ^ 2 = (1 + α) * (1 - α) := by ring
  have hsub₀ : α₀ - β₀ = (α - β) / (1 - α ^ 2) := by
    dsimp only [α₀, β₀]
    rw [h1ma2_fac, div_sub_div _ _ h1pa_pos.ne' (mul_ne_zero h1pa_pos.ne' h1ma_pos.ne')]
    have hden : (1 + α) * ((1 + α) * (1 - α)) ≠ 0 :=
      mul_ne_zero h1pa_pos.ne' (mul_ne_zero h1pa_pos.ne' h1ma_pos.ne')
    field_simp; ring
  have hβ₀α₀ : β₀ < α₀ := by
    have hpos : 0 < α₀ - β₀ := by rw [hsub₀]; exact div_pos hdiff_pos h1ma2_pos
    linarith
  have hα₀_lt : α₀ < 1 := by dsimp only [α₀]; rw [div_lt_one h1pa_pos]; linarith
  have hβ₀_neg : β₀ < 0 := div_neg_of_neg_of_pos (by nlinarith [sq_nonneg α]) h1ma2_pos
  have h1mβ₀ : 1 - β₀ = (1 - β) / (1 - α ^ 2) := by
    dsimp only [β₀]; rw [one_sub_div h1ma2_pos.ne']; ring
  have hμ₀ : μ = (1 - β₀) / (α₀ - β₀) := by
    rw [h1mβ₀, hsub₀, div_div_div_cancel_right₀ h1ma2_pos.ne']
  have hq₀ : (α₀ - β₀) / (-β₀) = (α - β) / (α ^ 2 - β) := by
    rw [hsub₀]; dsimp only [β₀]
    have hneg : -((β - α ^ 2) / (1 - α ^ 2)) = (α ^ 2 - β) / (1 - α ^ 2) := by ring
    rw [hneg, div_div_div_cancel_right₀ h1ma2_pos.ne']
  rw [localStructureBound_def]
  refine max_le ?_ ?_
  · by_cases hpos : 0 < maxSpectralSize d ((α - β) / (α ^ 2 - β)) μ
    · obtain ⟨G, instG, hM_psd, hM_mem, hrk_le, hdot_lt⟩ :=
        exists_graph_card_eq_maxSpectralSize hp_pos h1_lt_μ (r := d)
      let n := maxSpectralSize d ((α - β) / (α ^ 2 - β)) μ
      let M : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ + μ • 1
      have hne : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
      have hmin : -μ ≤ G.isHermitian_adjMatrix_real.minEigenvalue :=
        (posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue G μ).mp hM_psd
      have hdot_lt' : allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) < (α₀ - β₀) / (-β₀) :=
        hq₀ ▸ hdot_lt
      let r := M.rank
      have hrk_if :
          M.rank = if allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) =
              (α₀ - β₀) / (-β₀)
            then r + 1 else r := by
        rw [ite_eq_right_iff.mpr fun h ↦ (hdot_lt'.ne h).elim]
      obtain ⟨S, hS_code, hS_card, _, _⟩ :=
        theorem_3_1_converse_minEigenvalue G hβ₀α₀ hα₀_lt hβ₀_neg hμ₀ r hmin hM_mem hdot_lt'.le
          hrk_if
      obtain ⟨T, hT_card, hT_code⟩ := exists_isSphericalCode_embed_of_le hrk_le hS_code
      have hcard_eq : maxSpectralSize d ((α - β) / (α ^ 2 - β)) μ = T.card := by
        rw [hT_card, hS_card, Fintype.card_fin]
      rw [hcard_eq]
      exact card_le_maxSphericalCodeSize hα₀_lt (hβ₀α₀.trans hα₀_lt) hT_code
    · have h0 : maxSpectralSize d ((α - β) / (α ^ 2 - β)) μ = 0 := by omega
      rw [h0]; exact Nat.zero_le _
  · by_cases hpos : 0 < maxSpectralSizeEq d ((α - β) / (α ^ 2 - β)) μ
    · obtain ⟨G, instG, hM_psd, hM_mem, hrk_le, hdot_eq⟩ :=
        exists_graph_card_eq_maxSpectralSizeEq h1_lt_μ hpos
      let n := maxSpectralSizeEq d ((α - β) / (α ^ 2 - β)) μ
      let M : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ + μ • 1
      have hne : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
      have hmin : -μ ≤ G.isHermitian_adjMatrix_real.minEigenvalue :=
        (posSemidef_adjMatrix_add_smul_one_iff_minEigenvalue G μ).mp hM_psd
      have hdot_eq' : allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) = (α₀ - β₀) / (-β₀) :=
        hq₀ ▸ hdot_eq
      have hconn_rank_pos : 1 ≤ M.rank := rank_pos_of_allOnes_mem_range hpos M hM_mem
      let r := M.rank - 1
      have hMrk : M.rank ≤ d := hrk_le
      have hrd : r ≤ d := by omega
      have hrk_if :
          M.rank = if allOnes (Fin n) ⬝ᵥ (drazinInverse M *ᵥ allOnes (Fin n)) =
              (α₀ - β₀) / (-β₀)
            then r + 1 else r := by
        rw [ite_eq_left_iff.mpr fun h ↦ (h hdot_eq').elim]; omega
      obtain ⟨S, hS_code, hS_card, _, _⟩ :=
        theorem_3_1_converse_minEigenvalue G hβ₀α₀ hα₀_lt hβ₀_neg hμ₀ r hmin hM_mem hdot_eq'.le
          hrk_if
      obtain ⟨T, hT_card, hT_code⟩ := exists_isSphericalCode_embed_of_le hrd hS_code
      have hcard_eq : maxSpectralSizeEq d ((α - β) / (α ^ 2 - β)) μ = T.card := by
        rw [hT_card, hS_card, Fintype.card_fin]
      rw [hcard_eq]
      exact card_le_maxSphericalCodeSize hα₀_lt (hβ₀α₀.trans hα₀_lt) hT_code
    · have h0 : maxSpectralSizeEq d ((α - β) / (α ^ 2 - β)) μ = 0 := by omega
      rw [h0]; exact Nat.zero_le _

/-- Bounds on `N_{α,β}(d)` via the local-structure quantity `localStructureBound α β d` and
reduction to `N_{α₀, β₀}(d)` for `α₀ = α / (1 + α)`, `β₀ = (β - α^2) / (1 - α^2)` when
`-1 ≤ β < α < 1` and `β < 0`. -/
theorem theorem_5_2 {α β : ℝ} (d : ℕ) (hβ_ge : -1 ≤ β) (hβα : β < α) (hα : α < 1)
    (hβ_neg : β < 0) :
    (maxSphericalCodeSize α β d : ℝ) ≤
        ((α - β) / (-β)) * ((localStructureBound α β d : ℝ) + (1 - β) / (α - β)) ∧
      localStructureBound α β d ≤
        maxSphericalCodeSize (α / (1 + α)) ((β - α ^ 2) / (1 - α ^ 2)) d :=
  ⟨theorem_5_2_left d hβα hα hβ_neg, theorem_5_2_right d hβ_ge hβα hα hβ_neg⟩

end Theorem52

/-! ### 4. Theorem 5.3: Turán-Type Bound for Small `(α - β) / (-β)` -/

section Theorem53

/-- Turán-type upper bound on `N_{α,β}(d)` when `2 ≤ d`, `β < α < 1`, `β < 0`, and
`(α - β) / (-β) < 1 + 1 / (d - 1)`. -/
theorem theorem_5_3 {α β : ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hsmall : (α - β) / (-β) < 1 + 1 / ((d : ℝ) - 1)) :
    (maxSphericalCodeSize α β d : ℝ) ≤
      max ((d : ℝ) + 1) ((-α / (α - β) + (d : ℝ)⁻¹)⁻¹ * ((1 - β) / (α - β))) := by
  obtain ⟨S, hS_card, hS_code⟩ :=
    exists_isSphericalCode_card_eq_maxSphericalCodeSize hα (hβα.trans hα) d
  rw [← hS_card]
  by_cases hle : S.card ≤ d + 1
  · exact le_trans (by exact_mod_cast hle) (le_max_left _ _)
  · have hlt : d + 1 < S.card := Nat.lt_of_not_ge hle
    have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
    let G := alphaGraph S α
    let r := codeRank S
    have hrd : r ≤ d := codeRank_le_dim S
    have hnotK : ¬ Nonempty (G ≃g SimpleGraph.completeGraph (Fin (r + 1))) := by
      rintro ⟨e⟩
      have hcard := e.card_eq
      rw [Fintype.card_coe, Fintype.card_fin] at hcard
      omega
    have hfree_r : G.CliqueFree (r + 1) := theorem_3_4 hβα hα hβ_neg hS_code hnotK
    have hfree_d : G.CliqueFree (d + 1) := hfree_r.mono (by omega : r + 1 ≤ d + 1)
    have hturan1 : #G.edgeFinset ≤ SimpleGraph.turanNumber (Fintype.card S) d :=
      hfree_d.card_edgeFinset_le
    have hturan2 : 2 * d * SimpleGraph.turanNumber (Fintype.card S) d ≤
        (d - 1) * (Fintype.card S) ^ 2 :=
      SimpleGraph.mul_turanNumber_le
    have h2E_nat : 2 * d * #G.edgeFinset ≤ (d - 1) * S.card ^ 2 := by
      have h := (Nat.mul_le_mul_left (2 * d) hturan1).trans hturan2
      simpa [Fintype.card_coe] using h
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h2E_real : 2 * (#G.edgeFinset : ℝ) ≤ (1 - (d : ℝ)⁻¹) * (S.card : ℝ) ^ 2 := by
      have hcast : 2 * (d : ℝ) * (#G.edgeFinset : ℝ) ≤ ((d : ℝ) - 1) * (S.card : ℝ) ^ 2 := by
        have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [← h1]
        exact_mod_cast h2E_nat
      have hmul : (2 * (d : ℝ))⁻¹ * (2 * (d : ℝ) * (#G.edgeFinset : ℝ)) ≤
          (2 * (d : ℝ))⁻¹ * (((d : ℝ) - 1) * (S.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcast (by positivity)
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have h2d_ne : 2 * (d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hd_ne
      calc 2 * (#G.edgeFinset : ℝ)
          = 2 * ((2 * (d : ℝ))⁻¹ * (2 * (d : ℝ) * (#G.edgeFinset : ℝ))) := by
            field_simp
        _ ≤ 2 * ((2 * (d : ℝ))⁻¹ * (((d : ℝ) - 1) * (S.card : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = (1 - (d : ℝ)⁻¹) * (S.card : ℝ) ^ 2 := by
            field_simp
    obtain ⟨h32_1, h32_2⟩ := theorem_3_2 hβα hβ_neg rfl hS_code Set.univ
    have hcard_univ : Fintype.card (Set.univ : Set S) = S.card := by simp
    have hcard_edges : #(G.induce (Set.univ : Set S)).edgeFinset = #G.edgeFinset := by
      let e : G.induce (Set.univ : Set S) ≃g G :=
        { toEquiv := Equiv.Set.univ S
          map_rel_iff' := by intro a b; rfl }
      exact e.card_edgeFinset_eq
    rw [hcard_univ, hcard_edges] at h32_1 h32_2
    let μ : ℝ := (1 - β) / (α - β)
    have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
    have hcoef_pos : 0 < (α - β) / (-β) := div_pos hdiff_pos (neg_pos.mpr hβ_neg)
    have hquad_le : (S.card : ℝ) ^ 2 ≤
        ((α - β) / (-β)) * ((1 - (d : ℝ)⁻¹) * (S.card : ℝ) ^ 2 + (S.card : ℝ) * μ) := by
      calc (S.card : ℝ) ^ 2
          ≤ ((α - β) / (-β)) * (2 * (#G.edgeFinset : ℝ) + (S.card : ℝ) * μ) :=
            h32_1.trans h32_2
        _ ≤ ((α - β) / (-β)) * ((1 - (d : ℝ)⁻¹) * (S.card : ℝ) ^ 2 + (S.card : ℝ) * μ) :=
            mul_le_mul_of_nonneg_left (add_le_add h2E_real le_rfl) hcoef_pos.le
    have hdiv_S : (S.card : ℝ) ≤
        ((α - β) / (-β)) * ((1 - (d : ℝ)⁻¹) * (S.card : ℝ) + μ) := by
      have hfac : (S.card : ℝ) * (S.card : ℝ) ≤
          (S.card : ℝ) * (((α - β) / (-β)) * ((1 - (d : ℝ)⁻¹) * (S.card : ℝ) + μ)) := by
        calc (S.card : ℝ) * (S.card : ℝ) = (S.card : ℝ) ^ 2 := by ring
          _ ≤ ((α - β) / (-β)) * ((1 - (d : ℝ)⁻¹) * (S.card : ℝ) ^ 2 + (S.card : ℝ) * μ) :=
              hquad_le
          _ = (S.card : ℝ) * (((α - β) / (-β)) * ((1 - (d : ℝ)⁻¹) * (S.card : ℝ) + μ)) := by
              ring
      exact le_of_mul_le_mul_left hfac hS_pos
    have hdenom_pos : 0 < -α / (α - β) + (d : ℝ)⁻¹ := by
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hrhs_eq : 1 + 1 / ((d : ℝ) - 1) = (d : ℝ) / ((d : ℝ) - 1) := by
        have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
        field_simp
        ring
      rw [hrhs_eq] at hsmall
      have hinv : ((d : ℝ) - 1) / (d : ℝ) < (-β) / (α - β) := by
        have h1 : ((d : ℝ) / ((d : ℝ) - 1))⁻¹ < ((α - β) / (-β))⁻¹ :=
          inv_strictAnti₀ (div_pos hdiff_pos (neg_pos.mpr hβ_neg)) hsmall
        simpa [inv_div] using h1
      have h1md : 1 - (d : ℝ)⁻¹ = ((d : ℝ) - 1) / (d : ℝ) := by
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        field_simp
      rw [← h1md] at hinv
      have hdiff_ne : α - β ≠ 0 := hdiff_pos.ne'
      have heq : (-β) / (α - β) - 1 = -α / (α - β) := by
        field_simp
        ring
      linarith
    have hrearr : ((α - β) / (-β)) * ((-α / (α - β) + (d : ℝ)⁻¹) * (S.card : ℝ)) ≤
        ((α - β) / (-β)) * μ := by
      have hid : ((α - β) / (-β)) * ((-α / (α - β) + (d : ℝ)⁻¹) * (S.card : ℝ)) =
          (S.card : ℝ) - ((α - β) / (-β)) * ((1 - (d : ℝ)⁻¹) * (S.card : ℝ)) := by
        have hdiff_ne : α - β ≠ 0 := hdiff_pos.ne'
        have hβ0 : β ≠ 0 := hβ_neg.ne
        field_simp
        ring
      rw [hid]
      linarith
    have hmul_le : (-α / (α - β) + (d : ℝ)⁻¹) * (S.card : ℝ) ≤ μ :=
      le_of_mul_le_mul_left hrearr hcoef_pos
    have hS_le : (S.card : ℝ) ≤ (-α / (α - β) + (d : ℝ)⁻¹)⁻¹ * μ := by
      have h := mul_le_mul_of_nonneg_left hmul_le (inv_pos.mpr hdenom_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hdenom_pos.ne', one_mul] at h
    exact hS_le.trans (le_max_right _ _)

end Theorem53

/-! ### 5. Theorem 5.4: Iterative Branching Bound for Large `(1 - β) / (α - β)` -/

section Theorem54

private lemma theorem_5_4_inductive (k : ℕ) :
    ∀ (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {μ : ℝ}, 1 < μ →
      Real.sqrt ((⌊((r + 1 : ℕ) : ℝ) / 2⌋ : ℝ) * (⌈((r + 1 : ℕ) : ℝ) / 2⌉ : ℝ)) < μ →
      (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).PosSemidef →
      allOnes V ∈ Set.range (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).mulVec →
      (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank ≤ r + k →
      Fintype.card V ≤ 2 ^ k * (r + 1) - 1 := by
  induction k with
  | zero =>
    intro r V _ _ G _ μ hμ hsqrt hM_psd hM_mem hrk_le
    rw [pow_zero, one_mul, Nat.add_sub_cancel]
    rw [add_zero] at hrk_le
    by_contra hlt
    have hr1_le : r + 1 ≤ Fintype.card V := Nat.lt_of_not_ge hlt
    classical
    by_cases hex : ∃ c : G.ConnectedComponent, r + 1 ≤ Fintype.card c
    · obtain ⟨c, hc⟩ := hex
      let Gc := G.induce c.supp
      have hGc_conn : Gc.Connected := c.connected_toSimpleGraph
      obtain ⟨S, hS_card, hS_conn⟩ :=
        exists_connected_induce_card_eq Gc hGc_conn (by omega : 1 ≤ r + 1) hc
      let H := Gc.induce (S : Set c)
      let MH : Matrix S S ℝ := H.adjMatrix ℝ + μ • 1
      obtain ⟨hMc_psd, hMc_mem, hMc_rk, _⟩ := induce_posSemidef_and_mem_range G hM_psd hM_mem c.supp
      obtain ⟨_, _, hMH_rk, _⟩ :=
        induce_posSemidef_and_mem_range Gc hMc_psd hMc_mem (S : Set c)
      have hne_S : Nonempty S := hS_conn.nonempty
      have hmin_H : -μ < H.isHermitian_adjMatrix_real.minEigenvalue := by
        have hlem := lemma_2_1_minEigenvalue H
        have hcard_S : Fintype.card (S : Set c) = r + 1 := by simp [hS_card]
        rw [hcard_S] at hlem
        linarith
      have hMH_rk_eq : MH.rank = Fintype.card S := rank_eq_card_of_neg_lt_minEigenvalue H hmin_H
      have hS_card' : Fintype.card S = r + 1 := by simpa [Fintype.card_coe] using hS_card
      change MH.rank ≤ (Gc.adjMatrix ℝ + μ • (1 : Matrix c c ℝ)).rank at hMH_rk
      change (Gc.adjMatrix ℝ + μ • (1 : Matrix c c ℝ)).rank ≤
        (G.adjMatrix ℝ + μ • (1 : Matrix V V ℝ)).rank at hMc_rk
      omega
    · push Not at hex
      let M : Matrix V V ℝ := G.adjMatrix ℝ + μ • 1
      let e := G.verticesEquivSigmaConnectedComponent
      let Mcomp : ∀ c : G.ConnectedComponent, Matrix c c ℝ :=
        fun c ↦ (G.induce c.supp).adjMatrix ℝ + μ • 1
      have hM_re : M.reindex e e = Matrix.blockDiagonal' Mcomp :=
        adjMatrix_add_smul_one_eq_blockDiagonal' G μ
      have hM_rk_sum : M.rank = ∑ c : G.ConnectedComponent, (Mcomp c).rank := by
        have hre : (M.reindex e e).rank = M.rank := Matrix.rank_submatrix M e.symm e.symm
        rw [← hre, hM_re, rank_blockDiagonal']
      have hcomp_rk : ∀ c : G.ConnectedComponent, (Mcomp c).rank = Fintype.card c := by
        intro c
        let Gc := G.induce c.supp
        have hGc_conn : Gc.Connected := c.connected_toSimpleGraph
        have hne_c : Nonempty c := hGc_conn.nonempty
        have hlem := lemma_2_1_minEigenvalue Gc
        have hmono :
            (⌊(Fintype.card c.supp : ℝ) / 2⌋ : ℝ) * (⌈(Fintype.card c.supp : ℝ) / 2⌉ : ℝ) ≤
              (⌊((r + 1 : ℕ) : ℝ) / 2⌋ : ℝ) * (⌈((r + 1 : ℕ) : ℝ) / 2⌉ : ℝ) :=
          floor_half_mul_ceil_half_mono (hex c).le
        have hsqrt_le :
            Real.sqrt ((⌊(Fintype.card c.supp : ℝ) / 2⌋ : ℝ) *
                (⌈(Fintype.card c.supp : ℝ) / 2⌉ : ℝ)) ≤
              Real.sqrt ((⌊((r + 1 : ℕ) : ℝ) / 2⌋ : ℝ) * (⌈((r + 1 : ℕ) : ℝ) / 2⌉ : ℝ)) :=
          Real.sqrt_le_sqrt hmono
        have hmin_c : -μ < Gc.isHermitian_adjMatrix_real.minEigenvalue := by
          linarith
        exact rank_eq_card_of_neg_lt_minEigenvalue Gc hmin_c
      have hV_sum : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c := by
        rw [Fintype.card_congr e, Fintype.card_sigma]
      have hM_eq_V : M.rank = Fintype.card V := by
        rw [hM_rk_sum, hV_sum]
        refine Finset.sum_congr rfl fun c _ ↦ hcomp_rk c
      change M.rank ≤ r at hrk_le
      omega
  | succ k ih =>
    intro r V _ _ G _ μ hμ hsqrt hM_psd hM_mem hrk_le
    by_cases hne : Nonempty V
    · obtain ⟨u⟩ := hne
      obtain ⟨hGu_psd, hGu_mem, _, _⟩ :=
        induce_posSemidef_and_mem_range G hM_psd hM_mem (openNeighborhood G u)
      obtain ⟨hGnon_psd, hGnon_mem, _, _⟩ :=
        induce_posSemidef_and_mem_range G hM_psd hM_mem (nonNeighborSet G u)
      have hrk_u := rank_neighborhoodSubgraph_le_sub_one G hμ hM_psd hM_mem u
      have hrk_non := rank_nonNeighborSubgraph_le_sub_one G (zero_lt_one.trans hμ).ne' u
      have hcard_u := ih r (openNeighborhood G u) (neighborhoodSubgraph G u) hμ hsqrt hGu_psd
        hGu_mem (by omega)
      have hcard_non := ih r (nonNeighborSet G u) (nonNeighborSubgraph G u) hμ hsqrt hGnon_psd
        hGnon_mem (by omega)
      have hsum := card_openNeighborhood_add_card_nonNeighborSet_add_one G u
      have hpow_pos : 1 ≤ 2 ^ k * (r + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos r)
      have hpow_succ : 2 ^ (k + 1) * (r + 1) = 2 ^ k * (r + 1) + 2 ^ k * (r + 1) := by
        rw [pow_succ', two_mul, add_mul]
      omega
    · have hempty : IsEmpty V := not_nonempty_iff.mp hne
      rw [Fintype.card_eq_zero]
      exact Nat.zero_le _

/-- Iterative neighborhood/non-neighborhood upper bound on `N_{α,β}(d)` when `(1 - β) / (α - β)`
is strictly larger than `√(⌊(d + 2 - k) / 2⌋ * ⌈(d + 2 - k) / 2⌉)` for `k ≤ d + 1` and
`β < α < 1`, `β < 0`. -/
theorem theorem_5_4 {α β : ℝ} {d k : ℕ} (hk : k ≤ d + 1)
    (hβα : β < α) (hα : α < 1) (hβ_neg : β < 0)
    (hlarge : Real.sqrt ((⌊((d + 2 - k : ℕ) : ℝ) / 2⌋ : ℝ) *
      (⌈((d + 2 - k : ℕ) : ℝ) / 2⌉ : ℝ)) < (1 - β) / (α - β)) :
    maxSphericalCodeSize α β d ≤ 2 ^ k * (d + 2 - k) - 1 := by
  obtain ⟨S, hS_card, hS_code⟩ :=
    exists_isSphericalCode_card_eq_maxSphericalCodeSize hα (hβα.trans hα) d
  rw [← hS_card]
  have hr_eq : (d + 1 - k) + 1 = d + 2 - k := by omega
  have hrk_eq : (d + 1 - k) + k = d + 1 := by omega
  let μ : ℝ := (1 - β) / (α - β)
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  have h1_lt_μ : 1 < μ := by
    dsimp only [μ]
    rw [one_lt_div hdiff_pos]
    linarith
  obtain ⟨hM_psd, hM_mem, _, hM_rank⟩ :=
    alphaGraph_matrix_conditions_of_isSphericalCode hβα hβ_neg rfl hS_code
  have hM_rank_le : ((alphaGraph S α).adjMatrix ℝ + μ • (1 : Matrix S S ℝ)).rank ≤
      (d + 1 - k) + k := by
    have hcr : codeRank S ≤ d := codeRank_le_dim S
    change ((alphaGraph S α).adjMatrix ℝ + μ • (1 : Matrix S S ℝ)).rank =
      if allOnes S ⬝ᵥ (drazinInverse ((alphaGraph S α).adjMatrix ℝ + μ • (1 : Matrix S S ℝ)) *ᵥ
          allOnes S) = (α - β) / (-β)
      then codeRank S + 1 else codeRank S at hM_rank
    rw [hM_rank, hrk_eq]
    split_ifs <;> omega
  have hlarge' :
      Real.sqrt ((⌊(((d + 1 - k) + 1 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (⌈(((d + 1 - k) + 1 : ℕ) : ℝ) / 2⌉ : ℝ)) < μ := by
    rw [hr_eq]
    exact hlarge
  have hle := theorem_5_4_inductive k (d + 1 - k) S (alphaGraph S α) h1_lt_μ hlarge' hM_psd hM_mem
    hM_rank_le
  rwa [Fintype.card_coe, hr_eq] at hle

end Theorem54

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuity witness for `theorem_5_3`: the regular octahedron `{±e₀, ±e₁, ±e₂}` in
`ℝ³` (`d = 3`, `α = 0`, `β = -1`) satisfies all hypotheses of `theorem_5_3` and achieves equality
`6 = N_{0,-1}(3)`. -/
theorem octahedron_theorem_5_3_witness :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 3))),
      S.card = 6 ∧ IsSphericalCode S 0 (-1) ∧
      (2 : ℕ) ≤ 3 ∧ (-1 : ℝ) ≤ -1 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (-1 : ℝ) < 0 ∧
      ((0 : ℝ) - (-1)) / (-(-1 : ℝ)) < 1 + 1 / ((3 : ℝ) - 1) ∧
      (S.card : ℝ) ≤ (maxSphericalCodeSize 0 (-1) 3 : ℝ) ∧
      (maxSphericalCodeSize 0 (-1) 3 : ℝ) ≤
        max ((3 : ℝ) + 1) ((-(0 : ℝ) / ((0 : ℝ) - (-1)) + (3 : ℝ)⁻¹)⁻¹ *
          ((1 - (-1 : ℝ)) / ((0 : ℝ) - (-1)))) := by
  obtain ⟨S, hcard, _, hcode, -⟩ := exists_octahedron_sphericalCode
  have hsmall : ((0 : ℝ) - (-1)) / (-(-1 : ℝ)) < 1 + 1 / ((3 : ℝ) - 1) := by norm_num
  have h53 := theorem_5_3 (d := 3) (α := 0) (β := -1) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hsmall
  have hle : S.card ≤ maxSphericalCodeSize 0 (-1) 3 :=
    card_le_maxSphericalCodeSize (by norm_num) (by norm_num) hcode
  exact ⟨S, hcard, hcode, by decide, le_rfl, by norm_num, by norm_num, by norm_num, hsmall,
    by exact_mod_cast hle, h53⟩

/-- Concrete non-vacuity witness for `theorem_5_4`: the regular octahedron in `ℝ³` (`d = 3`,
`k = 2`, `α = 0`, `β = -1`) satisfies all hypotheses of `theorem_5_4` with `6 ≤ 11`. -/
theorem octahedron_theorem_5_4_witness :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 3))),
      S.card = 6 ∧ IsSphericalCode S 0 (-1) ∧
      (2 : ℕ) ≤ 3 + 1 ∧ (-1 : ℝ) ≤ -1 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (-1 : ℝ) < 0 ∧
      Real.sqrt ((⌊((3 + 2 - 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
        (⌈((3 + 2 - 2 : ℕ) : ℝ) / 2⌉ : ℝ)) < (1 - (-1 : ℝ)) / ((0 : ℝ) - (-1)) ∧
      S.card ≤ maxSphericalCodeSize 0 (-1) 3 ∧
      maxSphericalCodeSize 0 (-1) 3 ≤ 2 ^ 2 * (3 + 2 - 2) - 1 := by
  obtain ⟨S, hcard, _, hcode, -⟩ := exists_octahedron_sphericalCode
  have hlarge : Real.sqrt ((⌊((3 + 2 - 2 : ℕ) : ℝ) / 2⌋ : ℝ) *
      (⌈((3 + 2 - 2 : ℕ) : ℝ) / 2⌉ : ℝ)) < (1 - (-1 : ℝ)) / ((0 : ℝ) - (-1)) := by
    have hfl : (⌊((3 + 2 - 2 : ℕ) : ℝ) / 2⌋ : ℝ) = 1 := by
      norm_num [Int.floor_eq_iff]
    have hcl : (⌈((3 + 2 - 2 : ℕ) : ℝ) / 2⌉ : ℝ) = 2 := by
      norm_num [Int.ceil_eq_iff]
    rw [hfl, hcl]
    have hsq : Real.sqrt ((1 : ℝ) * 2) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hrhs : (1 - (-1 : ℝ)) / ((0 : ℝ) - (-1)) = 2 := by norm_num
    exact hsq.trans_eq hrhs.symm
  have h54 := theorem_5_4 (d := 3) (k := 2) (α := 0) (β := -1) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hlarge
  have hle : S.card ≤ maxSphericalCodeSize 0 (-1) 3 :=
    card_le_maxSphericalCodeSize (by norm_num) (by norm_num) hcode
  exact ⟨S, hcard, hcode, by decide, le_rfl, by norm_num, by norm_num, by norm_num, hlarge,
    hle, h54⟩

end NonVacuityWitnesses

end Papers.arxiv_2402_11787
