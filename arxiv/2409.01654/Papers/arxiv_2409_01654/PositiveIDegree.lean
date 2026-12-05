module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PartiteShadow
public import Papers.arxiv_2409_01654.ExtremalConstruction
public import Papers.arxiv_2409_01654.Preliminaries

import Mathlib.Tactic.FinCases
import Papers.arxiv_2409_01654.OddCycleAndPhi331

/-!
# Positive Minimum $i$-Degree Thresholds and Exact Value of $\Phi_{3,3,1}$ for `arXiv:2409.01654`

Formalization of positive minimum $i$-degree thresholds, $\Phi_{3,3,1} = \frac{1}{18}$, and the
uniqueness of $\mathcal{H}_{3,3}(2, m)$ from Xizhi Liu, Jie Ma, Tianhen Wang, and Tianming Zhu,
*Uniquely colorable hypergraphs* (`arXiv:2409.01654`), proved in Lean with standard Lean axioms:

1. **Shadow hypergraph helpers**: isolated-vertex preservation and unique $k$-colorability lift
   from `H.shadowHypergraph`.
2. **$k$-partite Kruskal–Katona**: root-density inequality between $|H|$ and $|\partial_i H|$.
3. **Monotonicity**: normalized $(r - i)$-th root monotonicity of $\Phi_{k,r,i}$.
4. **Codegree reduction**: bounding $\Phi_{k,r,i}$ via $\Phi_{k,i+1}$ when $k \le (4i+2)/3$.
5. **Exact $\Phi_{3,3,1}$ and extremal uniqueness**: $\Phi_{3,3,1} = \frac{1}{18}$ with unique
   extremal $3$-graph $\mathcal{H}_{3,3}(2, m)$.

## Main declarations

- `hasNoIsolatedVertices_shadowHypergraph`, `isUniquelyKColorable_of_shadowHypergraph`
- `k_partite_kruskal_katona`, `k_partite_kruskal_katona_sub`
- `phiIDegree_pos`, `phiIDegree_step_le`, `phiIDegree_step_rpow_le`,
  `phiIDegree_ratio_rpow_le`, `phiIDegree_ratio_rpow_le_sub`, `phiIDegree_le_of_le`
- `phiIDegree_le_of_phiCodegree`, `phiIDegree_le_of_phiCodegree_sub`,
  `mainCodegreeThresholdVal_succ_eq_max`, `mainCodegreeThresholdVal_succ_eq_left`,
  `one_div_sub_mul_mainCodegreeThresholdVal_succ_eq`
- `phiIDegree_three_three_one_eq`, `phi331_extremal_unique`, `phi331_extremal_unique_minPosDegree`

## Source correspondence

- `main.tex`:
  - Lines `361–367`, `3174–3208`: `phiIDegree_step_le`,
    `phiIDegree_step_rpow_le`, `phiIDegree_ratio_rpow_le`, `phiIDegree_ratio_rpow_le_sub`,
    `phiIDegree_le_of_le`.
  - Lines `371–384`, `3212–3229`:
    `phiIDegree_le_of_phiCodegree`, `phiIDegree_le_of_phiCodegree_sub`,
    `mainCodegreeThresholdVal_succ_eq_max`, `mainCodegreeThresholdVal_succ_eq_left`,
    `one_div_sub_mul_mainCodegreeThresholdVal_succ_eq`.
  - Lines `3165–3172`: `k_partite_kruskal_katona`,
    `k_partite_kruskal_katona_sub`.
  - Lines `3278–3283`: `phiIDegree_three_three_one_eq`.
  - Line `3410` (closing remark): `phi331_extremal_unique`, `phi331_extremal_unique_minPosDegree`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Shadow hypergraph colorability and isolation helpers -/

section ShadowHelpers

private lemma edges_iterShadowHypergraph_shadowHypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (j : ℕ) :
    (H.shadowHypergraph.iterShadowHypergraph j).edges =
      (H.iterShadowHypergraph (j + 1)).edges := by
  rw [edges_iterShadowHypergraph, edges_shadowHypergraph, shadow_def,
    ← Function.iterate_succ_apply, ← edges_iterShadowHypergraph]

/-- For `2 ≤ r`, taking the shadow hypergraph preserves `HasNoIsolatedVertices`. -/
theorem hasNoIsolatedVertices_shadowHypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hH : HasNoIsolatedVertices H) :
    HasNoIsolatedVertices H.shadowHypergraph := by
  rw [hasNoIsolatedVertices_iff_exists_mem_edges] at hH ⊢; intro v; rcases hH v with ⟨e, he, hve⟩
  have hpos : 0 < #(e.erase v) := by rw [card_erase_of_mem hve, H.edge_card e he]; omega
  rcases card_pos.mp hpos with ⟨w, hw⟩; rcases mem_erase.mp hw with ⟨hwv, hwe⟩
  exact ⟨e.erase w, edges_shadowHypergraph H ▸ UniformHypergraph.erase_mem_shadow he hwe,
    mem_erase.mpr ⟨hwv.symm, hve⟩⟩

/-- If `1 ≤ r`, `H` is $k$-partite, and `H.shadowHypergraph` is uniquely $k$-colorable, then `H`
is uniquely $k$-colorable. -/
theorem isUniquelyKColorable_of_shadowHypergraph {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 1 ≤ r) (hcol : H.IsKPartite k)
    (huniq : IsUniquelyKColorable k H.shadowHypergraph) : IsUniquelyKColorable k H := by
  rw [isUniquelyKColorable_iff] at huniq ⊢
  exact ⟨hcol, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ homEquiv_complete_iff_exists_perm.mpr
    (homEquiv_complete_iff_exists_perm.mp (huniq.2 ψ₁ ψ₂
      (hψ₁.shadowHypergraph_complete hr) (hψ₂.shadowHypergraph_complete hr)))⟩

end ShadowHelpers

/-! ### 2. $k$-partite Kruskal–Katona shadow inequality -/

section PartiteKruskalKatona

/-- **$k$-partite Kruskal–Katona inequality** for $k$-partite $r$-uniform hypergraphs
($k \ge r > i \ge 1$). -/
theorem k_partite_kruskal_katona {k r i : ℕ} {V : Type*} [DecidableEq V] (hi : 1 ≤ i) (hir : i < r)
    (hrk : r ≤ k) (H : UniformHypergraph r V) (hH : H.IsKPartite k) :
    ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤
      ((#(H.iterShadowHypergraph i).edges : ℝ) / (k.choose (r - i) : ℝ)) ^
        ((1 : ℝ) / ((r - i : ℕ) : ℝ)) :=
  frankl_furedi_kalai_iterShadow hi hir hrk H hH

/-- Real-subtraction exponent form of `k_partite_kruskal_katona`. -/
theorem k_partite_kruskal_katona_sub {k r i : ℕ} {V : Type*} [DecidableEq V] (hi : 1 ≤ i)
    (hir : i < r) (hrk : r ≤ k) (H : UniformHypergraph r V) (hH : H.IsKPartite k) :
    ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤
      ((#(H.iterShadowHypergraph i).edges : ℝ) / (k.choose (r - i) : ℝ)) ^
        ((1 : ℝ) / ((r : ℝ) - (i : ℝ))) := by
  rw [← Nat.cast_sub hir.le]; exact k_partite_kruskal_katona hi hir hrk H hH

end PartiteKruskalKatona

/-! ### 3. Monotonicity of normalized positive $i$-degree thresholds -/

section PositiveIDegreeMonotonicity

private lemma exists_mem_iterShadowHypergraph_card_setLink_eq_minPosDegree {r i : ℕ} {V : Type*}
    [DecidableEq V] {H : UniformHypergraph r V}
    (hne : (H.iterShadowHypergraph (r - i)).edges.Nonempty) :
    ∃ e ∈ (H.iterShadowHypergraph (r - i)).edges, #(H.setLink e).edges = minPosDegree H i :=
  mem_image.mp (by rw [minPosDegree_def]; split_ifs; exact min'_mem _ _)

/-- Strict positivity of $\Phi_{k,r,i}$ for all integers $1 \le i < r \le k$. -/
theorem phiIDegree_pos {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) :
    0 < phiIDegree k r i := by
  have hc : (0 : ℝ) < ((k - i).choose (r - i) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact (mul_pos hc (by positivity)).trans_le (choose_mul_pow_le_phiIDegree hi hir hrk)

/-- Single-step bound on $\Phi_{k,r,i}$ from $\Phi_{k,r-1,i}$ ($1 \le i$, $i + 1 < r \le k$). -/
theorem phiIDegree_step_le {k r i : ℕ} (hi : 1 ≤ i) (hir : i + 1 < r) (hrk : r ≤ k) :
    phiIDegree k r i ≤ ((k - i).choose (r - i) : ℝ) *
      (phiIDegree k (r - 1) i / ((k - i).choose (r - 1 - i) : ℝ)) ^
        (((r - i : ℕ) : ℝ) / ((r - 1 - i : ℕ) : ℝ)) := by
  let a : ℕ := r - i; let b : ℕ := r - 1 - i
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let ca : ℝ := ((k - i).choose a : ℝ); let cb : ℝ := ((k - i).choose b : ℝ)
  have hca_pos : 0 < ca := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcb_pos : 0 < cb := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let B : ℝ := phiIDegree k (r - 1) i / cb
  have hB_pos : 0 < B := div_pos (phiIDegree_pos hi (by omega) (by omega)) hcb_pos
  change phiIDegree k r i ≤ ca * B ^ ((a : ℝ) / (b : ℝ))
  refine (isLeast_phiIDegree hi (by omega) hrk).2 (mem_iDegreeThresholdSet_iff.mpr ?_)
  intro n hkn H hcol hno hlt; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcol_sh : H.shadowHypergraph.IsKPartite k := hcol.shadowHypergraph (by omega)
  have hno_sh := hasNoIsolatedVertices_shadowHypergraph (by omega) hno
  refine isUniquelyKColorable_of_shadowHypergraph (by omega) hcol
    ((mem_iDegreeThresholdSet_iff.mp (isLeast_phiIDegree hi (by omega) (by omega)).1)
      hkn H.shadowHypergraph hcol_sh hno_sh ?_)
  rcases exists_mem_iterShadowHypergraph_card_setLink_eq_minPosDegree
      (edges_iterShadowHypergraph_nonempty (by omega) hno_sh.edges_nonempty) with ⟨e, he_sh, he_min⟩
  have he_H : e ∈ (H.iterShadowHypergraph (r - i)).edges := by
    rwa [edges_iterShadowHypergraph_shadowHypergraph, show r - 1 - i + 1 = r - i by omega] at he_sh
  have he_card : #e = i := by
    have := (H.iterShadowHypergraph (r - i)).edge_card e he_H; omega
  have he_part : (H.setLink e).IsKPartite (k - #e) := hcol.setLink_of_mem_iterShadow_of_lt
    (by omega) (by rw [he_card]; exact he_H)
  have hffk := choose_mul_rpow_le_card_shadow (by omega : 2 ≤ r - #e)
    (by omega : r - #e ≤ k - #e) (H.setLink e) he_part
  rw [shadow_setLink_eq H e, he_min] at hffk
  set mE : ℕ := #(H.setLink e).edges
  rw [he_card, show r - i - 1 = r - 1 - i by omega] at hffk
  change cb * ((mE : ℝ) / ca) ^ ((b : ℝ) / (a : ℝ)) ≤
    (minPosDegree H.shadowHypergraph i : ℝ) at hffk
  have hdeg_le : (minPosDegree H i : ℝ) ≤ (mE : ℝ) :=
    by exact_mod_cast minPosDegree_le_card_setLink he_H
  have hdiv_lt : B ^ ((a : ℝ) / (b : ℝ)) * (n : ℝ) ^ a < (#(H.setLink e).edges : ℝ) / ca := by
    have hlt' : ca * B ^ ((a : ℝ) / (b : ℝ)) * (n : ℝ) ^ a < (minPosDegree H i : ℝ) := hlt
    rw [lt_div_iff₀ hca_pos]; linarith
  have hrpow_lt := Real.rpow_lt_rpow (by positivity) hdiv_lt (div_pos hb_pos ha_pos)
  have hexp1 : ((a : ℝ) / (b : ℝ)) * ((b : ℝ) / (a : ℝ)) = 1 := by
    field_simp [ha_pos.ne', hb_pos.ne']
  have hlhs : (B ^ ((a : ℝ) / (b : ℝ)) * (n : ℝ) ^ a) ^ ((b : ℝ) / (a : ℝ)) = B * (n : ℝ) ^ b := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB_pos.le, hexp1,
      Real.rpow_one, ← Real.rpow_natCast (n : ℝ) a, ← Real.rpow_mul (Nat.cast_nonneg n),
      mul_div_cancel₀ (b : ℝ) ha_pos.ne', Real.rpow_natCast]
  rw [hlhs] at hrpow_lt
  have hcbB : cb * (B * (n : ℝ) ^ b) = phiIDegree k (r - 1) i * (n : ℝ) ^ b := by
    rw [← mul_assoc, mul_div_cancel₀ _ hcb_pos.ne']
  exact (hcbB ▸ mul_lt_mul_of_pos_left hrpow_lt hcb_pos).trans_le hffk

/-- Single-step root-normalized monotonicity of $\Phi_{k,r,i}$ ($1 \le i$, $i + 1 < r \le k$). -/
theorem phiIDegree_step_rpow_le {k r i : ℕ} (hi : 1 ≤ i) (hir : i + 1 < r) (hrk : r ≤ k) :
    (phiIDegree k r i / ((k - i).choose (r - i) : ℝ)) ^ ((1 : ℝ) / ((r - i : ℕ) : ℝ)) ≤
      (phiIDegree k (r - 1) i / ((k - i).choose (r - 1 - i) : ℝ)) ^
        ((1 : ℝ) / ((r - 1 - i : ℕ) : ℝ)) := by
  let a : ℕ := r - i; let b : ℕ := r - 1 - i
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let ca : ℝ := ((k - i).choose a : ℝ); let cb : ℝ := ((k - i).choose b : ℝ)
  have hca_pos : 0 < ca := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcb_pos : 0 < cb := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hA_nonneg : 0 ≤ phiIDegree k r i / ca :=
    div_nonneg (phiIDegree_nonneg hi (by omega) hrk) hca_pos.le
  have hB_nonneg : 0 ≤ phiIDegree k (r - 1) i / cb :=
    div_nonneg (phiIDegree_nonneg hi (by omega) (by omega)) hcb_pos.le
  have hstep : phiIDegree k r i ≤ ca * (phiIDegree k (r - 1) i / cb) ^ ((a : ℝ) / (b : ℝ)) :=
    phiIDegree_step_le hi hir hrk
  have hrpow := Real.rpow_le_rpow hA_nonneg
    ((div_le_iff₀ hca_pos).mpr (mul_comm ca _ ▸ hstep)) (by positivity : 0 ≤ (1 : ℝ) / (a : ℝ))
  have hexp : ((a : ℝ) / (b : ℝ)) * ((1 : ℝ) / (a : ℝ)) = (1 : ℝ) / (b : ℝ) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  rwa [← Real.rpow_mul hB_nonneg, hexp] at hrpow

/-- **Monotonicity of normalized $\Phi_{k,r,i}$** for $1 \le i < r_2 \le r_1 \le k$. -/
theorem phiIDegree_ratio_rpow_le {k r₁ r₂ i : ℕ} (hi : 1 ≤ i) (hir₂ : i < r₂)
    (hr₂₁ : r₂ ≤ r₁) (hr₁k : r₁ ≤ k) :
    (phiIDegree k r₁ i / ((k - i).choose (r₁ - i) : ℝ)) ^ ((1 : ℝ) / ((r₁ - i : ℕ) : ℝ)) ≤
      (phiIDegree k r₂ i / ((k - i).choose (r₂ - i) : ℝ)) ^ ((1 : ℝ) / ((r₂ - i : ℕ) : ℝ)) := by
  induction r₁, hr₂₁ using Nat.le_induction with
  | base => exact le_rfl
  | @succ m hm ih =>
    have hstep := phiIDegree_step_rpow_le (k := k) (r := m + 1) (i := i) hi (by omega) hr₁k
    rw [Nat.add_sub_cancel] at hstep; exact hstep.trans (ih (by omega))

/-- Real-subtraction exponent form of `phiIDegree_ratio_rpow_le`. -/
theorem phiIDegree_ratio_rpow_le_sub {k r₁ r₂ i : ℕ} (hi : 1 ≤ i) (hir₂ : i < r₂)
    (hr₂₁ : r₂ ≤ r₁) (hr₁k : r₁ ≤ k) :
    (phiIDegree k r₁ i / ((k - i).choose (r₁ - i) : ℝ)) ^ ((1 : ℝ) / ((r₁ : ℝ) - (i : ℝ))) ≤
      (phiIDegree k r₂ i / ((k - i).choose (r₂ - i) : ℝ)) ^ ((1 : ℝ) / ((r₂ : ℝ) - (i : ℝ))) := by
  rw [← Nat.cast_sub (by omega : i ≤ r₁), ← Nat.cast_sub hir₂.le]
  exact phiIDegree_ratio_rpow_le hi hir₂ hr₂₁ hr₁k

/-- Upper bound on $\Phi_{k,r_1,i}$ from $\Phi_{k,r_2,i}$ for $1 \le i < r_2 \le r_1 \le k$. -/
theorem phiIDegree_le_of_le {k r₁ r₂ i : ℕ} (hi : 1 ≤ i) (hir₂ : i < r₂)
    (hr₂₁ : r₂ ≤ r₁) (hr₁k : r₁ ≤ k) :
    phiIDegree k r₁ i ≤ ((k - i).choose (r₁ - i) : ℝ) *
      (phiIDegree k r₂ i / ((k - i).choose (r₂ - i) : ℝ)) ^
        (((r₁ - i : ℕ) : ℝ) / ((r₂ - i : ℕ) : ℝ)) := by
  let a₁ : ℕ := r₁ - i; let a₂ : ℕ := r₂ - i
  have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  let c₁ : ℝ := ((k - i).choose a₁ : ℝ); let c₂ : ℝ := ((k - i).choose a₂ : ℝ)
  have hc₁_pos : 0 < c₁ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc₂_pos : 0 < c₂ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hA₁_nonneg : 0 ≤ phiIDegree k r₁ i / c₁ :=
    div_nonneg (phiIDegree_nonneg hi (by omega) hr₁k) hc₁_pos.le
  have hA₂_nonneg : 0 ≤ phiIDegree k r₂ i / c₂ :=
    div_nonneg (phiIDegree_nonneg hi hir₂ (by omega)) hc₂_pos.le
  have hrat : (phiIDegree k r₁ i / c₁) ^ ((1 : ℝ) / (a₁ : ℝ)) ≤
      (phiIDegree k r₂ i / c₂) ^ ((1 : ℝ) / (a₂ : ℝ)) := phiIDegree_ratio_rpow_le hi hir₂ hr₂₁ hr₁k
  have hrpow := Real.rpow_le_rpow (by positivity) hrat ha₁_pos.le
  rw [← Real.rpow_mul hA₁_nonneg, one_div_mul_cancel ha₁_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hA₂_nonneg, one_div_mul_eq_div] at hrpow
  simpa [mul_comm] using (div_le_iff₀ hc₁_pos).mp hrpow

end PositiveIDegreeMonotonicity

/-! ### 4. Reduction of $\Phi_{k,r,i}$ to $\Phi_{k,i+1}$ and regime algebra -/

section CodegreeReduction

/-- General upper bound reducing $\Phi_{k,r,i}$ to $\Phi_{k,i+1}$ ($k \ge r > i \ge 1$). -/
theorem phiIDegree_le_of_phiCodegree {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) :
    phiIDegree k r i ≤
      ((k - i).choose (r - i) : ℝ) * (phiCodegree k (i + 1) / ((k - i : ℕ) : ℝ)) ^ (r - i) := by
  have h := phiIDegree_le_of_le (k := k) (r₁ := r) (r₂ := i + 1) (i := i) hi (by omega)
    (by omega) hrk
  rwa [phiIDegree_succ_self hi, show i + 1 - i = 1 by omega, Nat.choose_one_right,
    Nat.cast_one, div_one, Real.rpow_natCast] at h

/-- Real-subtraction denominator form of `phiIDegree_le_of_phiCodegree`. -/
theorem phiIDegree_le_of_phiCodegree_sub {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) :
    phiIDegree k r i ≤ ((k - i).choose (r - i) : ℝ) *
      (1 / ((k : ℝ) - (i : ℝ)) * phiCodegree k (i + 1)) ^ (r - i) := by
  rw [one_div_mul_eq_div, ← Nat.cast_sub (by omega : i ≤ k)]
  exact phiIDegree_le_of_phiCodegree hi hir hrk

/-- Specialization of `mainCodegreeThresholdVal k (i + 1)`. -/
theorem mainCodegreeThresholdVal_succ_eq_max (k i : ℕ) :
    mainCodegreeThresholdVal k (i + 1) = max (((k : ℝ) - (i : ℝ)) / ((k : ℝ) + 2))
      ((3 * (k : ℝ) - 3 * (i : ℝ) - 2) / (3 * (k : ℝ) - 2)) := by
  rw [mainCodegreeThresholdVal_def]; congr 1 <;> push_cast <;> ring

/-- When $1 \le k \le (4i + 2) / 3$, `mainCodegreeThresholdVal k (i + 1) = (k - i) / (k + 2)`. -/
theorem mainCodegreeThresholdVal_succ_eq_left {k i : ℕ} (hk : 1 ≤ k)
    (hki : (k : ℝ) ≤ (4 * (i : ℝ) + 2) / 3) :
    mainCodegreeThresholdVal k (i + 1) = ((k : ℝ) - (i : ℝ)) / ((k : ℝ) + 2) := by
  rw [mainCodegreeThresholdVal_succ_eq_max]; refine max_eq_left ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- When $i < k \le (4i + 2) / 3$, `(k - i)⁻¹ * mainCodegreeThresholdVal k (i + 1) = (k + 2)⁻¹`. -/
theorem one_div_sub_mul_mainCodegreeThresholdVal_succ_eq {k i : ℕ} (hik : i < k)
    (hki : (k : ℝ) ≤ (4 * (i : ℝ) + 2) / 3) :
    1 / ((k : ℝ) - (i : ℝ)) * mainCodegreeThresholdVal k (i + 1) = 1 / ((k : ℝ) + 2) := by
  rw [mainCodegreeThresholdVal_succ_eq_left (by omega) hki]
  have hik' : (i : ℝ) < (k : ℝ) := by exact_mod_cast hik
  field_simp [show (k : ℝ) - (i : ℝ) ≠ 0 by linarith]

end CodegreeReduction

/-! ### 5. Exact positive $1$-degree threshold $\Phi_{3,3,1} = \frac{1}{18}$ -/

section PhiThreeThreeOne

/-- **Exact value of $\Phi_{3,3,1}$**: $\Phi_{3,3,1} = \frac{1}{18}$. -/
theorem phiIDegree_three_three_one_eq : phiIDegree 3 3 1 = (1 : ℝ) / 18 :=
  le_antisymm phiIDegree_three_three_one_le one_div_eighteen_le_phiIDegree_three_three_one

end PhiThreeThreeOne

/-! ### 6. Uniqueness of the extremal $3$-graph $\mathcal{H}_{3,3}(2, m)$ for $\Phi_{3,3,1}$ -/

section PhiThreeThreeOneExtremalUnique

private lemma fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp

private lemma fin3_eq_of_ne_pair {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdb : d ≠ b) (hdc : d ≠ c) : a = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin3_pair_ne_zero {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by fin_cases a <;> fin_cases b <;> simp_all

private lemma fin3_swap12_props {c : Fin 3} (hc : c ≠ 0) :
    Equiv.swap (1 : Fin 3) 2 c ≠ 0 ∧ c ≠ Equiv.swap (1 : Fin 3) 2 c ∧
      ∀ {d : Fin 3}, d ≠ 0 → d ≠ c → d = Equiv.swap (1 : Fin 3) 2 c := by
  fin_cases c
  · exact absurd rfl hc
  · exact ⟨by decide, by decide, fun {d} _ _ ↦ by fin_cases d <;> simp_all⟩
  · exact ⟨by decide, by decide, fun {d} _ _ ↦ by fin_cases d <;> simp_all⟩

private lemma fin3_mem_pair_or_swap {i j a b : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hne : b ≠ (if i = j then Equiv.swap (1 : Fin 3) 2 else 1) a) :
    (a = i ∧ b = j) ∨ (a = Equiv.swap (1 : Fin 3) 2 i ∧ b = Equiv.swap (1 : Fin 3) 2 j) := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all

private lemma phi331_divisibility {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : UniformHypergraph 3 V} (hcol : H.IsKPartite 3) (hnot_uniq : ¬ IsUniquelyKColorable 3 H)
    (hdeg : (Fintype.card V : ℝ) ^ 2 / 18 ≤ (H.minDegree : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ Fintype.card V = 6 * m ∧ H.minDegree = 2 * m ^ 2 := by
  have hnot_gt : ¬ (Fintype.card V : ℝ) ^ 2 / 18 < (H.minDegree : ℝ) :=
    fun h ↦ hnot_uniq (unique_three_colorable_of_minDegree_gt hcol h)
  have h18 : 18 * H.minDegree = Fintype.card V ^ 2 := Nat.cast_inj.mp
    (by push_cast; linarith : ((18 * H.minDegree : ℕ) : ℝ) = ((Fintype.card V ^ 2 : ℕ) : ℝ))
  have hmod : (Fintype.card V % 6) * (Fintype.card V % 6) % 6 = 0 := by
    rw [← Nat.mul_mod, ← sq, ← h18]; omega
  have hr0 : Fintype.card V % 6 = 0 := by
    generalize hr : Fintype.card V % 6 = r at hmod; have : r < 6 := hr ▸ Nat.mod_lt _ (by decide)
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | norm_num at hmod
  let m := Fintype.card V / 6; have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hn : Fintype.card V = 6 * m := by have := Nat.div_add_mod (Fintype.card V) 6; omega
  have hmul : 18 * H.minDegree = 18 * (2 * m ^ 2) := by rw [h18, hn]; ring
  exact ⟨m, by omega, hn, by omega⟩

private lemma isHom_comp_perm {V : Type*} {H : UniformHypergraph 3 V}
    {ψ : V → Fin 3} (hψ : H.IsHom (complete 3 (Fin 3)) ψ) (σ : Equiv.Perm (Fin 3)) :
    H.IsHom (complete 3 (Fin 3)) (σ ∘ ψ) := by
  classical exact (isAut_iff.mp (isAut_complete_iff_bijective.mpr σ.bijective)).2.comp hψ

private lemma not_homEquiv_comp_perm {V : Type*} {H : UniformHypergraph 3 V} {φ ϑ : V → Fin 3}
    (hnot : ¬ HomEquiv H (complete 3 (Fin 3)) φ ϑ) (σ₁ σ₂ : Equiv.Perm (Fin 3)) :
    ¬ HomEquiv H (complete 3 (Fin 3)) (σ₁ ∘ φ) (σ₂ ∘ ϑ) := fun heq ↦ by
  rcases homEquiv_complete_iff_exists_perm.mp heq with ⟨τ, hτ⟩
  refine hnot (homEquiv_complete_iff_exists_perm.mpr ⟨σ₂.symm * τ * σ₁, fun v ↦ ?_⟩)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.eq_symm_apply]; exact hτ v

private lemma fiberFinset_comp_perm {V : Type*} [Fintype V] (ψ : V → Fin 3)
    (σ : Equiv.Perm (Fin 3)) (c : Fin 3) : fiberFinset (σ ∘ ψ) c = fiberFinset ψ (σ.symm c) := by
  ext v; simp [mem_fiberFinset_iff, Equiv.eq_symm_apply]

private lemma card_fiber_sum_three {V : Type*} [Fintype V] (ψ : V → Fin 3) :
    #(fiberFinset ψ 0) + #(fiberFinset ψ 1) + #(fiberFinset ψ 2) = Fintype.card V := by
  simpa [Fin.sum_univ_three, add_assoc] using (card_filter_mem_eq_sum_card_fiberFinset ψ univ).symm

private lemma exists_perm_max_fiber_zero {V : Type*} [Fintype V] (φ : V → Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ c, #(fiberFinset (σ ∘ φ) c) ≤ #(fiberFinset (σ ∘ φ) 0) := by
  obtain ⟨c₀, _, hc₀⟩ := exists_max_image univ (fun c : Fin 3 ↦ #(fiberFinset φ c)) univ_nonempty
  refine ⟨Equiv.swap c₀ 0, fun c ↦ ?_⟩
  rw [fiberFinset_comp_perm, fiberFinset_comp_perm, Equiv.symm_swap, Equiv.swap_apply_right]
  exact hc₀ _ (mem_univ _)

private lemma rainbow_triple_of_mem {V : Type*} [Fintype V] [DecidableEq V] {ψ : V → Fin 3}
    {e : Finset V} (he3 : #e = 3) (hinj : Set.InjOn ψ (e : Set V)) {c₀ : Fin 3} (c₁ c₂ : Fin 3)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂) {v : V} (hve : v ∈ e) (hv : ψ v = c₀) :
    ∃ u ∈ fiberFinset ψ c₁, ∃ w ∈ fiberFinset ψ c₂, u ∈ e ∧ w ∈ e ∧ e = {v, u, w} := by
  have himg : e.image ψ = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn hinj, he3, Fintype.card_fin])
  rcases mem_image.mp (himg ▸ mem_univ c₁) with ⟨u, hue, hψu⟩
  rcases mem_image.mp (himg ▸ mem_univ c₂) with ⟨w, hwe, hψw⟩
  have hsub : {v, u, w} ⊆ e := fun z hz ↦ (mem_insert.mp hz).elim (· ▸ hve) fun h1 ↦
    (mem_insert.mp h1).elim (· ▸ hue) fun h2 ↦ mem_singleton.mp h2 ▸ hwe
  refine ⟨u, mem_fiberFinset_iff.mpr hψu, w, mem_fiberFinset_iff.mpr hψw, hue, hwe,
    (eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [card_insert_of_notMem (by simp [show v ≠ u from fun h ↦ hc01 (hv.symm.trans (h ▸ hψu)),
    show v ≠ w from fun h ↦ hc02 (hv.symm.trans (h ▸ hψw))]),
    card_pair (fun h : u = w ↦ hc12 (hψu.symm.trans (h ▸ hψw))), he3]

private lemma exists_aligned_inequiv_hom {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = 6 * m)
    (hmin : ∀ v : V, 2 * m ^ 2 ≤ H.degree v) (hcol : H.IsKPartite 3)
    (hnot_uniq : ¬ IsUniquelyKColorable 3 H) :
    ∃ φ' ϑ' : V → Fin 3, H.IsHom (complete 3 (Fin 3)) φ' ∧ H.IsHom (complete 3 (Fin 3)) ϑ' ∧
      ¬ HomEquiv H (complete 3 (Fin 3)) φ' ϑ' ∧
      fiberFinset ϑ' 0 = fiberFinset φ' 0 ∧ 2 * m ≤ #(fiberFinset φ' 0) := by
  rw [isUniquelyKColorable_iff] at hnot_uniq; push Not at hnot_uniq
  obtain ⟨φ₀, ϑ₀, hφ₀, hϑ₀, hnot₀⟩ := hnot_uniq hcol
  obtain ⟨σ₁, hmax_φ⟩ := exists_perm_max_fiber_zero φ₀
  obtain ⟨σ₂, hmax_ϑ⟩ := exists_perm_max_fiber_zero ϑ₀
  have hφ₁ := isHom_comp_perm hφ₀ σ₁; have hϑ₁ := isHom_comp_perm hϑ₀ σ₂
  have hnot₁ := not_homEquiv_comp_perm hnot₀ σ₁ σ₂
  generalize σ₁ ∘ φ₀ = φ₁ at hmax_φ hφ₁ hnot₁; generalize σ₂ ∘ ϑ₀ = ϑ₁ at hmax_ϑ hϑ₁ hnot₁
  wlog hle : #(fiberFinset ϑ₁ 0) ≤ #(fiberFinset φ₁ 0) generalizing φ₁ ϑ₁
  · exact this ϑ₁ hmax_ϑ hϑ₁ φ₁ hmax_φ hφ₁ (fun h ↦ hnot₁ h.symm) (le_of_not_ge hle)
  have hsum_φ := (card_fiber_sum_three φ₁).trans hcard
  have hV0_ge : 2 * m ≤ #(fiberFinset φ₁ 0) := by have := hmax_φ 1; have := hmax_φ 2; omega
  have hmax_V0 : ∀ c, #(fiberFinset ϑ₁ c) ≤ #(fiberFinset φ₁ 0) := fun c ↦ (hmax_ϑ c).trans hle
  by_cases hconst : ∀ x ∈ fiberFinset φ₁ 0, ∀ y ∈ fiberFinset φ₁ 0, ϑ₁ x = ϑ₁ y
  · rcases card_pos.mp (by omega : 0 < #(fiberFinset φ₁ 0)) with ⟨v₀, hv₀⟩
    refine ⟨φ₁, Equiv.swap (ϑ₁ v₀) 0 ∘ ϑ₁, hφ₁, isHom_comp_perm hϑ₁ _,
      not_homEquiv_comp_perm hnot₁ 1 _, (eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_).symm, hV0_ge⟩
    · rw [mem_fiberFinset_iff]; dsimp; rw [hconst v hv v₀ hv₀, Equiv.swap_apply_left]
    · rw [fiberFinset_comp_perm, Equiv.symm_swap, Equiv.swap_apply_right]; exact hmax_V0 (ϑ₁ v₀)
  · push Not at hconst; rcases hconst with ⟨x, hx, y, hy, hxy⟩
    let B : V → Finset (V × V) := fun z ↦
      (fiberFinset φ₁ 1 ×ˢ fiberFinset φ₁ 2).filter (fun p ↦ {z, p.1, p.2} ∈ H.edges)
    have hB_le : ∀ z ∈ fiberFinset φ₁ 0, 2 * m ^ 2 ≤ #(B z) := fun z hz ↦ by
      have hsub : H.incEdges z ⊆ (B z).image (fun p ↦ ({z, p.1, p.2} : Finset V)) := fun e he ↦ by
        rcases mem_incEdges_iff.mp he with ⟨heH, hze⟩
        rcases rainbow_triple_of_mem (H.edge_card e heH) (hφ₁.injOn heH) 1 2 (by decide) (by decide)
            (by decide) hze (mem_fiberFinset_iff.mp hz) with ⟨u, hu, w, hw, _, _, rfl⟩
        exact mem_image.mpr ⟨(u, w), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hw⟩, heH⟩, rfl⟩
      exact ((hmin z).trans_eq (degree_def H z)).trans ((card_le_card hsub).trans card_image_le)
    have hB_disj : ∀ z₁ ∈ fiberFinset φ₁ 0, ∀ z₂ ∈ fiberFinset φ₁ 0,
        ϑ₁ z₁ ≠ ϑ₁ z₂ → Disjoint (B z₁) (B z₂) := fun z₁ hz₁ z₂ hz₂ hne ↦
      disjoint_left.mpr fun ⟨u, w⟩ h1 h2 ↦ by
        simp only [B, mem_filter, mem_product, mem_fiberFinset_iff] at h1 h2 hz₁ hz₂
        rcases h1 with ⟨⟨mu, mw⟩, he₁⟩; have he₂ := h2.2
        have hne' : ∀ (a b : V) {e : Finset V}, e ∈ H.edges → a ∈ e → b ∈ e → φ₁ a ≠ φ₁ b →
            ϑ₁ a ≠ ϑ₁ b := fun a b {_} he ha hb hφ hϑ ↦ hφ (congrArg φ₁ (hϑ₁.injOn he ha hb hϑ))
        exact hne (fin3_eq_of_ne_pair
          (hne' z₁ u he₁ (by simp) (by simp) (by rw [hz₁, mu]; decide))
          (hne' z₁ w he₁ (by simp) (by simp) (by rw [hz₁, mw]; decide))
          (hne' u w he₁ (by simp) (by simp) (by rw [mu, mw]; decide))
          (hne' z₂ u he₂ (by simp) (by simp) (by rw [hz₂, mu]; decide))
          (hne' z₂ w he₂ (by simp) (by simp) (by rw [hz₂, mw]; decide)))
    have hBxy_sub : B x ∪ B y ⊆ fiberFinset φ₁ 1 ×ˢ fiberFinset φ₁ 2 :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h4m2 : 4 * m ^ 2 ≤ #(B x ∪ B y) := by
      rw [card_union_of_disjoint (hB_disj x hx y hy hxy)]; linarith [hB_le x hx, hB_le y hy]
    have hprod_ge : 4 * m ^ 2 ≤ #(fiberFinset φ₁ 1) * #(fiberFinset φ₁ 2) :=
      h4m2.trans ((card_le_card hBxy_sub).trans_eq (card_product _ _))
    have hsizes : #(fiberFinset φ₁ 0) = 2 * m ∧
        #(fiberFinset φ₁ 1) = 2 * m ∧ #(fiberFinset φ₁ 2) = 2 * m := by
      have h12 : #(fiberFinset φ₁ 1) + #(fiberFinset φ₁ 2) ≤ 4 * m := by omega
      have h2 : #(fiberFinset φ₁ 1) = 2 * m ∧ #(fiberFinset φ₁ 2) = 2 * m := by
        zify at hprod_ge h12 hm ⊢
        have hpos : (0 : ℤ) ≤ (#(fiberFinset φ₁ 1) : ℤ) + #(fiberFinset φ₁ 2) := by positivity
        have hsq := sq_nonneg ((#(fiberFinset φ₁ 1) : ℤ) - #(fiberFinset φ₁ 2))
        constructor <;> nlinarith only [hprod_ge, h12, hm, hpos, hsq]
      omega
    have hBxy_eq : B x ∪ B y = fiberFinset φ₁ 1 ×ˢ fiberFinset φ₁ 2 := eq_of_subset_of_card_le
      hBxy_sub (by rw [card_product, hsizes.2.1, hsizes.2.2]; nlinarith only [h4m2])
    obtain ⟨c_miss, hc_x, hc_y⟩ : ∃ c : Fin 3, c ≠ ϑ₁ x ∧ c ≠ ϑ₁ y :=
      (by decide : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b) (ϑ₁ x) (ϑ₁ y)
    have hc_card : #(fiberFinset ϑ₁ c_miss) = 2 * m := by
      have := (card_fiber_sum_three ϑ₁).trans hcard; have := hmax_V0 0
      have := hmax_V0 1; have := hmax_V0 2; rcases fin3_cases c_miss with rfl | rfl | rfl <;> omega
    have hV0_miss : ∀ z ∈ fiberFinset φ₁ 0, ϑ₁ z ≠ c_miss := fun z hz hzc ↦ by
      have hdisj_all : Disjoint (fiberFinset φ₁ 1 ×ˢ fiberFinset φ₁ 2) (B z) := hBxy_eq ▸
        disjoint_union_left.mpr ⟨hB_disj x hx z hz (hzc ▸ hc_x.symm),
          hB_disj y hy z hz (hzc ▸ hc_y.symm)⟩
      have hBz := card_eq_zero.mpr (disjoint_self.mp (hdisj_all.mono_left (filter_subset _ _)))
      have := hB_le z hz; nlinarith only [this, hBz, hm]
    have hV12_miss : ∀ u ∈ fiberFinset φ₁ 1, ∀ w ∈ fiberFinset φ₁ 2,
        ¬ (ϑ₁ u = c_miss ∧ ϑ₁ w = c_miss) := fun u hu w hw ⟨hu_c, hw_c⟩ ↦ by
      have huw_ne : u ≠ w := fun h ↦ absurd
        ((mem_fiberFinset_iff.mp hu).symm.trans (h ▸ mem_fiberFinset_iff.mp hw)) (by decide)
      have hmem : (u, w) ∈ B x ∪ B y := hBxy_eq.symm ▸ mem_product.mpr ⟨hu, hw⟩
      rcases mem_union.mp hmem with hB | hB <;>
        exact huw_ne (hϑ₁.injOn (mem_filter.mp hB).2 (by simp) (by simp) (hu_c.trans hw_c.symm))
    rcases card_pos.mp (by omega : 0 < #(fiberFinset ϑ₁ c_miss)) with ⟨v₁, hv₁⟩
    let i : Fin 3 := φ₁ v₁; have hi0 : i ≠ 0 := fun h0 ↦
      hV0_miss v₁ (mem_fiberFinset_iff.mpr h0) (mem_fiberFinset_iff.mp hv₁)
    have hi_card : #(fiberFinset φ₁ i) = 2 * m := by
      rcases fin3_cases i with hi | hi | hi <;> [exact absurd hi hi0;
        (rw [hi]; exact hsizes.2.1); (rw [hi]; exact hsizes.2.2)]
    have hsub_miss : fiberFinset ϑ₁ c_miss ⊆ fiberFinset φ₁ i := fun w hw ↦ by
      rw [mem_fiberFinset_iff]; by_contra hwi
      have hw0 : φ₁ w ≠ 0 := fun h0 ↦
        hV0_miss w (mem_fiberFinset_iff.mpr h0) (mem_fiberFinset_iff.mp hw)
      rcases fin3_pair_ne_zero hi0 hw0 (Ne.symm hwi) with ⟨hi1, hw2⟩ | ⟨hi2, hw1⟩
      · exact hV12_miss v₁ (mem_fiberFinset_iff.mpr hi1) w (mem_fiberFinset_iff.mpr hw2)
          ⟨mem_fiberFinset_iff.mp hv₁, mem_fiberFinset_iff.mp hw⟩
      · exact hV12_miss w (mem_fiberFinset_iff.mpr hw1) v₁ (mem_fiberFinset_iff.mpr hi2)
          ⟨mem_fiberFinset_iff.mp hw, mem_fiberFinset_iff.mp hv₁⟩
    refine ⟨Equiv.swap i 0 ∘ φ₁, Equiv.swap c_miss 0 ∘ ϑ₁, isHom_comp_perm hφ₁ _,
      isHom_comp_perm hϑ₁ _, not_homEquiv_comp_perm hnot₁ _ _, ?_, ?_⟩
    · rw [fiberFinset_comp_perm, fiberFinset_comp_perm, Equiv.symm_swap, Equiv.symm_swap,
        Equiv.swap_apply_right, Equiv.swap_apply_right,
        eq_of_subset_of_card_le hsub_miss (by omega)]
    · rw [fiberFinset_comp_perm, Equiv.symm_swap, Equiv.swap_apply_right, hi_card]

private lemma phi331_part_sizes_eq {m n0 a b c d : ℕ} (hm : 1 ≤ m) (hn0_ge : 2 * m ≤ n0)
    (hsum : a + b + c + d + n0 = 6 * m) (ha : 2 * m ^ 2 ≤ n0 * a) (hb : 2 * m ^ 2 ≤ n0 * b)
    (hc : 2 * m ^ 2 ≤ n0 * c) (hd : 2 * m ^ 2 ≤ n0 * d) (habcd : 2 * m ^ 2 ≤ a * d + b * c) :
    n0 = 2 * m ∧ a = m ∧ b = m ∧ c = m ∧ d = m := by
  have hn0_eq : n0 = 2 * m := by
    zify at hm hn0_ge hsum ha hb hc hd habcd ⊢
    let s1 : ℤ := a + d; let s2 : ℤ := b + c; let t : ℤ := n0 - 2 * m
    have h1 : 0 ≤ (n0 : ℤ) ^ 2 * (s1 ^ 2 + s2 ^ 2 - 8 * m ^ 2) := mul_nonneg (sq_nonneg _)
      (by dsimp [s1, s2]; nlinarith only [habcd, sq_nonneg ((a : ℤ) - d), sq_nonneg ((b : ℤ) - c)])
    have h2 : 0 ≤ 2 * ((n0 : ℤ) * s1 - 4 * m ^ 2) * ((n0 : ℤ) * s2 - 4 * m ^ 2) :=
      mul_nonneg (by dsimp [s1]; linarith) (by dsimp [s2]; linarith)
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht4 : 0 ≤ 4 * (m : ℤ) - t := by
      dsimp [t]; linarith [show (0 : ℤ) ≤ a + b + c + d by positivity]
    have hm2 : 1 ≤ (m : ℤ) ^ 2 := by nlinarith only [hm]
    have hfac : 16 ≤ t ^ 2 * (4 * m - t) + 12 * (m : ℤ) ^ 2 * t + 16 * (m : ℤ) ^ 3 := by
      have hq1 := mul_nonneg (sq_nonneg t) ht4; have hq2 := mul_nonneg (sq_nonneg (m : ℤ)) ht0
      nlinarith only [hm, hm2, hq1, hq2]
    have hid : (n0 : ℤ) ^ 2 * (s1 ^ 2 + s2 ^ 2 - 8 * m ^ 2) +
        2 * ((n0 : ℤ) * s1 - 4 * m ^ 2) * ((n0 : ℤ) * s2 - 4 * m ^ 2) +
        t * (t ^ 2 * (4 * m - t) + 12 * (m : ℤ) ^ 2 * t + 16 * (m : ℤ) ^ 3) = 0 := by
      rw [show (n0 : ℤ) = 2 * m + t by dsimp [t]; ring,
        show s2 = 4 * m - t - s1 by dsimp [s1, s2, t]; linarith]; ring
    have ht_eq : t = 0 := by nlinarith only [ht0, hfac, h1, h2, hid]
    dsimp [t] at ht_eq; linarith
  subst hn0_eq; have : m ≤ a ∧ m ≤ b ∧ m ≤ c ∧ m ≤ d := ⟨by nlinarith only [ha, hm],
    by nlinarith only [hb, hm], by nlinarith only [hc, hm], by nlinarith only [hd, hm]⟩
  exact ⟨rfl, by omega, by omega, by omega, by omega⟩

private lemma mem_extremalHypergraph_three_three_two_iff_injOn {m : ℕ}
    {e : Finset (ExtremalVertex 3 2 m)} :
    e ∈ (extremalHypergraph 3 3 2 m).edges ↔ #e = 3 ∧
      Set.InjOn (extremalColoring₁ (by decide : 2 ≤ 3)) (e : Set (ExtremalVertex 3 2 m)) ∧
      Set.InjOn (extremalColoring₂ (by decide : 2 ≤ 3)) (e : Set (ExtremalVertex 3 2 m)) := by
  let ψ₁ : ExtremalVertex 3 2 m → Fin 3 := extremalColoring₁ (by decide : 2 ≤ 3)
  let ψ₂ : ExtremalVertex 3 2 m → Fin 3 := extremalColoring₂ (by decide : 2 ≤ 3)
  refine ⟨fun he ↦ ⟨(extremalHypergraph 3 3 2 m).edge_card e he,
      (extremalColoring₁_isHom (by decide)).injOn he,
      (extremalColoring₂_isHom (by decide)).injOn he⟩, fun ⟨he3, hinj1, hinj2⟩ ↦ ?_⟩
  refine (mem_extremalHypergraph_edges_iff (by decide)).mpr ⟨he3, ?_⟩; by_contra hnot
  rcases not_subset.mp (fun h1 ↦ hnot (Or.inl ⟨h1, hinj1⟩)) with ⟨_ | ⟨b₁, s₁, c₁⟩, hxe, hxU₁⟩
  · exact hxU₁ inl_mem_extremalU₁
  · rcases not_subset.mp (fun h2 ↦ hnot (Or.inr ⟨h2, hinj1⟩)) with ⟨_ | ⟨b₂, s₂, c₂⟩, hye, hyU₂⟩
    · exact hyU₂ inl_mem_extremalU₂
    · have hs₁ : s₁ = 1 := by have := mt inr_mem_extremalU₁_iff.mpr hxU₁; fin_cases s₁ <;> simp_all
      have hs₂ : s₂ = 0 := by have := mt inr_mem_extremalU₂_iff.mpr hyU₂; fin_cases s₂ <;> simp_all
      subst hs₁ hs₂; have h1 : ψ₁ (Sum.inr (b₁, 1, c₁)) ≠ ψ₁ (Sum.inr (b₂, 0, c₂)) :=
        fun h ↦ by cases hinj1 hxe hye h
      have h2 : ψ₂ (Sum.inr (b₁, 1, c₁)) ≠ ψ₂ (Sum.inr (b₂, 0, c₂)) :=
        fun h ↦ by cases hinj2 hxe hye h
      simp only [ψ₁, ψ₂, extremalColoring₁_inr, extremalColoring₂_inr] at h1 h2
      fin_cases b₁ <;> fin_cases b₂ <;> simp_all

private lemma aligned_rainbow_triple {V : Type*} [Fintype V] [DecidableEq V]
    {φ' ϑ' : V → Fin 3} (hϑ0_iff : ∀ v : V, ϑ' v = 0 ↔ φ' v = 0) {e : Finset V} (he3 : #e = 3)
    (hinjφ : Set.InjOn φ' (e : Set V)) (hinjϑ : Set.InjOn ϑ' (e : Set V)) :
    ∃ v₀ ∈ fiberFinset φ' 0, ∃ p ∈ ((fiberFinset φ' 1 ∩ fiberFinset ϑ' 1) ×ˢ
        (fiberFinset φ' 2 ∩ fiberFinset ϑ' 2)) ∪
        ((fiberFinset φ' 1 ∩ fiberFinset ϑ' 2) ×ˢ (fiberFinset φ' 2 ∩ fiberFinset ϑ' 1)),
      v₀ ∈ e ∧ e = {v₀, p.1, p.2} := by
  have himg : e.image φ' = univ := eq_univ_of_card _ (by rw [card_image_of_injOn hinjφ, he3]; rfl)
  rcases mem_image.mp (himg ▸ mem_univ (0 : Fin 3)) with ⟨v₀, hv₀e, hφv₀⟩
  rcases rainbow_triple_of_mem he3 hinjφ 1 2 (by decide) (by decide) (by decide) hv₀e hφv₀ with
    ⟨a, ha, b, hb, hae, hbe, rfl⟩
  have hϑa0 : ϑ' a ≠ 0 := mt (hϑ0_iff a).mp (by rw [mem_fiberFinset_iff.mp ha]; decide)
  have hϑb0 : ϑ' b ≠ 0 := mt (hϑ0_iff b).mp (by rw [mem_fiberFinset_iff.mp hb]; decide)
  have hϑab : ϑ' a ≠ ϑ' b := fun h ↦ absurd (hinjϑ hae hbe h ▸ mem_fiberFinset_iff.mp hb)
    (by rw [mem_fiberFinset_iff.mp ha]; decide)
  refine ⟨v₀, mem_fiberFinset_iff.mpr hφv₀, (a, b), ?_, hv₀e, rfl⟩
  rcases fin3_pair_ne_zero hϑa0 hϑb0 hϑab with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [mem_fiberFinset_iff, *]

private lemma iso_extremalHypergraph_of_aligned {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : UniformHypergraph 3 V} {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card V = 6 * m)
    (hmin_eq : H.minDegree = 2 * m ^ 2) {φ' ϑ' : V → Fin 3} (hφ' : H.IsHom (complete 3 (Fin 3)) φ')
    (hϑ' : H.IsHom (complete 3 (Fin 3)) ϑ') (hnot : ¬ HomEquiv H (complete 3 (Fin 3)) φ' ϑ')
    (hfib0 : fiberFinset ϑ' 0 = fiberFinset φ' 0) (hV0_ge : 2 * m ≤ #(fiberFinset φ' 0)) :
    Nonempty (H.Iso (extremalHypergraph 3 3 2 m)) := by
  have hϑ0_iff : ∀ v : V, ϑ' v = 0 ↔ φ' v = 0 :=
    fun v ↦ by simpa [mem_fiberFinset_iff] using Finset.ext_iff.mp hfib0 v
  let Vij : Fin 3 → Fin 3 → Finset V := fun i j ↦ fiberFinset φ' i ∩ fiberFinset ϑ' j
  let P := (Vij 1 1 ×ˢ Vij 2 2) ∪ (Vij 1 2 ×ˢ Vij 2 1); let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hdeg_vij : ∀ {i j : Fin 3}, i ≠ 0 → j ≠ 0 → ∀ u ∈ Vij i j,
      2 * m ^ 2 ≤ #(fiberFinset φ' 0) * #(Vij (τ i) (τ j)) := fun {i j} hi hj u hu ↦ by
    rcases mem_inter.mp hu with ⟨hu_i, hu_j⟩
    have hφu := mem_fiberFinset_iff.mp hu_i; have hϑu := mem_fiberFinset_iff.mp hu_j
    have hsub : H.incEdges u ⊆ (fiberFinset φ' 0 ×ˢ Vij (τ i) (τ j)).image
        (fun q : V × V ↦ ({u, q.1, q.2} : Finset V)) := fun e he ↦ by
      rcases mem_incEdges_iff.mp he with ⟨heH, hue⟩
      rcases rainbow_triple_of_mem (H.edge_card e heH) (hφ'.injOn heH) 0 (τ i) hi
          (fin3_swap12_props hi).2.1 (fin3_swap12_props hi).1.symm hue hφu with
        ⟨v₀, hv₀, w, hw, _, _, rfl⟩
      have hφv0 := mem_fiberFinset_iff.mp hv₀; have hφw := mem_fiberFinset_iff.mp hw
      have hinjϑ := hϑ'.injOn heH
      have hϑw0 : ϑ' w ≠ 0 := fun h ↦ (fin3_swap12_props hi).1
        (hφw.symm.trans (hinjϑ (by simp) (by simp) (h.trans ((hϑ0_iff v₀).mpr hφv0).symm) ▸ hφv0))
      have hϑwj : ϑ' w ≠ j := fun h ↦ (fin3_swap12_props hi).2.1.symm
        (hφw.symm.trans (hinjϑ (by simp) (by simp) (h.trans hϑu.symm) ▸ hφu))
      exact mem_image.mpr ⟨(v₀, w), mem_product.mpr ⟨hv₀, mem_inter.mpr
        ⟨hw, mem_fiberFinset_iff.mpr ((fin3_swap12_props hj).2.2 hϑw0 hϑwj)⟩⟩, rfl⟩
    exact (hmin_eq ▸ (H.minDegree_le_degree u).trans_eq (degree_def H u)).trans
      (((card_le_card hsub).trans card_image_le).trans_eq (card_product _ _))
  have hex_ne : ∀ σ : Equiv.Perm (Fin 3), σ 0 = 0 → ∃ v : V, φ' v ≠ 0 ∧ ϑ' v ≠ σ (φ' v) := by
    intro σ hσ0; by_contra h; push Not at h
    refine hnot (homEquiv_complete_iff_exists_perm.mpr ⟨σ, fun v ↦ ?_⟩)
    by_cases hv0 : φ' v = 0 <;> [rw [hv0, hσ0, (hϑ0_iff v).mpr hv0]; exact h v hv0]
  have hlower_vij : ∀ {i j : Fin 3}, i ≠ 0 → j ≠ 0 →
      2 * m ^ 2 ≤ #(fiberFinset φ' 0) * #(Vij i j) := fun {i j} hi hj ↦ by
    let σ : Equiv.Perm (Fin 3) := if i = j then τ else 1
    rcases hex_ne σ (by dsimp [σ, τ]; split_ifs <;> decide) with ⟨v, hv0, hne⟩
    have hϑ0 : ϑ' v ≠ 0 := fun h ↦ hv0 ((hϑ0_iff v).mp h)
    rcases fin3_mem_pair_or_swap hi hj hv0 hϑ0 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb := hdeg_vij hi hj v
        (mem_inter.mpr ⟨mem_fiberFinset_iff.mpr h1, mem_fiberFinset_iff.mpr h2⟩)
      rcases card_pos.mp (by nlinarith only [hb, hm] : 0 < #(Vij (τ i) (τ j))) with ⟨u, hu⟩
      have hu' := hdeg_vij (fin3_swap12_props hi).1 (fin3_swap12_props hj).1 u hu
      dsimp only [τ] at hu'; rwa [Equiv.swap_apply_self, Equiv.swap_apply_self] at hu'
    · have hv' := hdeg_vij (fin3_swap12_props hi).1 (fin3_swap12_props hj).1 v
        (mem_inter.mpr ⟨mem_fiberFinset_iff.mpr h1, mem_fiberFinset_iff.mpr h2⟩)
      dsimp only [τ] at hv'; rwa [Equiv.swap_apply_self, Equiv.swap_apply_self] at hv'
  have hpart_i : ∀ i : Fin 3, i ≠ 0 → #(fiberFinset φ' i) = #(Vij i 1) + #(Vij i 2) := fun i hi ↦ by
    have hunion : Vij i 1 ∪ Vij i 2 = fiberFinset φ' i := by
      ext v; simp only [Vij, mem_union, mem_inter, mem_fiberFinset_iff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
      have hϑne : ϑ' v ≠ 0 := fun h ↦ hi (hv.symm.trans ((hϑ0_iff v).mp h))
      rcases fin3_cases (ϑ' v) with h | h | h <;>
        [exact absurd h hϑne; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩]
    rw [← hunion, card_union_of_disjoint (disjoint_left.mpr fun v hv1 hv2 ↦ absurd
      ((mem_fiberFinset_iff.mp (mem_inter.mp hv1).2).symm.trans
        (mem_fiberFinset_iff.mp (mem_inter.mp hv2).2)) (by decide))]
  have hsum_all : #(Vij 1 1) + #(Vij 1 2) + #(Vij 2 1) + #(Vij 2 2) + #(fiberFinset φ' 0) =
      6 * m := by
    have := hpart_i 1 (by decide); have := hpart_i 2 (by decide)
    have := (card_fiber_sum_three φ').trans hcard; omega
  rcases card_pos.mp (by omega : 0 < #(fiberFinset φ' 0)) with ⟨v₀, hv₀⟩
  have hV0_bound : 2 * m ^ 2 ≤ #(Vij 1 1) * #(Vij 2 2) + #(Vij 1 2) * #(Vij 2 1) := by
    have hsub : H.incEdges v₀ ⊆ P.image (fun p : V × V ↦ ({v₀, p.1, p.2} : Finset V)) := by
      intro e he; rcases mem_incEdges_iff.mp he with ⟨heH, hv₀e⟩
      rcases aligned_rainbow_triple hϑ0_iff (H.edge_card e heH) (hφ'.injOn heH) (hϑ'.injOn heH)
        with ⟨v₀', hv₀', p, hpP, hv₀'e, he_eq⟩
      have hv_eq := hφ'.injOn heH hv₀'e hv₀e
        ((mem_fiberFinset_iff.mp hv₀').trans (mem_fiberFinset_iff.mp hv₀).symm)
      exact mem_image.mpr ⟨p, hpP, (hv_eq ▸ he_eq).symm⟩
    exact (hmin_eq ▸ (H.minDegree_le_degree v₀).trans_eq (degree_def H v₀)).trans
      (((card_le_card hsub).trans card_image_le).trans
        ((card_union_le _ _).trans (by rw [card_product, card_product])))
  obtain ⟨hV0_eq, h11_eq, h12_eq, h21_eq, h22_eq⟩ := phi331_part_sizes_eq hm hV0_ge hsum_all
    (hlower_vij (by decide) (by decide)) (hlower_vij (by decide) (by decide))
    (hlower_vij (by decide) (by decide)) (hlower_vij (by decide) (by decide)) hV0_bound
  have hfloor : ⌊(2 : ℝ) * (m : ℝ)⌋₊ = 2 * m := by
    rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hcard_ij : ∀ {i j : Fin 3}, i ≠ 0 → j ≠ 0 → #(Vij i j) = m := fun {i j} hi hj ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hi | exact absurd rfl hj | assumption
  let e0 : {v : V // v ∈ fiberFinset φ' 0} ≃ Fin ⌊(2 : ℝ) * (m : ℝ)⌋₊ :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_coe, hV0_eq, hfloor]))
  let eR : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → {v : V // v ∈ Vij i j} ≃ Fin m := fun i j hi hj ↦
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_coe, hcard_ij hi hj]))
  let bOf (i : Fin 3) : Fin 2 := if i = 1 then 0 else 1
  let sOf (i j : Fin 3) : Fin 2 := if i = j then 0 else 1
  let toFun : V → ExtremalVertex 3 2 m := fun v ↦
    if h0 : φ' v = 0 then Sum.inl (0, e0 ⟨v, mem_fiberFinset_iff.mpr h0⟩)
    else Sum.inr (bOf (φ' v), sOf (φ' v) (ϑ' v), eR (φ' v) (ϑ' v) h0
      (fun h ↦ h0 ((hϑ0_iff v).mp h))
      ⟨v, mem_inter.mpr ⟨mem_fiberFinset_iff.mpr rfl, mem_fiberFinset_iff.mpr rfl⟩⟩)
  have hcol1 : ∀ v : V, extremalColoring₁ (by decide : 2 ≤ 3) (toFun v) = φ' v := fun v ↦ by
    dsimp only [toFun]; split_ifs with h0
    · rw [extremalColoring₁_inl]; exact h0.symm
    · rw [extremalColoring₁_inr]; dsimp only [bOf]
      rcases fin3_cases (φ' v) with hc | hc | hc <;>
        [exact absurd hc h0; (rw [hc]; decide); (rw [hc]; decide)]
  have hcol2 : ∀ v : V, extremalColoring₂ (by decide : 2 ≤ 3) (toFun v) = ϑ' v := fun v ↦ by
    dsimp only [toFun]; split_ifs with h0
    · rw [extremalColoring₂_inl]; exact ((hϑ0_iff v).mpr h0).symm
    · have hϑ0 : ϑ' v ≠ 0 := fun h ↦ h0 ((hϑ0_iff v).mp h)
      rw [extremalColoring₂_inr]; dsimp only [bOf, sOf]
      rcases fin3_cases (φ' v) with hc | hc | hc <;> rcases fin3_cases (ϑ' v) with hd | hd | hd
      all_goals first | exact absurd hc h0 | exact absurd hd hϑ0 | (rw [hc, hd]; decide)
  have hto_inr : ∀ {w : V} {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (hφw : φ' w = i)
      (hϑw : ϑ' w = j), toFun w = Sum.inr (bOf i, sOf i j, eR i j hi hj
        ⟨w, mem_inter.mpr ⟨mem_fiberFinset_iff.mpr hφw, mem_fiberFinset_iff.mpr hϑw⟩⟩) := by
    intro w i j hi _ hφw hϑw; subst hφw hϑw; simp [toFun, hi]
  have hinj : Function.Injective toFun := fun u v huv ↦ by
    have hφuv : φ' u = φ' v := by rw [← hcol1 u, huv, hcol1 v]
    have hϑuv : ϑ' u = ϑ' v := by rw [← hcol2 u, huv, hcol2 v]
    by_cases h0 : φ' v = 0
    · simp only [toFun, hφuv.trans h0, h0, ↓reduceDIte] at huv
      exact Subtype.ext_iff.mp (e0.injective (Prod.ext_iff.mp (Sum.inl.inj huv)).2)
    · have hϑ0 : ϑ' v ≠ 0 := fun h ↦ h0 ((hϑ0_iff v).mp h)
      rw [hto_inr h0 hϑ0 hφuv hϑuv, hto_inr h0 hϑ0 rfl rfl] at huv
      exact Subtype.ext_iff.mp ((eR (φ' v) (ϑ' v) h0 hϑ0).injective
        (Prod.ext_iff.mp (Prod.ext_iff.mp (Sum.inr.inj huv)).2).2)
  let eIso : V ≃ ExtremalVertex 3 2 m := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr
      ⟨hinj, hcard.trans (card_extremalVertex_three_two m).symm⟩)
  let E_cand := (univ.powersetCard 3).filter
    (fun e : Finset V ↦ Set.InjOn φ' (e : Set V) ∧ Set.InjOn ϑ' (e : Set V))
  have hSub_cand : H.edges ⊆ E_cand := fun e he ↦ mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, H.edge_card e he⟩, hφ'.injOn he, hϑ'.injOn he⟩
  have hCand_le : #E_cand ≤ 4 * m ^ 3 := by
    have hsub : E_cand ⊆ (fiberFinset φ' 0 ×ˢ P).image (fun q ↦ ({q.1, q.2.1, q.2.2} : Finset V)) :=
      fun e he ↦ by
        rcases mem_filter.mp he with ⟨he3, hiφ, hiϑ⟩
        rcases aligned_rainbow_triple hϑ0_iff (mem_powersetCard.mp he3).2 hiφ hiϑ with
          ⟨v₀', hv₀', p, hpP, _, rfl⟩
        exact mem_image.mpr ⟨(v₀', p), mem_product.mpr ⟨hv₀', hpP⟩, rfl⟩
    have hP_le : #P ≤ 2 * m ^ 2 := (card_union_le _ _).trans
      (by rw [card_product, card_product, h11_eq, h12_eq, h21_eq, h22_eq]; nlinarith only)
    exact ((card_le_card hsub).trans card_image_le).trans
      (by rw [card_product, hV0_eq]; nlinarith only [hP_le])
  have hEdges_ge : 4 * m ^ 3 ≤ #H.edges := by
    have hmul := card_mul_minDegree_le H; rw [hcard, hmin_eq] at hmul; nlinarith only [hmul]
  have hEdges_eq : H.edges = E_cand := eq_of_subset_of_card_le hSub_cand (hCand_le.trans hEdges_ge)
  refine ⟨⟨eIso, fun e he3 ↦ ?_⟩⟩
  rw [hEdges_eq, mem_filter, mem_powersetCard, mem_extremalHypergraph_three_three_two_iff_injOn]
  simp only [subset_univ, he3, card_map, true_and]
  have hinj_iff : ∀ (ψ : ExtremalVertex 3 2 m → Fin 3) (χ : V → Fin 3), (∀ v, ψ (eIso v) = χ v) →
      (Set.InjOn χ (e : Set V) ↔ Set.InjOn ψ (e.map eIso.toEmbedding : Set _)) :=
    fun ψ χ hEq ↦ ⟨fun h x hx y hy hxy ↦ by
      rcases mem_map.mp (mem_coe.mp hx) with ⟨u, hu, rfl⟩
      rcases mem_map.mp (mem_coe.mp hy) with ⟨v, hv, rfl⟩
      simp only [Equiv.coe_toEmbedding, hEq] at hxy ⊢; exact congrArg eIso (h hu hv hxy),
    fun h u hu v hv huv ↦ eIso.injective (h (mem_coe.mpr (mem_map.mpr ⟨u, hu, rfl⟩))
      (mem_coe.mpr (mem_map.mpr ⟨v, hv, rfl⟩)) (by simpa [hEq] using huv))⟩
  exact and_congr (hinj_iff _ _ hcol1) (hinj_iff _ _ hcol2)

/-- **Extremal uniqueness for $\Phi_{3,3,1} = \frac{1}{18}$**: every $3$-colorable $3$-uniform
hypergraph $H$ on a nonempty finite vertex set $V$ with $\delta(H) \ge |V|^2 / 18$ that is not
uniquely $3$-colorable satisfies $|V| = 6m$, $\delta(H) = 2m^2$, and
$H \cong \mathcal{H}_{3,3}(2, m)$ for some integer $m \ge 1$. -/
theorem phi331_extremal_unique {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : UniformHypergraph 3 V} (hcol : H.IsKPartite 3)
    (hnot_uniq : ¬ IsUniquelyKColorable 3 H)
    (hdeg : (Fintype.card V : ℝ) ^ 2 / 18 ≤ (H.minDegree : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ Fintype.card V = 6 * m ∧ H.minDegree = 2 * m ^ 2 ∧
      Nonempty (H.Iso (extremalHypergraph 3 3 2 m)) := by
  obtain ⟨m, hm, hcard, hmin_eq⟩ := phi331_divisibility hcol hnot_uniq hdeg
  obtain ⟨φ', ϑ', hφ', hϑ', hnot, hfib0, hV0_ge⟩ :=
    exists_aligned_inequiv_hom hm hcard (fun v ↦ hmin_eq ▸ H.minDegree_le_degree v) hcol hnot_uniq
  exact ⟨m, hm, hcard, hmin_eq,
    iso_extremalHypergraph_of_aligned hm hcard hmin_eq hφ' hϑ' hnot hfib0 hV0_ge⟩

/-- Positive $1$-degree form of `phi331_extremal_unique`: every isolated-vertex-free $3$-colorable
$3$-uniform hypergraph $H$ on $|V| \ge 3$ vertices with
$\delta_1^+(H) \ge \frac{1}{18} |V|^{3 - 1}$ that is not uniquely $3$-colorable satisfies
$|V| = 6m$, $\delta_1^+(H) = 2m^2$, and $H \cong \mathcal{H}_{3,3}(2, m)$ for some $m \ge 1$. -/
theorem phi331_extremal_unique_minPosDegree {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 3 ≤ Fintype.card V) (hcol : H.IsKPartite 3)
    (hno : HasNoIsolatedVertices H) (hnot_uniq : ¬ IsUniquelyKColorable 3 H)
    (hdeg : (1 / 18 : ℝ) * (Fintype.card V : ℝ) ^ (3 - 1) ≤ (minPosDegree H 1 : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ Fintype.card V = 6 * m ∧ minPosDegree H 1 = 2 * m ^ 2 ∧
      Nonempty (H.Iso (extremalHypergraph 3 3 2 m)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin_eq : minPosDegree H 1 = H.minDegree := minPosDegree_one_eq_minDegree (by decide) hno
  obtain ⟨m, hm, hn, hmin, hiso⟩ := phi331_extremal_unique hcol hnot_uniq (by
    rw [hmin_eq] at hdeg
    simpa [show (3 - 1 : ℕ) = 2 by decide, div_eq_mul_inv, mul_comm] using hdeg)
  exact ⟨m, hm, hn, hmin_eq.trans hmin, hiso⟩

end PhiThreeThreeOneExtremalUnique

end Papers.arxiv_2409_01654
