module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Chain
public import Papers.arxiv_2405_04330.GECPComplexity

/-!
# Local / Near-Local Max-Volume Path Termination and Length Bounds (`arXiv:2405.04330`)

Formalizes the algorithmic path analysis from Sections 2.2, 5, 5.1.2, and 5.2 of Anil Damle, Silke
Glas, Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- Volume-improving steps `IsVolumeImprovingStep` along `volumeSubmatrixGraph` (`alg:localMaxVol`,
  `alg:NearLocalMaxVol`), exact QR column-graph degree `k(n - k)` (`§5.2`), and finite termination
  (`exists_nearLocalMaxVol_path`, `exists_localMaxVol_path`).
- GECP-initialized near-local max-volume path-length bound (`gecp_nearMaxVol_pathLength_le`,
  `§5.1.2`) via `gecp_volume_lower_bound_repaired`.
- CPQR-initialized near-local max-volume path-length bound (`cpqr_nearMaxVol_pathLength_le`,
  `§5.2`) via `cpqr_volume_lower_bound_repaired`.

## Formalization Notes

- In Section 5.1.2, the path-length bound omits the outer factor `k` inherited from the
  exponent `k` in `lem:GECPvolume`; `gecp_nearMaxVol_pathLength_le` proves the repaired bound.
- In Section 5.2, the path-length formula `k log_γ(2) + log_γ(n - k)/2` follows Gu and Eisenstat
  (1996, Thm. 7.2) without exponent `k`, whereas the paper's self-contained bound gives outer factor
  `k` and constant `2^(k + 1) √((k + 1)(n - k))` as proved in `cpqr_nearMaxVol_pathLength_le`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. Volume-Improving Paths and Termination (`alg:localMaxVol`, `alg:NearLocalMaxVol`) -/

section VolumePaths

/-- A single volume-improving swap step in `volumeSubmatrixGraph` (`alg:localMaxVol` for `γ = 1`,
`alg:NearLocalMaxVol` for `γ > 1`): `v` is adjacent to `u` and `γ * vol(A[u]) < vol(A[v])`. -/
def IsVolumeImprovingStep {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (u v : SubmatrixNode m n p q) : Prop :=
  (volumeSubmatrixGraph m n p q).Adj u v ∧
    γ * Matrix.matrixVolume (submatrixOf A u) < Matrix.matrixVolume (submatrixOf A v)

theorem isVolumeImprovingStep_def {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (u v : SubmatrixNode m n p q) :
    IsVolumeImprovingStep A γ u v ↔
      (volumeSubmatrixGraph m n p q).Adj u v ∧
        γ * Matrix.matrixVolume (submatrixOf A u) < Matrix.matrixVolume (submatrixOf A v) :=
  Iff.rfl

/-- Column-swap graph degree in QR (`p = m`): every `m × k` node has exactly `k * (n - k)`
neighbors (`§5.2`). -/
theorem columnGraph_degree_eq (m n k : ℕ) (u : SubmatrixNode m n m k) :
    (volumeSubmatrixGraph m n m k).degree u = k * (n - k) := by
  rw [volumeSubmatrixGraph_degree, Nat.sub_self, mul_zero, zero_add, one_mul, Nat.add_sub_cancel]

/-- Any `p × q` submatrix `A[u]` has volume bounded by `∏ j < min p q, σ_j(A)`. -/
theorem matrixVolume_submatrixOf_le_prod_sv {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n p q) :
    Matrix.matrixVolume (submatrixOf A u) ≤
      ∏ j : Fin (min p q), Matrix.matrixSingularValue A j.1 := by
  rw [submatrixOf_def]
  exact Matrix.matrixVolume_submatrix_le A
    (u.1.1.orderEmbOfFin u.1.2).injective (u.2.1.orderEmbOfFin u.2.2).injective

/-- Any `k × k` submatrix `A[u]` has volume bounded by `∏ j < k, σ_j(A)`. -/
theorem matrixVolume_submatrixOf_kk_le_prod_sv {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : SubmatrixNode m n k k) :
    Matrix.matrixVolume (submatrixOf A u) ≤ ∏ j : Fin k, Matrix.matrixSingularValue A j.1 := by
  refine (matrixVolume_submatrixOf_le_prod_sv A u).trans_eq ?_
  rw [← (finCongr (min_self k)).prod_comp]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

/-- For `k ≤ m`, any `m × k` column submatrix `A[u]` has volume bounded by `∏ j < k, σ_j(A)`. -/
theorem matrixVolume_submatrixOf_mk_le_prod_sv {m n k : ℕ} (hk : k ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (u : SubmatrixNode m n m k) :
    Matrix.matrixVolume (submatrixOf A u) ≤ ∏ j : Fin k, Matrix.matrixSingularValue A j.1 := by
  refine (matrixVolume_submatrixOf_le_prod_sv A u).trans_eq ?_
  rw [← (finCongr (min_eq_right hk)).prod_comp]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

/-- Along any nonempty chain of `γ`-improving steps (`0 ≤ γ`), the endpoint volume grows by at
least `γ ^ (path.length - 1)`. -/
theorem volume_amp_of_chain {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ {path : List (SubmatrixNode m n p q)} (hne : path ≠ []),
      path.IsChain (IsVolumeImprovingStep A γ) →
      γ ^ (path.length - 1) * Matrix.matrixVolume (submatrixOf A (path.head hne)) ≤
        Matrix.matrixVolume (submatrixOf A (path.getLast hne))
  | [], hne, _ => absurd rfl hne
  | [u], _, _ => by simp
  | u :: v :: rest, _, hchain => by
    have hstep : IsVolumeImprovingStep A γ u v := List.IsChain.rel hchain
    have hrest : (v :: rest).IsChain (IsVolumeImprovingStep A γ) := hchain.tail
    have hih := volume_amp_of_chain hγ (List.cons_ne_nil v rest) hrest
    have hlen : (u :: v :: rest).length - 1 = ((v :: rest).length - 1) + 1 := by simp
    have hpow_nn : 0 ≤ γ ^ ((v :: rest).length - 1) := pow_nonneg hγ _
    have hstep_le : γ * Matrix.matrixVolume (submatrixOf A u) ≤
        Matrix.matrixVolume (submatrixOf A v) := hstep.2.le
    calc γ ^ ((u :: v :: rest).length - 1) *
          Matrix.matrixVolume (submatrixOf A ((u :: v :: rest).head _))
        = γ ^ ((v :: rest).length - 1) * (γ * Matrix.matrixVolume (submatrixOf A u)) := by
          rw [List.head_cons, hlen, pow_succ]; ring
      _ ≤ γ ^ ((v :: rest).length - 1) * Matrix.matrixVolume (submatrixOf A v) :=
          mul_le_mul_of_nonneg_left hstep_le hpow_nn
      _ ≤ Matrix.matrixVolume (submatrixOf A ((v :: rest).getLast (List.cons_ne_nil v rest))) :=
          hih
      _ = Matrix.matrixVolume (submatrixOf A ((u :: v :: rest).getLast _)) := by
          rw [List.getLast_cons (List.cons_ne_nil v rest)]

private lemma chain_head_lt_mem_tail {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ}
    (hγ : 1 ≤ γ) :
    ∀ {u : SubmatrixNode m n p q} {rest : List (SubmatrixNode m n p q)},
      0 < Matrix.matrixVolume (submatrixOf A u) →
      (u :: rest).IsChain (IsVolumeImprovingStep A γ) →
      ∀ w ∈ rest, Matrix.matrixVolume (submatrixOf A u) < Matrix.matrixVolume (submatrixOf A w)
  | _, [], _, _, w, hw => absurd hw List.not_mem_nil
  | u, v :: tail, hu_pos, hchain, w, hw => by
    have hstep : IsVolumeImprovingStep A γ u v := List.IsChain.rel hchain
    have huv : Matrix.matrixVolume (submatrixOf A u) < Matrix.matrixVolume (submatrixOf A v) :=
      lt_of_le_of_lt (le_mul_of_one_le_left hu_pos.le hγ) hstep.2
    rcases List.mem_cons.mp hw with rfl | hw_tail
    · exact huv
    · have hv_pos : 0 < Matrix.matrixVolume (submatrixOf A v) := hu_pos.trans huv
      exact huv.trans (chain_head_lt_mem_tail hγ hv_pos hchain.tail w hw_tail)

/-- For `1 ≤ γ` starting from a nonzero-volume node, every path of `γ`-improving steps visits
pairwise distinct nodes (`path.Nodup`). -/
theorem nodup_of_isVolumeImprovingStep_chain {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ} (hγ : 1 ≤ γ) :
    ∀ {path : List (SubmatrixNode m n p q)} (hne : path ≠ []),
      0 < Matrix.matrixVolume (submatrixOf A (path.head hne)) →
      path.IsChain (IsVolumeImprovingStep A γ) →
      path.Nodup
  | [], hne, _, _ => absurd rfl hne
  | u :: rest, _, hu_pos, hchain => by
    refine List.nodup_cons.mpr ⟨fun hu_mem ↦ ?_, ?_⟩
    · exact lt_irrefl _ (chain_head_lt_mem_tail hγ hu_pos hchain u hu_mem)
    · cases rest with
      | nil => exact List.nodup_nil
      | cons v tail =>
        have hv_pos : 0 < Matrix.matrixVolume (submatrixOf A v) :=
          hu_pos.trans (chain_head_lt_mem_tail hγ hu_pos hchain v List.mem_cons_self)
        exact nodup_of_isVolumeImprovingStep_chain hγ (List.cons_ne_nil v tail) hv_pos hchain.tail

/-- Any path of `γ`-improving steps (`1 ≤ γ`) starting at a positive-volume submatrix has length at
most `m.choose p * n.choose q`. -/
theorem length_le_card_of_isVolumeImprovingStep_chain {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ} (hγ : 1 ≤ γ)
    {path : List (SubmatrixNode m n p q)} (hne : path ≠ [])
    (hpos : 0 < Matrix.matrixVolume (submatrixOf A (path.head hne)))
    (hchain : path.IsChain (IsVolumeImprovingStep A γ)) :
    path.length ≤ m.choose p * n.choose q := by
  have hnodup := nodup_of_isVolumeImprovingStep_chain hγ hne hpos hchain
  exact hnodup.length_le_card.trans_eq (volumeSubmatrixGraph_card m n p q)

private lemma exists_nearLocalMaxVol_path_aux {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {γ : ℝ} (hγ : 1 ≤ γ) (N : ℕ) :
    ∀ u₀ : SubmatrixNode m n p q,
      (Finset.univ.filter fun w : SubmatrixNode m n p q ↦
        Matrix.matrixVolume (submatrixOf A u₀) < Matrix.matrixVolume (submatrixOf A w)).card ≤ N →
      0 < Matrix.matrixVolume (submatrixOf A u₀) →
      ∃ (path : List (SubmatrixNode m n p q)) (uEnd : SubmatrixNode m n p q),
        ∃ hne : path ≠ [],
          path.head hne = u₀ ∧ path.getLast hne = uEnd ∧
          path.IsChain (IsVolumeImprovingStep A γ) ∧
          IsNearLocalMaxVolSubmatrix A uEnd γ := by
  induction N with
  | zero =>
    intro u₀ hcard hu₀
    have hempty : (Finset.univ.filter fun w : SubmatrixNode m n p q ↦
        Matrix.matrixVolume (submatrixOf A u₀) < Matrix.matrixVolume (submatrixOf A w)) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hnear : IsNearLocalMaxVolSubmatrix A u₀ γ := by
      rw [isNearLocalMaxVolSubmatrix_iff_adj hγ]
      refine ⟨hu₀, fun v _ ↦ ?_⟩
      have hnot : ¬ Matrix.matrixVolume (submatrixOf A u₀) <
          Matrix.matrixVolume (submatrixOf A v) := by
        intro hlt
        have hmem : v ∈ Finset.univ.filter fun w : SubmatrixNode m n p q ↦
            Matrix.matrixVolume (submatrixOf A u₀) < Matrix.matrixVolume (submatrixOf A w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty v hmem
      exact (not_lt.mp hnot).trans (le_mul_of_one_le_left hu₀.le hγ)
    exact ⟨[u₀], u₀, List.cons_ne_nil u₀ [], rfl, rfl, List.isChain_singleton u₀, hnear⟩
  | succ N ih =>
    intro u₀ hcard hu₀
    by_cases hnear : IsNearLocalMaxVolSubmatrix A u₀ γ
    · exact ⟨[u₀], u₀, List.cons_ne_nil u₀ [], rfl, rfl, List.isChain_singleton u₀, hnear⟩
    · rw [isNearLocalMaxVolSubmatrix_iff_adj hγ] at hnear
      push Not at hnear
      obtain ⟨v, hadj, hv_lt⟩ := hnear hu₀
      have hv_gt : Matrix.matrixVolume (submatrixOf A u₀) <
          Matrix.matrixVolume (submatrixOf A v) :=
        lt_of_le_of_lt (le_mul_of_one_le_left hu₀.le hγ) hv_lt
      have hv_pos : 0 < Matrix.matrixVolume (submatrixOf A v) := hu₀.trans hv_gt
      let S0 := Finset.univ.filter fun w : SubmatrixNode m n p q ↦
        Matrix.matrixVolume (submatrixOf A u₀) < Matrix.matrixVolume (submatrixOf A w)
      let S1 := Finset.univ.filter fun w : SubmatrixNode m n p q ↦
        Matrix.matrixVolume (submatrixOf A v) < Matrix.matrixVolume (submatrixOf A w)
      have hsub : S1 ⊂ S0 := by
        refine Finset.ssubset_iff_of_subset (fun w hw ↦ ?_) |>.mpr ⟨v, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            hv_gt.trans (Finset.mem_filter.mp hw).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_gt⟩
        · intro hv_mem
          exact lt_irrefl _ (Finset.mem_filter.mp hv_mem).2
      have hS0 : S0.card ≤ N + 1 := hcard
      have hcard_lt : S1.card < S0.card := Finset.card_lt_card hsub
      have hcard1 : S1.card ≤ N := by omega
      obtain ⟨rest, uEnd, hne_rest, hhead_rest, hlast_rest, hchain_rest, hnear_end⟩ :=
        ih v hcard1 hv_pos
      have hstep : IsVolumeImprovingStep A γ u₀ v := ⟨hadj, hv_lt⟩
      have hchain_cons : (u₀ :: rest).IsChain (IsVolumeImprovingStep A γ) := by
        refine hchain_rest.cons fun y hy ↦ ?_
        have hy_eq : y = v := by
          cases rest with
          | nil => exact absurd rfl hne_rest
          | cons hd tl =>
            simp only [List.head?_cons, Option.mem_some_iff] at hy
            rw [List.head_cons] at hhead_rest
            rcases hy with rfl
            exact hhead_rest
        exact hy_eq ▸ hstep
      refine ⟨u₀ :: rest, uEnd, List.cons_ne_nil u₀ rest, rfl, ?_, hchain_cons, hnear_end⟩
      rw [List.getLast_cons hne_rest]
      exact hlast_rest

/-- **Finite termination of Algorithm 2 (`alg:NearLocalMaxVol`)**: starting from any positive-volume
`p × q` submatrix `u₀` with `1 ≤ γ`, there exists a finite chain of `γ`-improving steps ending at
a `γ`-near-local maximum volume submatrix `uEnd`. -/
theorem exists_nearLocalMaxVol_path {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {γ : ℝ}
    (hγ : 1 ≤ γ) (u₀ : SubmatrixNode m n p q)
    (hu₀ : 0 < Matrix.matrixVolume (submatrixOf A u₀)) :
    ∃ (path : List (SubmatrixNode m n p q)) (uEnd : SubmatrixNode m n p q),
      ∃ hne : path ≠ [],
        path.head hne = u₀ ∧ path.getLast hne = uEnd ∧
        path.IsChain (IsVolumeImprovingStep A γ) ∧
        IsNearLocalMaxVolSubmatrix A uEnd γ :=
  exists_nearLocalMaxVol_path_aux A hγ _ u₀ le_rfl hu₀

/-- **Finite termination of Algorithm 1 (`alg:localMaxVol`)**: starting from any positive-volume
`p × q` submatrix `u₀`, there exists a finite chain of strictly volume-increasing steps ending at a
local maximum volume submatrix `uEnd`. -/
theorem exists_localMaxVol_path {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u₀ : SubmatrixNode m n p q) (hu₀ : 0 < Matrix.matrixVolume (submatrixOf A u₀)) :
    ∃ (path : List (SubmatrixNode m n p q)) (uEnd : SubmatrixNode m n p q),
      ∃ hne : path ≠ [],
        path.head hne = u₀ ∧ path.getLast hne = uEnd ∧
        path.IsChain (IsVolumeImprovingStep A 1) ∧
        IsLocalMaxVolSubmatrix A uEnd := by
  simpa only [isLocalMaxVolSubmatrix_def] using exists_nearLocalMaxVol_path A le_rfl u₀ hu₀

end VolumePaths

/-! ### 2. GECP and CPQR Near-Local MaxVol Path-Length Bounds (`§5.1.2`, `§5.2`) -/

section PathLengthBounds

private lemma logb_sqrt_of_nonneg {b x : ℝ} (hx : 0 ≤ x) :
    Real.logb b (Real.sqrt x) = Real.logb b x / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hx_pos]
    ring

/-- **GECP-initialized near-local max-volume path-length bound (repaired `§5.1.2`)**: starting from
any GECP pivot `F : PartialLU A k` (`k < min m n`) with `1 < γ`, any `γ`-improving path has at most
`k * ((k + 1) log_γ(4) + log_γ(k + ρ_{k+1}) + log_γ(m - k)/2 + log_γ(n - k)/2)` steps. -/
theorem gecp_nearMaxVol_pathLength_le {m n k : ℕ} {γ : ℝ} (hγ : 1 < γ) (hk_mn : k < min m n)
    {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) (hG : IsGECPPivot F)
    {path : List (SubmatrixNode m n k k)} (hne : path ≠ [])
    (hhead : path.head hne = nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
      ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
    (hchain : path.IsChain (IsVolumeImprovingStep A γ)) :
    ((path.length - 1 : ℕ) : ℝ) ≤ (k : ℝ) *
      (((k + 1 : ℕ) : ℝ) * Real.logb γ 4 +
        Real.logb γ ((k : ℝ) + gecpGrowth (k + 1)) +
        Real.logb γ ((m - k : ℕ) : ℝ) / 2 +
        Real.logb γ ((n - k : ℕ) : ℝ) / 2) := by
  let I0 : Fin k ↪ Fin m := (headEmb F.hk_m).trans F.rowPerm.toEmbedding
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  let u0 : SubmatrixNode m n k k := nodeOfEmb I0 J0
  have hA11_eq : A.submatrix I0 J0 = F.A11 := by
    ext a b
    simp [I0, J0, PartialLU.A11_def, PartialLU.permuted_def, permMatrix_mul_mul_permMatrix_apply]
  have hvol_u0 : Matrix.matrixVolume (submatrixOf A u0) = Matrix.matrixVolume F.A11 := by
    rw [matrixVolume_submatrixOf_nodeOfEmb, hA11_eq]
  have hvol_pos : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
    rw [hvol_u0, Matrix.matrixVolume_eq_abs_det]
    exact abs_pos.mpr F.hA11_det.ne_zero
  let P : ℝ := ∏ j : Fin k, Matrix.matrixSingularValue A j.1
  have hP_pos : 0 < P :=
    lt_of_lt_of_le hvol_pos (matrixVolume_submatrixOf_kk_le_prod_sv A u0)
  have hamp := volume_amp_of_chain (zero_le_one.trans hγ.le) hne hchain
  rw [hhead] at hamp
  have hlast_le : Matrix.matrixVolume (submatrixOf A (path.getLast hne)) ≤ P :=
    matrixVolume_submatrixOf_kk_le_prod_sv A (path.getLast hne)
  let C : ℝ := (4 : ℝ) ^ (k + 1) * ((k : ℝ) + gecpGrowth (k + 1)) *
    Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))
  have hmk_pos : 0 < m - k := by omega
  have hnk_pos : 0 < n - k := by omega
  have hρ_pos : 0 < gecpGrowth (k + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_gecpGrowth (Nat.succ_pos k))
  have hC_pos : 0 < C := by positivity
  have hgecp := gecp_volume_lower_bound_repaired hk_mn F hG
  rw [← hvol_u0] at hgecp
  have hchain_le : γ ^ (path.length - 1) * ((1 / C ^ k) * P) ≤ P := by
    calc γ ^ (path.length - 1) * ((1 / C ^ k) * P)
        ≤ γ ^ (path.length - 1) * Matrix.matrixVolume (submatrixOf A u0) :=
          mul_le_mul_of_nonneg_left hgecp (pow_nonneg (zero_le_one.trans hγ.le) _)
      _ ≤ Matrix.matrixVolume (submatrixOf A (path.getLast hne)) := hamp
      _ ≤ P := hlast_le
  have hdiv_le : γ ^ (path.length - 1) / C ^ k ≤ 1 := by
    have hmul : (γ ^ (path.length - 1) / C ^ k) * P ≤ 1 * P := by
      rw [one_mul]; simpa only [div_eq_mul_inv, one_div, one_mul, mul_assoc] using hchain_le
    exact le_of_mul_le_mul_right hmul hP_pos
  have hpow_le : γ ^ (path.length - 1) ≤ C ^ k :=
    (div_le_one (pow_pos hC_pos k)).mp hdiv_le
  have hlog : Real.logb γ (γ ^ (path.length - 1)) ≤ Real.logb γ (C ^ k) :=
    Real.logb_le_logb_of_le hγ (pow_pos (zero_lt_one.trans hγ) _) hpow_le
  rw [Real.logb_pow, Real.logb_self_eq_one hγ, mul_one, Real.logb_pow] at hlog
  have hlogC : Real.logb γ C =
      ((k + 1 : ℕ) : ℝ) * Real.logb γ 4 +
        Real.logb γ ((k : ℝ) + gecpGrowth (k + 1)) +
        Real.logb γ ((m - k : ℕ) : ℝ) / 2 +
        Real.logb γ ((n - k : ℕ) : ℝ) / 2 := by
    have h4_ne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hkρ_ne : (k : ℝ) + gecpGrowth (k + 1) ≠ 0 := by positivity
    have h4k_ne : (4 : ℝ) ^ (k + 1) * ((k : ℝ) + gecpGrowth (k + 1)) ≠ 0 :=
      mul_ne_zero h4_ne hkρ_ne
    have hsqrt_ne : Real.sqrt (((m - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) ≠ 0 := by positivity
    have hmk_ne : ((m - k : ℕ) : ℝ) ≠ 0 := by positivity
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [C]
    rw [Real.logb_mul h4k_ne hsqrt_ne, Real.logb_mul h4_ne hkρ_ne, Real.logb_pow,
      logb_sqrt_of_nonneg (by positivity), Real.logb_mul hmk_ne hnk_ne, add_div]
    push_cast
    ring
  rwa [hlogC] at hlog

/-- **CPQR-initialized near-local max-volume path-length bound (`§5.2`)**: starting from any CPQR
pivot `F : PartialQR A k` (`k < n`) with `1 < γ`, any `γ`-improving path has at most
`k * ((k + 1) log_γ(2) + (log_γ(k + 1) + log_γ(n - k)) / 2)` steps. -/
theorem cpqr_nearMaxVol_pathLength_le {m n k : ℕ} {γ : ℝ} (hγ : 1 < γ) (hk_n : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) (hC : IsCPQRPivot F)
    {path : List (SubmatrixNode m n m k)} (hne : path ≠ [])
    (hhead : path.head hne = nodeOfEmb (Function.Embedding.refl (Fin m))
      ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))
    (hchain : path.IsChain (IsVolumeImprovingStep A γ)) :
    ((path.length - 1 : ℕ) : ℝ) ≤ (k : ℝ) *
      (((k + 1 : ℕ) : ℝ) * Real.logb γ 2 +
        (Real.logb γ ((k + 1 : ℕ) : ℝ) + Real.logb γ ((n - k : ℕ) : ℝ)) / 2) := by
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  let u0 : SubmatrixNode m n m k := nodeOfEmb (Function.Embedding.refl (Fin m)) J0
  have hsel_eq : A.submatrix id J0 = F.selectedCols := by
    ext a b
    change A a (F.colPerm.symm (headEmb F.hk_n b)) =
      (A * F.colPerm.permMatrix ℝ) a (headEmb F.hk_n b)
    have hmul : (A * F.colPerm.permMatrix ℝ) a (headEmb F.hk_n b) =
        ((1 : Equiv.Perm (Fin m)).permMatrix ℝ * A * F.colPerm.permMatrix ℝ) a
          (headEmb F.hk_n b) := by
      rw [Matrix.permMatrix_one, Matrix.one_mul]
    rw [hmul, permMatrix_mul_mul_permMatrix_apply]
    rfl
  have hvol_u0 : Matrix.matrixVolume (submatrixOf A u0) = Matrix.matrixVolume F.selectedCols := by
    rw [matrixVolume_submatrixOf_nodeOfEmb]
    simpa [Function.Embedding.coe_refl] using congrArg Matrix.matrixVolume hsel_eq
  have hQ1 : F.Q1ᵀ * F.Q1 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using F.hQ1
  have hvol_sel : Matrix.matrixVolume F.selectedCols = |F.R11.det| := by
    have hsq : Matrix.matrixVolume F.selectedCols ^ 2 = F.R11.det ^ 2 := by
      rw [F.selectedCols_eq, Matrix.matrixVolume_sq_eq_det_transpose_mul_self F.hk_m]
      have hgr : (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11) = F.R11ᵀ * F.R11 := by
        calc (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11)
            = F.R11ᵀ * (F.Q1ᵀ * F.Q1) * F.R11 := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = F.R11ᵀ * F.R11 := by rw [hQ1, Matrix.mul_one]
      rw [hgr, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← Real.sqrt_sq (Matrix.matrixVolume_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  have hvol_pos : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
    rw [hvol_u0, hvol_sel]
    exact abs_pos.mpr F.hR11_det.ne_zero
  let P : ℝ := ∏ j : Fin k, Matrix.matrixSingularValue A j.1
  have hP_pos : 0 < P :=
    lt_of_lt_of_le hvol_pos (matrixVolume_submatrixOf_mk_le_prod_sv F.hk_m A u0)
  have hamp := volume_amp_of_chain (zero_le_one.trans hγ.le) hne hchain
  rw [hhead] at hamp
  have hlast_le : Matrix.matrixVolume (submatrixOf A (path.getLast hne)) ≤ P :=
    matrixVolume_submatrixOf_mk_le_prod_sv F.hk_m A (path.getLast hne)
  let C : ℝ := (2 : ℝ) ^ (k + 1) * Real.sqrt (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))
  have hnk_pos : 0 < n - k := by omega
  have hC_pos : 0 < C := by positivity
  have hcpqr := cpqr_volume_lower_bound_repaired hk_n F hC
  rw [← hvol_u0] at hcpqr
  have hchain_le : γ ^ (path.length - 1) * ((1 / C ^ k) * P) ≤ P := by
    calc γ ^ (path.length - 1) * ((1 / C ^ k) * P)
        ≤ γ ^ (path.length - 1) * Matrix.matrixVolume (submatrixOf A u0) :=
          mul_le_mul_of_nonneg_left hcpqr (pow_nonneg (zero_le_one.trans hγ.le) _)
      _ ≤ Matrix.matrixVolume (submatrixOf A (path.getLast hne)) := hamp
      _ ≤ P := hlast_le
  have hdiv_le : γ ^ (path.length - 1) / C ^ k ≤ 1 := by
    have hmul : (γ ^ (path.length - 1) / C ^ k) * P ≤ 1 * P := by
      rw [one_mul]; simpa only [div_eq_mul_inv, one_div, one_mul, mul_assoc] using hchain_le
    exact le_of_mul_le_mul_right hmul hP_pos
  have hpow_le : γ ^ (path.length - 1) ≤ C ^ k :=
    (div_le_one (pow_pos hC_pos k)).mp hdiv_le
  have hlog : Real.logb γ (γ ^ (path.length - 1)) ≤ Real.logb γ (C ^ k) :=
    Real.logb_le_logb_of_le hγ (pow_pos (zero_lt_one.trans hγ) _) hpow_le
  rw [Real.logb_pow, Real.logb_self_eq_one hγ, mul_one, Real.logb_pow] at hlog
  have hlogC : Real.logb γ C =
      ((k + 1 : ℕ) : ℝ) * Real.logb γ 2 +
        (Real.logb γ ((k + 1 : ℕ) : ℝ) + Real.logb γ ((n - k : ℕ) : ℝ)) / 2 := by
    have h2_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hsqrt_ne : Real.sqrt (((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)) ≠ 0 := by positivity
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [C]
    rw [Real.logb_mul h2_ne hsqrt_ne, Real.logb_pow, logb_sqrt_of_nonneg (by positivity),
      Real.logb_mul hk1_ne hnk_ne]
  rwa [hlogC] at hlog

end PathLengthBounds

end Papers.arxiv_2405_04330
