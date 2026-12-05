module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarula Chang, Jianxi Li, Yirong Zheng, "A
   characterization on trees $T$ with $m(T, \lambda)=p(T)-2$", arXiv:2403.17715,
   https://arxiv.org/abs/2403.17715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17715.Defs

/-!
# Path Graph Spectra, $\Gamma_0(\lambda)$ and $\Gamma^2_0(\lambda)$, and Theorem 1.1

This module formalizes Lemma 2.4 (`\label{2.4}`, `p-2-0325.tex:384-388`), the spectral and
structural characterizations of the base path families $\Gamma_0(\lambda)$ and
$\Gamma^2_0(\lambda)$, and the tree case of Theorem 1.1 (`\label{1.1}`, `p-2-0325.tex:112-115`,
139-141) from Sarula Chang, Jianxi Li, and Yirong Zheng,
*"A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$"* (`arXiv:2403.17715v1`):

- **Path graph degree and vertex counts**: `degree_pathGraph_le_two`,
  `degree_pathGraph_eq_one_iff`, `pendantCount_pathGraph`, `majorCount_pathGraph`, and
  `deleteVertex_pathGraph_pendant_iso`.
- **Lemma 2.4 and $\Gamma_0(\lambda)$, $\Gamma^2_0(\lambda)$**:
  `lemma2_4_isEigenvalue_pathGraph_iff`, `lemma2_4_eigenvalueMultiplicity_pathGraph_le_one`,
  `lemma2_4_eigenvalueMultiplicity_pathGraph_eq_one_iff`,
  `inGammaZero_iff_isPathGraph_and_isEigenvalue`, `eigenvalueMultiplicity_eq_one_of_inGammaZero`,
  and `eigenvalueMultiplicity_eq_zero_of_inGammaTwoZero`.
- **Theorem 1.1 for trees**: `two_le_pendantCount_of_isTree`,
  `tree_eigenvalueMultiplicity_le_pendantCount_sub_one`, and
  `theorem1_1_tree_eigenvalueMultiplicity_le`.
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Matrix Polynomial

universe u v

/-! ### 1. Path Graph Degree Counts and Endpoint Deletion -/

section PathGraphCounts

variable {V : Type u}

/-- Every vertex in `pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two (n : ℕ) (v : Fin n) :
    (pathGraph n).degree v ≤ 2 := by
  by_cases hn : n ≤ 1
  · have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
    have hempty : (pathGraph n).neighborFinset v = ∅ := by
      ext w
      simp [Subsingleton.elim w v]
    rw [← card_neighborFinset_eq_degree, hempty]
    simp
  · push Not at hn
    by_cases hv : v.val + 1 < n
    · have hsub : (pathGraph n).neighborFinset v ⊆
          ({⟨v.val - 1, by omega⟩, ⟨v.val + 1, hv⟩} : Finset (Fin n)) := by
        intro w hw
        rw [mem_neighborFinset, pathGraph_adj] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : (pathGraph n).neighborFinset v ⊆ ({⟨v.val - 1, by omega⟩} : Finset (Fin n)) := by
        intro w hw
        rw [mem_neighborFinset, pathGraph_adj] at hw
        simp only [Finset.mem_singleton, Fin.ext_iff]
        have := w.isLt
        omega
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by simp)

/-- For `n ≥ 2`, the neighbor finset of vertex `0` in `pathGraph n` is `{1}`. -/
private lemma neighborFinset_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) (v : Fin n) (hv : v.val = 0) :
    (pathGraph n).neighborFinset v = {⟨1, by omega⟩} := by
  ext w
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff, hv]
  omega

/-- For `n ≥ 2`, the neighbor finset of vertex `n - 1` in `pathGraph n` is `{n - 2}`. -/
private lemma neighborFinset_pathGraph_last {n : ℕ} (hn : 2 ≤ n) (v : Fin n)
    (hv : v.val = n - 1) :
    (pathGraph n).neighborFinset v = {⟨n - 2, by omega⟩} := by
  ext w
  have hw := w.isLt
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff, hv]
  omega

/-- For `0 < v < n - 1`, the neighbor finset of `v` in `pathGraph n` is `{v - 1, v + 1}`. -/
private lemma neighborFinset_pathGraph_interior {n : ℕ} (v : Fin n) (h0 : 0 < v.val)
    (h1 : v.val < n - 1) :
    (pathGraph n).neighborFinset v =
      {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
  ext w
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  omega

/-- For `n ≥ 2`, a vertex `v` of `pathGraph n` has degree `1` if and only if it is an endpoint
(`v = 0` or `v = n - 1`). -/
theorem degree_pathGraph_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (pathGraph n).degree v = 1 ↔ v.val = 0 ∨ v.val = n - 1 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hv0 : v.val = 0
  · simp [neighborFinset_pathGraph_zero hn v hv0, hv0]
  · by_cases hvn : v.val = n - 1
    · simp [neighborFinset_pathGraph_last hn v hvn, hvn]
    · have h0 : 0 < v.val := by omega
      have h1 : v.val < n - 1 := by have := v.isLt; omega
      rw [neighborFinset_pathGraph_interior v h0 h1]
      have hne : (⟨v.val - 1, by omega⟩ : Fin n) ≠ ⟨v.val + 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      rw [Finset.card_pair hne]
      omega

/-- For `n ≥ 2`, a vertex `v` of `pathGraph n` is a pendant vertex if and only if `v = 0` or
`v = n - 1`. -/
theorem isPendantVertex_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    IsPendantVertex (pathGraph n) v ↔ v.val = 0 ∨ v.val = n - 1 := by
  rw [isPendantVertex_iff_degree_eq_one_of_two_le_card (pathGraph n) (by simpa using hn),
    degree_pathGraph_eq_one_iff hn]

/-- Every path graph `pathGraph n` with `n ≥ 1` has `pendantCount (pathGraph n) = 2`. -/
@[simp]
theorem pendantCount_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    pendantCount (pathGraph n) = 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact pendantCount_of_card_eq_one (pathGraph 1) (by simp)
  · have hn2' : 2 ≤ n := hn2
    rw [pendantCount_of_two_le_card (pathGraph n) (by simpa using hn2')]
    have hfilter :
        (Finset.univ.filter fun v : Fin n ↦ (pathGraph n).degree v = 1) =
          {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, degree_pathGraph_eq_one_iff hn2',
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rw [hfilter, Finset.card_pair]
    simp only [ne_eq, Fin.ext_iff]
    omega

/-- Every path graph `pathGraph n` has `majorCount (pathGraph n) = 0`. -/
@[simp]
theorem majorCount_pathGraph (n : ℕ) :
    majorCount (pathGraph n) = 0 := by
  rw [majorCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  have hdeg := degree_pathGraph_le_two n v
  omega

/-- Every graph satisfying `IsPathGraph G` is a tree. -/
theorem IsPathGraph.isTree {G : SimpleGraph V} (hG : IsPathGraph G) :
    G.IsTree := by
  rw [isPathGraph_def] at hG
  rcases hG with ⟨n, hn, ⟨e⟩⟩
  have hPn : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  exact e.isTree_iff.mpr hPn

/-- Every graph satisfying `IsPathGraph G` has `pendantCount G = 2`. -/
theorem IsPathGraph.pendantCount_eq_two {G : SimpleGraph V} (hG : IsPathGraph G) :
    pendantCount G = 2 := by
  rw [isPathGraph_def] at hG
  rcases hG with ⟨n, hn, ⟨e⟩⟩
  rw [Iso.pendantCount_eq e, pendantCount_pathGraph hn]

/-- Every graph satisfying `IsPathGraph G` has `majorCount G = 0`. -/
theorem IsPathGraph.majorCount_eq_zero {G : SimpleGraph V} (hG : IsPathGraph G) :
    majorCount G = 0 := by
  rw [isPathGraph_def] at hG
  rcases hG with ⟨n, _, ⟨e⟩⟩
  rw [Iso.majorCount_eq e, majorCount_pathGraph]

/-- Deleting vertex `0` from `pathGraph n` (`n ≥ 2`) yields a graph isomorphic to
`pathGraph (n - 1)`. -/
private def deleteVertexPathGraphZeroIso {n : ℕ} (hn : 2 ≤ n) (v : Fin n) (hv : v.val = 0) :
    deleteVertex (pathGraph n) v ≃g pathGraph (n - 1) where
  toFun u := ⟨u.1.val - 1, by
    have hu : u.1.val ≠ 0 := fun h ↦ u.2 (Fin.ext (h.trans hv.symm))
    have := u.1.isLt
    omega⟩
  invFun i := ⟨⟨i.val + 1, by have := i.isLt; omega⟩, by
    intro h
    have hval : i.val + 1 = v.val := congrArg Fin.val h
    omega⟩
  left_inv u := by
    have hu : u.1.val ≠ 0 := fun h ↦ u.2 (Fin.ext (h.trans hv.symm))
    ext
    dsimp
    omega
  right_inv i := by
    ext
    dsimp
  map_rel_iff' {a b} := by
    have ha : a.1.val ≠ 0 := fun h ↦ a.2 (Fin.ext (h.trans hv.symm))
    have hb : b.1.val ≠ 0 := fun h ↦ b.2 (Fin.ext (h.trans hv.symm))
    simp only [Equiv.coe_fn_mk, pathGraph_adj, deleteVertex_adj]
    omega

/-- Deleting vertex `n - 1` from `pathGraph n` (`n ≥ 2`) yields a graph isomorphic to
`pathGraph (n - 1)`. -/
private def deleteVertexPathGraphLastIso {n : ℕ} (hn : 2 ≤ n) (v : Fin n) (hv : v.val = n - 1) :
    deleteVertex (pathGraph n) v ≃g pathGraph (n - 1) where
  toFun u := ⟨u.1.val, by
    have hu : u.1.val ≠ n - 1 := fun h ↦ u.2 (Fin.ext (h.trans hv.symm))
    have := u.1.isLt
    omega⟩
  invFun i := ⟨⟨i.val, by have := i.isLt; omega⟩, by
    intro h
    have hval : i.val = v.val := congrArg Fin.val h
    have := i.isLt
    omega⟩
  left_inv u := by
    ext
    rfl
  right_inv i := by
    ext
    rfl
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, pathGraph_adj, deleteVertex_adj]

/-- Deleting any pendant vertex from `pathGraph n` (`n ≥ 2`) produces a graph isomorphic to
`pathGraph (n - 1)`. -/
theorem deleteVertex_pathGraph_pendant_iso {n : ℕ} (hn : 2 ≤ n) {v : Fin n}
    (hv : IsPendantVertex (pathGraph n) v) :
    Nonempty (deleteVertex (pathGraph n) v ≃g pathGraph (n - 1)) := by
  rcases (isPendantVertex_pathGraph_iff hn v).mp hv with hv0 | hvn
  · exact ⟨deleteVertexPathGraphZeroIso hn v hv0⟩
  · exact ⟨deleteVertexPathGraphLastIso hn v hvn⟩

end PathGraphCounts

/-! ### 2. Lemma 2.4 (`\label{2.4}`, `p-2-0325.tex:384-388`) and $\Gamma_0(\lambda)$,
$\Gamma^2_0(\lambda)$ -/

section Lemma2_4

variable {V : Type u}

private lemma card_filter_adjEigenvalues_pathGraph (n : ℕ) (lam : ℝ) :
    (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
        (pathGraph n).adjEigenvalues i = lam).card =
      (Finset.univ.filter fun i : Fin n ↦ pathAdjEigenvalue n i = lam).card := by
  refine Finset.card_bij (fun i _ ↦ Fin.cast (Fintype.card_fin n) i)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n (Fin.cast (Fintype.card_fin n) i)]
    simpa using hi
  · exact Fin.ext (by simpa using congrArg Fin.val h)
  · refine ⟨Fin.cast (Fintype.card_fin n).symm j, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n j]

/-- **Lemma 2.4** (`\label{2.4}`, `p-2-0325.tex:384-388`): every eigenvalue of `pathGraph n` has
multiplicity at most `1`. -/
theorem lemma2_4_eigenvalueMultiplicity_pathGraph_le_one (n : ℕ) (lam : ℝ) :
    (pathGraph n).eigenvalueMultiplicity lam ≤ 1 := by
  rw [eigenvalueMultiplicity_eq_card_filter_adjEigenvalues,
    card_filter_adjEigenvalues_pathGraph, Finset.card_le_one_iff]
  intro i j hi hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact (pathAdjEigenvalue_strictAnti n).injective (hi.trans hj.symm)

/-- **Lemma 2.4** (`\label{2.4}`, `p-2-0325.tex:384-388`): a real number `lam` is an eigenvalue of
`pathGraph n` if and only if `lam = pathAdjEigenvalue n i` for some `i : Fin n`. -/
theorem lemma2_4_isEigenvalue_pathGraph_iff (n : ℕ) (lam : ℝ) :
    IsEigenvalue (pathGraph n) lam ↔ ∃ i : Fin n, lam = pathAdjEigenvalue n i := by
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_eq_card_filter_adjEigenvalues,
    card_filter_adjEigenvalues_pathGraph, Finset.card_pos, Finset.filter_nonempty_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi.symm⟩⟩

/-- **Lemma 2.4** (`\label{2.4}`, `p-2-0325.tex:384-388`): `lam` has multiplicity `1` in
`pathGraph n` if and only if `lam = pathAdjEigenvalue n i` for some `i : Fin n`. -/
theorem lemma2_4_eigenvalueMultiplicity_pathGraph_eq_one_iff (n : ℕ) (lam : ℝ) :
    (pathGraph n).eigenvalueMultiplicity lam = 1 ↔ ∃ i : Fin n, lam = pathAdjEigenvalue n i := by
  rw [← lemma2_4_isEigenvalue_pathGraph_iff, isEigenvalue_iff_pos_eigenvalueMultiplicity]
  have hle := lemma2_4_eigenvalueMultiplicity_pathGraph_le_one n lam
  omega

/-- **Lemma 2.4** (`\label{2.4}`, `p-2-0325.tex:384-388`): for any eigenvalue `lam` of
`pathGraph n`, `(pathGraph n).eigenvalueMultiplicity lam = 1`. -/
theorem lemma2_4_eigenvalueMultiplicity_pathGraph_eq_one_of_isEigenvalue {n : ℕ} {lam : ℝ}
    (h : IsEigenvalue (pathGraph n) lam) :
    (pathGraph n).eigenvalueMultiplicity lam = 1 :=
  (lemma2_4_eigenvalueMultiplicity_pathGraph_eq_one_iff n lam).mpr
    ((lemma2_4_isEigenvalue_pathGraph_iff n lam).mp h)

/-- Every eigenvalue of a path graph `G` has multiplicity at most `1`. -/
theorem IsPathGraph.eigenvalueMultiplicity_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsPathGraph G) (lam : ℝ) :
    G.eigenvalueMultiplicity lam ≤ 1 := by
  rw [isPathGraph_def] at hG
  rcases hG with ⟨n, _, ⟨e⟩⟩
  rw [e.eigenvalueMultiplicity_eq]
  exact lemma2_4_eigenvalueMultiplicity_pathGraph_le_one n lam

/-- Every eigenvalue of a path graph `G` has multiplicity `1` (`\label{2.4}`). -/
theorem IsPathGraph.eigenvalueMultiplicity_eq_one_of_isEigenvalue [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsPathGraph G) {lam : ℝ}
    (hlam : IsEigenvalue G lam) :
    G.eigenvalueMultiplicity lam = 1 := by
  rw [isPathGraph_def] at hG
  rcases hG with ⟨n, _, ⟨e⟩⟩
  rw [e.eigenvalueMultiplicity_eq]
  exact lemma2_4_eigenvalueMultiplicity_pathGraph_eq_one_of_isEigenvalue
    ((Iso.isEigenvalue_iff e lam).mp hlam)

/-- A finite graph `G` belongs to $\Gamma_0(\lambda)$ if and only if `G` is a path graph and `lam`
is an eigenvalue of `G` (`p-2-0325.tex:172`). -/
theorem inGammaZero_iff_isPathGraph_and_isEigenvalue [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    InGammaZero lam G ↔ IsPathGraph G ∧ IsEigenvalue G lam := by
  rw [inGammaZero_def, isPathGraph_def]
  constructor
  · rintro ⟨i, m, n, hcos, hn, hmod, ⟨e⟩⟩
    rw [isCosineParam_def] at hcos
    rcases hcos with ⟨hi, hm, _, hlam⟩
    refine ⟨⟨n, hn, ⟨e⟩⟩, (Iso.isEigenvalue_iff e lam).mpr ?_⟩
    rw [lemma2_4_isEigenvalue_pathGraph_iff]
    let q : ℕ := n / (m + 1) + 1
    have hq_pos : 1 ≤ q := Nat.le_add_left 1 (n / (m + 1))
    have hn1 : n + 1 = q * (m + 1) := by
      have hdiv := Nat.div_add_mod n (m + 1)
      rw [hmod] at hdiv
      dsimp [q]
      linarith
    have hqi_pos : 1 ≤ q * i := Nat.mul_le_mul hq_pos hi
    have hqi_le : q * i ≤ q * m := Nat.mul_le_mul_left q hm
    have hqm_lt : q * m < n + 1 := by
      rw [hn1]
      exact Nat.mul_lt_mul_of_pos_left (by omega : m < m + 1) hq_pos
    have hj_lt : q * i - 1 < n := by omega
    refine ⟨⟨q * i - 1, hj_lt⟩, ?_⟩
    rw [pathAdjEigenvalue_apply, hlam]
    congr 2
    have hnum : ((q * i - 1 : ℕ) : ℝ) + 1 = (q : ℝ) * (i : ℝ) := by
      have : (q * i - 1) + 1 = q * i := by omega
      exact_mod_cast this
    have hden : (n : ℝ) + 1 = (q : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast hn1
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    rw [hnum, hden, mul_assoc, mul_div_mul_left _ _ hq_ne]
  · rintro ⟨⟨n, hn, ⟨e⟩⟩, heig⟩
    have heigP : IsEigenvalue (pathGraph n) lam := (Iso.isEigenvalue_iff e lam).mp heig
    obtain ⟨j, hj⟩ := (lemma2_4_isEigenvalue_pathGraph_iff n lam).mp heigP
    let a : ℕ := j.val + 1
    let b : ℕ := n + 1
    let g : ℕ := Nat.gcd a b
    have ha_pos : 1 ≤ a := by omega
    have hab : a < b := Nat.succ_lt_succ j.isLt
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
    have hdvd_a : g ∣ a := Nat.gcd_dvd_left a b
    have hdvd_b : g ∣ b := Nat.gcd_dvd_right a b
    let i : ℕ := a / g
    let M : ℕ := b / g
    have ha_eq : a = i * g := (Nat.div_mul_cancel hdvd_a).symm
    have hb_eq : b = M * g := (Nat.div_mul_cancel hdvd_b).symm
    have hcop : Nat.Coprime i M := Nat.coprime_div_gcd_div_gcd hg_pos
    have hi_pos : 1 ≤ i := Nat.div_pos (Nat.le_of_dvd ha_pos hdvd_a) hg_pos
    have hiM : i < M := by
      have : i * g < M * g := by linarith
      exact (Nat.mul_lt_mul_right hg_pos).mp this
    let m : ℕ := M - 1
    have hM_eq : M = m + 1 := by omega
    have hm_le : i ≤ m := by omega
    have hcop_m : Nat.Coprime i (m + 1) := hM_eq ▸ hcop
    have hcos_eq : lam = 2 * Real.cos ((i : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
      rw [hj, pathAdjEigenvalue_apply]
      congr 2
      have hnum : (j.val : ℝ) + 1 = (g : ℝ) * (i : ℝ) := by
        have : j.val + 1 = g * i := by dsimp [a] at ha_eq; linarith
        exact_mod_cast this
      have hden : (n : ℝ) + 1 = (g : ℝ) * ((m : ℝ) + 1) := by
        have : n + 1 = g * (m + 1) := by
          dsimp [b] at hb_eq
          rw [hM_eq] at hb_eq
          linarith
        exact_mod_cast this
      have hg_ne : (g : ℝ) ≠ 0 := by positivity
      rw [hnum, hden, mul_assoc, mul_div_mul_left _ _ hg_ne]
    have hmod : n % (m + 1) = m := by
      have hnb : n + 1 = (m + 1) * g := by
        dsimp [b] at hb_eq
        rw [hM_eq] at hb_eq
        linarith
      have hn_eq : n = m + (m + 1) * (g - 1) := by
        have : (m + 1) * g = (m + 1) * (g - 1) + (m + 1) := by
          conv_lhs => rw [show g = (g - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨i, m, n, (isCosineParam_def i m lam).mpr ⟨hi_pos, hm_le, hcop_m, hcos_eq⟩,
      hn, hmod, ⟨e⟩⟩

/-- Every graph in $\Gamma_0(\lambda)$ is a path graph. -/
theorem InGammaZero.isPathGraph {G : SimpleGraph V} {lam : ℝ} (h : InGammaZero lam G) :
    IsPathGraph G := by
  rw [inGammaZero_def] at h
  rcases h with ⟨_, _, n, _, hn, _, ⟨e⟩⟩
  exact (isPathGraph_def G).mpr ⟨n, hn, ⟨e⟩⟩

/-- Every graph in $\Gamma_0(\lambda)$ is a tree. -/
theorem InGammaZero.isTree {G : SimpleGraph V} {lam : ℝ} (h : InGammaZero lam G) :
    G.IsTree :=
  h.isPathGraph.isTree

/-- Every graph in $\Gamma_0(\lambda)$ has `pendantCount G = 2`. -/
theorem InGammaZero.pendantCount_eq_two {G : SimpleGraph V} {lam : ℝ} (h : InGammaZero lam G) :
    pendantCount G = 2 :=
  h.isPathGraph.pendantCount_eq_two

/-- Every graph in $\Gamma_0(\lambda)$ has `majorCount G = 0`. -/
theorem InGammaZero.majorCount_eq_zero {G : SimpleGraph V} {lam : ℝ} (h : InGammaZero lam G) :
    majorCount G = 0 :=
  h.isPathGraph.majorCount_eq_zero

/-- For every graph `G` in $\Gamma_0(\lambda)$, `lam` is an eigenvalue of `G`. -/
theorem InGammaZero.isEigenvalue [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} (h : InGammaZero lam G) :
    IsEigenvalue G lam :=
  ((inGammaZero_iff_isPathGraph_and_isEigenvalue G lam).mp h).2

/-- Every graph `G` in $\Gamma_0(\lambda)$ has `G.eigenvalueMultiplicity lam = 1`. -/
theorem eigenvalueMultiplicity_eq_one_of_inGammaZero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ} (h : InGammaZero lam G) :
    G.eigenvalueMultiplicity lam = 1 :=
  h.isPathGraph.eigenvalueMultiplicity_eq_one_of_isEigenvalue h.isEigenvalue

/-- Every graph `G` in $\Gamma_0(\lambda)$ satisfies
`G.eigenvalueMultiplicity lam = pendantCount G - 1`. -/
theorem eigenvalueMultiplicity_eq_pendantCount_sub_one_of_inGammaZero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ} (h : InGammaZero lam G) :
    G.eigenvalueMultiplicity lam = pendantCount G - 1 := by
  rw [eigenvalueMultiplicity_eq_one_of_inGammaZero h, h.pendantCount_eq_two]

/-- Every graph in $\Gamma^2_0(\lambda)$ is a tree. -/
theorem InGammaTwoZero.isTree {G : SimpleGraph V} {lam : ℝ} (h : InGammaTwoZero lam G) :
    G.IsTree :=
  ((inGammaTwoZero_def lam G).mp h).1

/-- Every graph in $\Gamma^2_0(\lambda)$ is a path graph. -/
theorem InGammaTwoZero.isPathGraph {G : SimpleGraph V} {lam : ℝ} (h : InGammaTwoZero lam G) :
    IsPathGraph G := by
  rw [inGammaTwoZero_def] at h
  rcases h with ⟨hT, n, v, _, hv, ⟨e⟩⟩
  obtain ⟨u₀⟩ := hT.connected.nonempty
  let w : {x : Fin n // x ≠ v} := e u₀
  have hne : w.1.val ≠ v.val := fun hval ↦ w.2 (Fin.ext hval)
  have hn2 : 2 ≤ n := by
    have := w.1.isLt
    have := v.isLt
    omega
  obtain ⟨e'⟩ := deleteVertex_pathGraph_pendant_iso hn2 hv
  exact (isPathGraph_def G).mpr ⟨n - 1, by omega, ⟨e.trans e'⟩⟩

/-- Every graph in $\Gamma^2_0(\lambda)$ has `pendantCount G = 2`. -/
theorem InGammaTwoZero.pendantCount_eq_two {G : SimpleGraph V} {lam : ℝ}
    (h : InGammaTwoZero lam G) :
    pendantCount G = 2 :=
  h.isPathGraph.pendantCount_eq_two

/-- Every graph in $\Gamma^2_0(\lambda)$ has `majorCount G = 0`. -/
theorem InGammaTwoZero.majorCount_eq_zero {G : SimpleGraph V} {lam : ℝ}
    (h : InGammaTwoZero lam G) :
    majorCount G = 0 :=
  h.isPathGraph.majorCount_eq_zero

/-- For any graph `G` in $\Gamma^2_0(\lambda)$, `lam` is not an eigenvalue of `G`. -/
theorem InGammaTwoZero.not_isEigenvalue [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} (h : InGammaTwoZero lam G) :
    ¬ IsEigenvalue G lam := by
  rw [inGammaTwoZero_def] at h
  rcases h with ⟨hT, n, v, hΓ0, hv, ⟨e⟩⟩
  obtain ⟨u₀⟩ := hT.connected.nonempty
  let w : {x : Fin n // x ≠ v} := e u₀
  have hne : w.1.val ≠ v.val := fun hval ↦ w.2 (Fin.ext hval)
  have hn2 : 2 ≤ n := by
    have := w.1.isLt
    have := v.isLt
    omega
  obtain ⟨e'⟩ := deleteVertex_pathGraph_pendant_iso hn2 hv
  have hiso : G ≃g pathGraph (n - 1) := e.trans e'
  intro heig
  have heig_sub : IsEigenvalue (pathGraph (n - 1)) lam := (Iso.isEigenvalue_iff hiso lam).mp heig
  have hΓ0_sub : InGammaZero lam (pathGraph (n - 1)) :=
    (inGammaZero_iff_isPathGraph_and_isEigenvalue (pathGraph (n - 1)) lam).mpr
      ⟨(isPathGraph_def _).mpr ⟨n - 1, by omega, ⟨Iso.refl⟩⟩, heig_sub⟩
  rw [inGammaZero_def] at hΓ0 hΓ0_sub
  rcases hΓ0 with ⟨i₁, m₁, n₁, hcos₁, _, hmod₁, ⟨e₁⟩⟩
  rcases hΓ0_sub with ⟨i₂, m₂, n₂, hcos₂, _, hmod₂, ⟨e₂⟩⟩
  have hn₁ : n = n₁ := by
    simpa using Fintype.card_congr e₁.toEquiv
  have hn₂ : n - 1 = n₂ := by
    simpa using Fintype.card_congr e₂.toEquiv
  subst hn₁ hn₂
  obtain ⟨_, rfl⟩ := isCosineParam_unique hcos₁ hcos₂
  rw [isCosineParam_def] at hcos₁
  rcases hcos₁ with ⟨hi₁, hm₁, _, _⟩
  have hm_pos : 1 ≤ m₁ := by omega
  have h2 : n - 1 = (n - 1) / (m₁ + 1) * (m₁ + 1) + m₁ := by
    have := Nat.div_add_mod (n - 1) (m₁ + 1)
    linarith
  have h3 : n = ((n - 1) / (m₁ + 1) + 1) * (m₁ + 1) := by
    calc
      n = (n - 1) + 1 := by omega
      _ = (n - 1) / (m₁ + 1) * (m₁ + 1) + (m₁ + 1) := by omega
      _ = ((n - 1) / (m₁ + 1) + 1) * (m₁ + 1) := by ring
  have hmod0 : n % (m₁ + 1) = 0 := by
    rw [h3, Nat.mul_mod_left]
  omega

/-- Every graph `G` in $\Gamma^2_0(\lambda)$ has `G.eigenvalueMultiplicity lam = 0`. -/
theorem eigenvalueMultiplicity_eq_zero_of_inGammaTwoZero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ} (h : InGammaTwoZero lam G) :
    G.eigenvalueMultiplicity lam = 0 := by
  have hnot := h.not_isEigenvalue
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity] at hnot
  omega

/-- Every graph `G` in $\Gamma^2_0(\lambda)$ satisfies
`G.eigenvalueMultiplicity lam = pendantCount G - 2`. -/
theorem eigenvalueMultiplicity_eq_pendantCount_sub_two_of_inGammaTwoZero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ} (h : InGammaTwoZero lam G) :
    G.eigenvalueMultiplicity lam = pendantCount G - 2 := by
  rw [eigenvalueMultiplicity_eq_zero_of_inGammaTwoZero h, h.pendantCount_eq_two]

end Lemma2_4

/-! ### 3. Theorem 1.1 (`\label{1.1}`, `p-2-0325.tex:112-115, 139-141`) -/

section Theorem1_1

variable {V : Type u}

/-- In a rooted tree `(T, r)`, the neighbors of the root `r` are precisely its children. -/
private lemma neighborFinset_root_eq_childrenFinset [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    T.neighborFinset r = hT.childrenFinset r r := by
  ext v
  simp only [mem_neighborFinset, hT.mem_childrenFinset_iff, hT.adj_iff_isChild_or_isChild (o := r)]
  exact ⟨fun h ↦ h.resolve_right fun hc ↦ hc.ne_root rfl, Or.inl⟩

/-- In a rooted tree `(T, r)`, any non-root vertex `u ≠ r` has neighbor finset consisting of its
unique parent `hT.treeParent r u` together with its children `hT.childrenFinset r u`. -/
private lemma neighborFinset_eq_insert_treeParent_childrenFinset [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r u : V} (hu : u ≠ r) :
    T.neighborFinset u = insert (hT.treeParent r u) (hT.childrenFinset r u) := by
  ext v
  simp only [mem_neighborFinset, Finset.mem_insert, hT.mem_childrenFinset_iff,
    hT.adj_iff_isChild_or_isChild (o := r), ← hT.treeParent_eq_iff hu, eq_comm, or_comm]

/-- In a rooted tree `(T, r)`, the parent of `u ≠ r` is not a child of `u`. -/
private lemma treeParent_notMem_childrenFinset [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {r u : V} (hu : u ≠ r) :
    hT.treeParent r u ∉ hT.childrenFinset r u := by
  rw [hT.mem_childrenFinset_iff]
  intro hc
  have h1 := hc.vertexLength_eq
  have h2 := hT.vertexLength_treeParent_add_one hu
  omega

/-- Every finite tree `T` with at least `2` vertices has a leaf `l ≠ r` distinct from any given
vertex `r`. -/
theorem exists_ne_degree_eq_one_of_isTree [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (r : V) :
    ∃ l : V, l ≠ r ∧ T.degree l = 1 := by
  classical
  have hne_erase : (Finset.univ.erase r).Nonempty := by
    rw [Finset.erase_nonempty (Finset.mem_univ r), Finset.univ_nontrivial_iff]
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, hl_mem, hl_max⟩ :=
    Finset.exists_max_image (Finset.univ.erase r) (T.vertexLength r) hne_erase
  have hlr : l ≠ r := (Finset.mem_erase.mp hl_mem).1
  have hempty : hT.childrenFinset r l = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [hT.mem_childrenFinset_iff] at hc
    have hc_mem : c ∈ Finset.univ.erase r :=
      Finset.mem_erase.mpr ⟨hc.ne_root, Finset.mem_univ c⟩
    have hle := hl_max c hc_mem
    have heq := hc.vertexLength_eq
    omega
  refine ⟨l, hlr, ?_⟩
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_insert_treeParent_childrenFinset hT hlr,
    hempty]
  exact Finset.card_singleton _

/-- Every finite tree `T` with at least `2` vertices has at least one vertex of degree `1`. -/
theorem exists_degree_eq_one_of_isTree [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, T.degree v = 1 := by
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨l, _, hl⟩ := exists_ne_degree_eq_one_of_isTree hT hcard r
  exact ⟨l, hl⟩

/-- Every finite tree `T` has `2 ≤ pendantCount T`. -/
theorem two_le_pendantCount_of_isTree [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    2 ≤ pendantCount T := by
  classical
  cases nonempty_fintype V
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  rcases eq_or_lt_of_le hpos with h1 | h2
  · rw [pendantCount_of_card_eq_one T h1.symm]
  · obtain ⟨r, hr⟩ := exists_degree_eq_one_of_isTree hT h2
    obtain ⟨l, hlr, hl⟩ := exists_ne_degree_eq_one_of_isTree hT h2 r
    rw [pendantCount_of_two_le_card T h2]
    have hsub : ({l, r} : Finset V) ⊆ Finset.univ.filter fun v : V ↦ T.degree v = 1 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | rfl <;> assumption
    exact (Finset.card_pair hlr).symm.le.trans (Finset.card_le_card hsub)

/-- Downward depth zero-forcing on a rooted tree `(T, r)` with `2 ≤ Fintype.card V`: if `x`
satisfies the eigenvector equation at all non-root vertices `u ≠ r` and vanishes at all non-root
leaves `u ≠ r`, then `x` vanishes identically on `V`. -/
private lemma tree_zero_of_nonroot_leaves_zero [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (r : V) (lam : ℝ)
    (x : V → ℝ)
    (heq : ∀ u : V, u ≠ r → ∑ v ∈ T.neighborFinset u, x v = lam * x u)
    (hleaf : ∀ u : V, u ≠ r → T.degree u = 1 → x u = 0) :
    ∀ v : V, x v = 0 := by
  classical
  let N : ℕ := Finset.univ.sup (T.vertexLength r)
  have hle_N : ∀ w : V, T.vertexLength r w ≤ N := fun w ↦ Finset.le_sup (Finset.mem_univ w)
  have hmain : ∀ k : ℕ, ∀ u : V, N - T.vertexLength r u = k → x u = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hk
      have hdeeper : ∀ w : V, T.vertexLength r u < T.vertexLength r w → x w = 0 := by
        intro w hlt
        have hwN := hle_N w
        exact ih (N - T.vertexLength r w) (by omega) w rfl
      by_cases hchild : (hT.childrenFinset r u).Nonempty
      · obtain ⟨c, hc_mem⟩ := hchild
        have hc : hT.IsChild r u c := (hT.mem_childrenFinset_iff).mp hc_mem
        have hcr : c ≠ r := hc.ne_root
        have hparent : hT.treeParent r c = u := hT.isAncestor_treeParent_of_isChild hc
        have hlen_c : T.vertexLength r c = T.vertexLength r u + 1 := hc.vertexLength_eq
        have hxc : x c = 0 := hdeeper c (by omega)
        have hsum_children : ∑ w ∈ hT.childrenFinset r c, x w = 0 := by
          refine Finset.sum_eq_zero fun w hw_mem ↦ ?_
          have hw : hT.IsChild r c w := (hT.mem_childrenFinset_iff).mp hw_mem
          have hlen_w : T.vertexLength r w = T.vertexLength r c + 1 := hw.vertexLength_eq
          exact hdeeper w (by omega)
        have heq_c := heq c hcr
        rw [neighborFinset_eq_insert_treeParent_childrenFinset hT hcr,
          Finset.sum_insert (treeParent_notMem_childrenFinset hT hcr),
          hparent, hsum_children, add_zero, hxc, mul_zero] at heq_c
        exact heq_c
      · rw [Finset.not_nonempty_iff_eq_empty] at hchild
        by_cases hur : u = r
        · subst hur
          obtain ⟨l, hlr, _⟩ := exists_ne_degree_eq_one_of_isTree hT hcard u
          obtain ⟨p⟩ := hT.connected.preconnected u l
          cases p with
          | nil => exact False.elim (hlr rfl)
          | cons hadj _ =>
            have hmem : _ ∈ T.neighborFinset u := (T.mem_neighborFinset _ _).mpr hadj
            rw [neighborFinset_root_eq_childrenFinset hT u, hchild] at hmem
            exact False.elim (Finset.notMem_empty _ hmem)
        · have hdeg : T.degree u = 1 := by
            rw [← card_neighborFinset_eq_degree,
              neighborFinset_eq_insert_treeParent_childrenFinset hT hur, hchild]
            exact Finset.card_singleton _
          exact hleaf u hur hdeg
  exact fun v ↦ hmain (N - T.vertexLength r v) v rfl

/-- **Theorem 1.1 for trees** (`\label{1.1}`, `p-2-0325.tex:112-115, 139-141`): for any finite tree
`T` and any real number `lam`, `T.eigenvalueMultiplicity lam ≤ pendantCount T - 1`. -/
theorem tree_eigenvalueMultiplicity_le_pendantCount_sub_one [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (lam : ℝ) :
    T.eigenvalueMultiplicity lam ≤ pendantCount T - 1 := by
  classical
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  rcases eq_or_lt_of_le hpos with h1 | h2
  · rw [pendantCount_of_card_eq_one T h1.symm]
    have hle : T.eigenvalueMultiplicity lam ≤ Fintype.card V := by
      rw [← T.card_spectrumMultiset, T.eigenvalueMultiplicity_def]
      exact Multiset.count_le_card lam _
    omega
  · obtain ⟨r, hr_deg⟩ := exists_degree_eq_one_of_isTree hT h2
    let S : Finset V := (Finset.univ.filter fun v : V ↦ T.degree v = 1).erase r
    have hr_mem : r ∈ Finset.univ.filter fun v : V ↦ T.degree v = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_deg⟩
    have hcard_S : S.card = pendantCount T - 1 := by
      rw [Finset.card_erase_of_mem hr_mem, pendantCount_of_two_le_card T h2]
    let res : T.eigenspace lam →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun x s ↦ x.1 s.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective res := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have heq := (T.mem_eigenspace_iff_sum_neighborFinset lam x.1).mp x.2
      have hleaf : ∀ u : V, u ≠ r → T.degree u = 1 → x.1 u = 0 := by
        intro u hur hdeg
        have huS : u ∈ S :=
          Finset.mem_erase.mpr ⟨hur, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdeg⟩⟩
        exact congrFun hx ⟨u, huS⟩
      ext v
      exact tree_zero_of_nonroot_leaves_zero hT h2 r lam x.1 (fun u _ ↦ heq u) hleaf v
    rw [← T.finrank_eigenspace_eq_eigenvalueMultiplicity lam, ← hcard_S, ← Fintype.card_coe S,
      ← Module.finrank_fintype_fun_eq_card ℝ]
    exact LinearMap.finrank_le_finrank_of_injective hinj

/-- **Theorem 1.1 for trees** (`\label{1.1}`, `p-2-0325.tex:112-115, 139-141`) stated in terms of
`SimpleGraph.cyclomaticNumber` and `pendantCount`: for any finite tree `T` and any real number
`lam`, `T.eigenvalueMultiplicity lam ≤ 2 * T.cyclomaticNumber + pendantCount T - 1`. -/
theorem theorem1_1_tree_eigenvalueMultiplicity_le [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (lam : ℝ) :
    T.eigenvalueMultiplicity lam ≤ 2 * T.cyclomaticNumber + pendantCount T - 1 := by
  rw [hT.cyclomaticNumber_eq_zero, mul_zero, zero_add]
  exact tree_eigenvalueMultiplicity_le_pendantCount_sub_one hT lam

end Theorem1_1

end Papers.arxiv_2403_17715
