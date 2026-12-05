module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Subadditive
public import Papers.arxiv_2404_10867.MonotonePieces

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact

/-!
# Submultiplicativity of Monotonicity-Piece Counts and Fekete Growth Rate

Submultiplicativity $c_{m+n} \le c_m c_n$ for minimal monotonicity partitions of iterates `f^[n]`
and Fekete convergence of the growth rate `lapEntropy` (`main.tex:188-192`, `\label{main2}`
prerequisite) of *Unifying topological entropy notions for piecewise continuous maps on the
interval* (`arXiv:2404.10867`). Section 7.1 continues in `NaturalCover.lean`.

## Main declarations

- `Papers.arxiv_2404_10867.monotonePieceCount_iterate_add_le`:
  submultiplicativity `c_{m + n} ≤ c_m * c_n`.
- `Papers.arxiv_2404_10867.subadditive_log_monotonePieceCount`:
  subadditivity of `n ↦ Real.log (monotonePieceCount hab (f^[n]))`.
- `Papers.arxiv_2404_10867.lapEntropy`,
  `Papers.arxiv_2404_10867.lapEntropy_nonneg`,
  `Papers.arxiv_2404_10867.lapEntropy_critRefinement`,
  `Papers.arxiv_2404_10867.tendsto_log_monotonePieceCount_div`:
  Misiurewicz--Szlenk limit $\lim_{n \to \infty} \frac{1}{n} \log c_n$, invariance under critical
  refinement, and Fekete convergence.

## Source correspondence

- `main.tex:188-192`: `monotonePieceCount_iterate_add_le`,
  `subadditive_log_monotonePieceCount`, `lapEntropy`, `tendsto_log_monotonePieceCount_div`.
- `main.tex:980`: `lapEntropy_critRefinement`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section SubdivisionBuilder

private noncomputable def midIcc {a b : ℝ} (x y : Set.Icc a b) : Set.Icc a b :=
  ⟨((x : ℝ) + y) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩

private lemma lt_midIcc {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : x < midIcc x y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc]; linarith [Subtype.coe_lt_coe.mpr hxy])

private lemma midIcc_lt {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : midIcc x y < y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc]; linarith [Subtype.coe_lt_coe.mpr hxy])

private lemma exists_disjoint_Ioo_right {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.Finite) {y b₀ : α} (hyb : y < b₀) :
    ∃ v : α, y < v ∧ Disjoint S (Set.Ioo y v) := by
  classical
  let B : Finset α := hS.toFinset.filter (fun z ↦ y < z)
  by_cases hB : B.Nonempty
  · refine ⟨B.min' hB, (Finset.mem_filter.mp (B.min'_mem hB)).2, Set.disjoint_left.mpr ?_⟩
    intro z hzS ⟨hyz, hzv⟩
    have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hyz⟩
    exact absurd (B.min'_le z hzB) hzv.not_ge
  · refine ⟨b₀, hyb, Set.disjoint_left.mpr fun z hzS ⟨hyz, _⟩ ↦ ?_⟩
    exact hB ⟨z, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hyz⟩⟩

private noncomputable def uInfPt {a b : ℝ} (hab : a < b) (U : Set (Set.Icc a b)) : Set.Icc a b :=
  ⟨min b (max a (sInf (Subtype.val '' U))),
    ⟨le_min hab.le (le_max_left _ _), min_le_left _ _⟩⟩

private noncomputable def uSupPt {a b : ℝ} (hab : a < b) (U : Set (Set.Icc a b)) : Set.Icc a b :=
  ⟨min b (max a (sSup (Subtype.val '' U))),
    ⟨le_min hab.le (le_max_left _ _), min_le_left _ _⟩⟩

private lemma bddBelow_val {a b : ℝ} (U : Set (Set.Icc a b)) : BddBelow (Subtype.val '' U) :=
  ⟨a, by rintro _ ⟨x, _, rfl⟩; exact x.2.1⟩

private lemma bddAbove_val {a b : ℝ} (U : Set (Set.Icc a b)) : BddAbove (Subtype.val '' U) :=
  ⟨b, by rintro _ ⟨x, _, rfl⟩; exact x.2.2⟩

private lemma coe_uInfPt {a b : ℝ} {hab : a < b} {U : Set (Set.Icc a b)} (hU : U.Nonempty) :
    (uInfPt hab U : ℝ) = sInf (Subtype.val '' U) := by
  have h1 : a ≤ sInf (Subtype.val '' U) := le_csInf (hU.image _) (by
    rintro _ ⟨x, _, rfl⟩; exact x.2.1)
  have h2 : sInf (Subtype.val '' U) ≤ b := by
    obtain ⟨x, hx⟩ := hU
    exact (csInf_le (bddBelow_val U) ⟨x, hx, rfl⟩).trans x.2.2
  change min b (max a (sInf (Subtype.val '' U))) = sInf (Subtype.val '' U)
  rw [max_eq_right h1, min_eq_right h2]

private lemma coe_uSupPt {a b : ℝ} {hab : a < b} {U : Set (Set.Icc a b)} (hU : U.Nonempty) :
    (uSupPt hab U : ℝ) = sSup (Subtype.val '' U) := by
  have h1 : a ≤ sSup (Subtype.val '' U) := by
    obtain ⟨x, hx⟩ := hU
    exact x.2.1.trans (le_csSup (bddAbove_val U) ⟨x, hx, rfl⟩)
  have h2 : sSup (Subtype.val '' U) ≤ b := csSup_le (hU.image _) (by
    rintro _ ⟨x, _, rfl⟩; exact x.2.2)
  change min b (max a (sSup (Subtype.val '' U))) = sSup (Subtype.val '' U)
  rw [max_eq_right h1, min_eq_right h2]

private lemma uInfPt_le_mem {a b : ℝ} {hab : a < b} {U : Set (Set.Icc a b)} {x : Set.Icc a b}
    (hx : x ∈ U) : uInfPt hab U ≤ x := by
  rw [← Subtype.coe_le_coe, coe_uInfPt (hab := hab) ⟨x, hx⟩]
  exact csInf_le (bddBelow_val U) ⟨x, hx, rfl⟩

private lemma mem_le_uSupPt {a b : ℝ} {hab : a < b} {U : Set (Set.Icc a b)} {x : Set.Icc a b}
    (hx : x ∈ U) : x ≤ uSupPt hab U := by
  rw [← Subtype.coe_le_coe, coe_uSupPt (hab := hab) ⟨x, hx⟩]
  exact le_csSup (bddAbove_val U) ⟨x, hx, rfl⟩

private lemma uInfPt_lt_uSupPt_of_isOpen {a b : ℝ} {hab : a < b} {U : Set (Set.Icc a b)}
    (ho : IsOpen U) (hne : U.Nonempty) : uInfPt hab U < uSupPt hab U := by
  obtain ⟨x, hx⟩ := hne
  rcases Metric.isOpen_iff.mp ho x hx with ⟨ε, hε, hball⟩
  by_cases hax : a < (x : ℝ)
  · let y : Set.Icc a b := ⟨max a ((x : ℝ) - ε / 2),
      ⟨le_max_left _ _, max_le hab.le (by linarith [x.2.2])⟩⟩
    have hyx : y < x := Subtype.coe_lt_coe.mp (max_lt hax (by linarith))
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (x : ℝ) - ε / 2 ≤ y := le_max_right _ _
      have h2 : (y : ℝ) < x := hyx
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    exact (uInfPt_le_mem hyU).trans_lt (hyx.trans_le (mem_le_uSupPt hx))
  · have hxa : (x : ℝ) = a := le_antisymm (le_of_not_gt hax) x.2.1
    let y : Set.Icc a b := ⟨min b (a + ε / 2),
      ⟨le_min hab.le (by linarith), min_le_left _ _⟩⟩
    have hxy : x < y := Subtype.coe_lt_coe.mp (by rw [hxa]; exact lt_min hab (by linarith))
    have hxy' : a < (y : ℝ) := by
      have h1 := Subtype.coe_lt_coe.mpr hxy
      rwa [hxa] at h1
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hxa]
      have h2 : (y : ℝ) ≤ a + ε / 2 := min_le_right _ _
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    exact (uInfPt_le_mem hx).trans_lt (hxy.trans_le (mem_le_uSupPt hyU))

private lemma Ioo_subset_of_ordConnected {a b : ℝ} {hab : a < b} {U : Set (Set.Icc a b)}
    (hord : U.OrdConnected) (hne : U.Nonempty) :
    Set.Ioo (uInfPt hab U) (uSupPt hab U) ⊆ U := fun x hx ↦ by
  have hx1 : sInf (Subtype.val '' U) < (x : ℝ) := by
    rw [← coe_uInfPt (hab := hab) hne]; exact Subtype.coe_lt_coe.mpr hx.1
  have hx2 : (x : ℝ) < sSup (Subtype.val '' U) := by
    rw [← coe_uSupPt (hab := hab) hne]; exact Subtype.coe_lt_coe.mpr hx.2
  obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := (csInf_lt_iff (bddBelow_val U) (hne.image _)).mp hx1
  obtain ⟨_, ⟨z, hz, rfl⟩, hxz⟩ := (lt_csSup_iff (bddAbove_val U) (hne.image _)).mp hx2
  exact hord.out hy hz ⟨Subtype.coe_le_coe.mp hyx.le, Subtype.coe_le_coe.mp hxz.le⟩

private lemma closure_eq_Icc_of_isOpen_ordConnected {a b : ℝ} {hab : a < b} {U : Set (Set.Icc a b)}
    (ho : IsOpen U) (hne : U.Nonempty) (hord : U.OrdConnected) :
    closure U = Set.Icc (uInfPt hab U) (uSupPt hab U) := by
  refine Set.Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr fun _ hx ↦
    ⟨uInfPt_le_mem hx, mem_le_uSupPt hx⟩) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : (uInfPt hab U : ℝ) < (uSupPt hab U : ℝ) :=
    Subtype.coe_lt_coe.mpr (uInfPt_lt_uSupPt_of_isOpen ho hne)
  have hx1 : (uInfPt hab U : ℝ) ≤ x := hx.1
  have hx2 : (x : ℝ) ≤ uSupPt hab U := hx.2
  let lo : ℝ := max (uInfPt hab U : ℝ) ((x : ℝ) - ε / 2)
  let hi : ℝ := min (uSupPt hab U : ℝ) ((x : ℝ) + ε / 2)
  have hlohi : lo < hi := by
    simp only [lo, hi, lt_min_iff, max_lt_iff]
    exact ⟨⟨hlt, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let m : ℝ := (lo + hi) / 2
  have hm_lo : lo < m := by dsimp [m]; linarith
  have hm_hi : m < hi := by dsimp [m]; linarith
  let y : Set.Icc a b := ⟨m, ⟨(uInfPt hab U).2.1.trans ((le_max_left _ _).trans hm_lo.le),
    (hm_hi.le.trans (min_le_left _ _)).trans (uSupPt hab U).2.2⟩⟩
  refine ⟨y, Ioo_subset_of_ordConnected hord hne ⟨Subtype.coe_lt_coe.mp ((le_max_left _ _).trans_lt
    hm_lo), Subtype.coe_lt_coe.mp (hm_hi.trans_le (min_le_left _ _))⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have hy1 : (x : ℝ) - ε / 2 < (y : ℝ) := (le_max_right _ _).trans_lt hm_lo
  have hy2 : (y : ℝ) < (x : ℝ) + ε / 2 := hm_hi.trans_le (min_le_right _ _)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma uSupPt_le_uInfPt_or_of_disjoint {a b : ℝ} {hab : a < b}
    {U V : Set (Set.Icc a b)} (hUo : IsOpen U) (hUne : U.Nonempty) (hUord : U.OrdConnected)
    (hVo : IsOpen V) (hVne : V.Nonempty) (hVord : V.OrdConnected) (hdisj : Disjoint U V) :
    uSupPt hab U ≤ uInfPt hab V ∨ uSupPt hab V ≤ uInfPt hab U := by
  by_contra hnot
  rw [not_or, not_le, not_le] at hnot
  let lo := max (uInfPt hab U) (uInfPt hab V)
  let hi := min (uSupPt hab U) (uSupPt hab V)
  have hlohi : lo < hi := lt_min
    (max_lt (uInfPt_lt_uSupPt_of_isOpen hUo hUne) hnot.1)
    (max_lt hnot.2 (uInfPt_lt_uSupPt_of_isOpen hVo hVne))
  let m := midIcc lo hi
  have hmU : m ∈ Set.Ioo (uInfPt hab U) (uSupPt hab U) :=
    ⟨(le_max_left _ _).trans_lt (lt_midIcc hlohi), (midIcc_lt hlohi).trans_le (min_le_left _ _)⟩
  have hmV : m ∈ Set.Ioo (uInfPt hab V) (uSupPt hab V) :=
    ⟨(le_max_right _ _).trans_lt (lt_midIcc hlohi), (midIcc_lt hlohi).trans_le (min_le_right _ _)⟩
  exact Set.disjoint_left.mp hdisj (Ioo_subset_of_ordConnected hUord hUne hmU)
    (Ioo_subset_of_ordConnected hVord hVne hmV)

/-- Any nonempty finite family `𝒰` of pairwise disjoint nonempty open order-connected subsets of
`Set.Icc a b` whose closures cover `Set.univ` induces a strict interval subdivision of `[a, b]`
of length `𝒰.card` whose open cells lie in the corresponding elements of `𝒰`. -/
theorem exists_subdiv_of_pairwiseDisjoint_isOpen_ordConnected {a b : ℝ} {hab : a < b}
    {𝒰 : Finset (Set (Set.Icc a b))} (h𝒰ne : 𝒰.Nonempty)
    (hopen : ∀ U ∈ 𝒰, IsOpen U) (hne : ∀ U ∈ 𝒰, U.Nonempty)
    (hord : ∀ U ∈ 𝒰, U.OrdConnected)
    (hdisj : (𝒰 : Set (Set (Set.Icc a b))).PairwiseDisjoint _root_.id)
    (hcov : (⋃ U ∈ 𝒰, closure U) = Set.univ) :
    ∃ (M : ℕ) (s : Fin (M + 1) → Set.Icc a b) (e : Fin M ≃ 𝒰),
      M = 𝒰.card ∧ 1 ≤ M ∧
      Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := hab))
        (PcMap.rightEnd (hab := hab)) ∧
      ∀ i : Fin M, Set.Ioo (s i.castSucc) (s i.succ) ⊆ (e i).1 := by
  classical
  have hinj : Set.InjOn (uInfPt hab) 𝒰 := fun U hU V hV heq ↦ by
    by_contra hUV
    rcases uSupPt_le_uInfPt_or_of_disjoint (hopen U hU) (hne U hU) (hord U hU)
      (hopen V hV) (hne V hV) (hord V hV) (hdisj hU hV hUV) with h1 | h2
    · exact (uInfPt_lt_uSupPt_of_isOpen (hopen U hU) (hne U hU)).not_ge (heq ▸ h1)
    · exact (uInfPt_lt_uSupPt_of_isOpen (hopen V hV) (hne V hV)).not_ge (heq ▸ h2)
  let S : Finset (Set.Icc a b) := 𝒰.image (uInfPt hab)
  let M : ℕ := 𝒰.card
  have hM : 1 ≤ M := Finset.card_pos.mpr h𝒰ne
  have hSM : S.card = M := Finset.card_image_of_injOn hinj
  let t : Fin M ↪o Set.Icc a b := S.orderEmbOfFin hSM
  have ht_mem : ∀ i : Fin M, ∃ U ∈ 𝒰, uInfPt hab U = t i := fun i ↦ by
    have hmem : t i ∈ S := S.orderEmbOfFin_mem hSM i
    exact Finset.mem_image.mp hmem
  choose U_of hU_mem hU_inf using ht_mem
  let fBij : Fin M → 𝒰 := fun i ↦ ⟨U_of i, hU_mem i⟩
  have hf_inj : Function.Injective fBij := fun i j hij ↦
    t.injective (by
      rw [← hU_inf i, ← hU_inf j]
      exact congrArg (fun x : 𝒰 ↦ uInfPt hab x.1) hij)
  have hf_bij : Function.Bijective fBij :=
    (Fintype.bijective_iff_injective_and_card fBij).mpr ⟨hf_inj, by simp [M]⟩
  let e : Fin M ≃ 𝒰 := Equiv.ofBijective fBij hf_bij
  have he_val : ∀ i : Fin M, (e i).1 = U_of i := fun _ ↦ rfl
  have hU_sup_le : ∀ {i j : Fin M}, i < j → uSupPt hab (U_of i) ≤ uInfPt hab (U_of j) := by
    intro i j hij
    have hne_ij : U_of i ≠ U_of j := fun h ↦ hij.ne (hf_inj (Subtype.ext h))
    have hlt_inf : uInfPt hab (U_of i) < uInfPt hab (U_of j) := by
      rw [hU_inf i, hU_inf j]; exact t.strictMono hij
    rcases uSupPt_le_uInfPt_or_of_disjoint (hopen _ (hU_mem i)) (hne _ (hU_mem i))
      (hord _ (hU_mem i)) (hopen _ (hU_mem j)) (hne _ (hU_mem j)) (hord _ (hU_mem j))
      (hdisj (hU_mem i) (hU_mem j) hne_ij) with h1 | h2
    · exact h1
    · exact absurd ((hlt_inf.trans (uInfPt_lt_uSupPt_of_isOpen (hopen _ (hU_mem j))
        (hne _ (hU_mem j)))).trans_le h2) (lt_irrefl _)
  have hclo : ∀ i : Fin M, closure (U_of i) =
      Set.Icc (uInfPt hab (U_of i)) (uSupPt hab (U_of i)) := fun i ↦
    closure_eq_Icc_of_isOpen_ordConnected (hopen _ (hU_mem i)) (hne _ (hU_mem i))
      (hord _ (hU_mem i))
  have hcov_k : ∀ x : Set.Icc a b, ∃ k : Fin M, x ∈ closure (U_of k) := fun x ↦ by
    have hx : x ∈ ⋃ U ∈ 𝒰, closure U := hcov.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion₂.mp hx with ⟨U, hU, hxU⟩
    obtain ⟨k, hk⟩ := hf_bij.2 ⟨U, hU⟩
    have hUk : U_of k = U := congrArg Subtype.val hk
    exact ⟨k, hUk.symm ▸ hxU⟩
  have hinf0 : uInfPt hab (U_of ⟨0, hM⟩) = PcMap.leftEnd (hab := hab) := by
    obtain ⟨k, hk⟩ := hcov_k (PcMap.leftEnd (hab := hab))
    rw [hclo k] at hk
    have hk_eq : uInfPt hab (U_of k) = PcMap.leftEnd (hab := hab) :=
      le_antisymm hk.1 (PcMap.leftEnd_le _)
    have h0k : (⟨0, hM⟩ : Fin M) ≤ k := Fin.le_iff_val_le_val.mpr (Nat.zero_le k.1)
    have hle : uInfPt hab (U_of ⟨0, hM⟩) ≤ uInfPt hab (U_of k) := by
      rw [hU_inf ⟨0, hM⟩, hU_inf k]; exact t.monotone h0k
    exact le_antisymm (hle.trans_eq hk_eq) (PcMap.leftEnd_le _)
  have hsupLast : uSupPt hab (U_of ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) =
      PcMap.rightEnd (hab := hab) := by
    obtain ⟨k, hk⟩ := hcov_k (PcMap.rightEnd (hab := hab))
    rw [hclo k] at hk
    have hk_eq : uSupPt hab (U_of k) = PcMap.rightEnd (hab := hab) :=
      le_antisymm (PcMap.le_rightEnd _) hk.2
    let last : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
    rcases eq_or_lt_of_le (show k ≤ last from Fin.le_iff_val_le_val.mpr (by
      have := k.isLt; dsimp [last]; omega)) with rfl | hlt
    · exact hk_eq
    · have hbad : PcMap.rightEnd (hab := hab) < PcMap.rightEnd (hab := hab) := calc
        PcMap.rightEnd (hab := hab) = uSupPt hab (U_of k) := hk_eq.symm
        _ ≤ uInfPt hab (U_of last) := hU_sup_le hlt
        _ < uSupPt hab (U_of last) := uInfPt_lt_uSupPt_of_isOpen (hopen _ (hU_mem last))
            (hne _ (hU_mem last))
        _ ≤ PcMap.rightEnd (hab := hab) := PcMap.le_rightEnd _
      exact absurd hbad (lt_irrefl _)
  have hadj : ∀ (i : Fin M) (hi : i.1 + 1 < M),
      uSupPt hab (U_of i) = uInfPt hab (U_of ⟨i.1 + 1, hi⟩) := fun i hi ↦ by
    let j : Fin M := ⟨i.1 + 1, hi⟩
    have hij : i < j := Fin.lt_def.mpr (Nat.lt_succ_self i.1)
    refine le_antisymm (hU_sup_le hij) ?_
    by_contra! hlt
    let m := midIcc (uSupPt hab (U_of i)) (uInfPt hab (U_of j))
    obtain ⟨k, hk⟩ := hcov_k m
    rw [hclo k] at hk
    rcases le_or_gt k i with hki | hik
    · have hk_sup : uSupPt hab (U_of k) ≤ uSupPt hab (U_of i) := by
        rcases eq_or_lt_of_le hki with rfl | hklt
        · exact le_rfl
        · exact (hU_sup_le hklt).trans
            (uInfPt_lt_uSupPt_of_isOpen (hopen _ (hU_mem i)) (hne _ (hU_mem i))).le
      exact (hk.2.trans hk_sup).not_gt (lt_midIcc hlt)
    · have hjk : j ≤ k := Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hik)
      have hk_inf : uInfPt hab (U_of j) ≤ uInfPt hab (U_of k) := by
        rw [hU_inf j, hU_inf k]; exact t.monotone hjk
      exact (hk_inf.trans hk.1).not_gt (midIcc_lt hlt)
  let s : Fin (M + 1) → Set.Icc a b := fun k ↦
    if hk : k.1 < M then uInfPt hab (U_of ⟨k.1, hk⟩) else PcMap.rightEnd (hab := hab)
  have hs_castSucc : ∀ i : Fin M, s i.castSucc = uInfPt hab (U_of i) := fun i ↦ by
    change (if hk : i.1 < M then uInfPt hab (U_of ⟨i.1, hk⟩) else _) = uInfPt hab (U_of i)
    simp only [i.isLt, ↓reduceDIte]
  have hs_succ : ∀ i : Fin M, s i.succ = uSupPt hab (U_of i) := fun i ↦ by
    change (if hk : i.1 + 1 < M then uInfPt hab (U_of ⟨i.1 + 1, hk⟩) else _) =
      uSupPt hab (U_of i)
    by_cases hi : i.1 + 1 < M
    · simp only [hi, ↓reduceDIte, (hadj i hi).symm]
    · simp only [hi, ↓reduceDIte]
      have hi_last : i = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ :=
        Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi_last, hsupLast]
  have hstep : ∀ i : Fin M, s i.castSucc < s i.succ := fun i ↦ by
    rw [hs_castSucc, hs_succ]
    exact uInfPt_lt_uSupPt_of_isOpen (hopen _ (hU_mem i)) (hne _ (hU_mem i))
  have hsMono : StrictMono s := fun k₁ k₂ hlt ↦ by
    rw [Fin.lt_def] at hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    clear hlt
    induction d generalizing k₁ k₂ with
    | zero =>
      have hk1 : k₁.1 < M := by have := k₂.isLt; omega
      have hk1_eq : k₁ = (⟨k₁.1, hk1⟩ : Fin M).castSucc := Fin.ext rfl
      have hk2_eq : k₂ = (⟨k₁.1, hk1⟩ : Fin M).succ := Fin.ext (by simp; omega)
      rw [hk1_eq, hk2_eq]
      exact hstep ⟨k₁.1, hk1⟩
    | succ d ih =>
      let mid : Fin (M + 1) := ⟨k₁.1 + d + 1, by have := k₂.isLt; omega⟩
      have h1 : s k₁ < s mid := ih (k₁ := k₁) (k₂ := mid) rfl
      have h2 : s mid < s k₂ := by
        have hmid_lt : mid.1 < M := by have := k₂.isLt; dsimp [mid] at *; omega
        have hmid_eq : mid = (⟨mid.1, hmid_lt⟩ : Fin M).castSucc := Fin.ext rfl
        have hk2_eq : k₂ = (⟨mid.1, hmid_lt⟩ : Fin M).succ := Fin.ext (by dsimp [mid]; omega)
        rw [hmid_eq, hk2_eq]
        exact hstep ⟨mid.1, hmid_lt⟩
      exact h1.trans h2
  have hs0 : s 0 = PcMap.leftEnd (hab := hab) := by
    change (if hk : (0 : ℕ) < M then uInfPt hab (U_of ⟨0, hk⟩) else _) = _
    have hM0 : (0 : ℕ) < M := hM
    simp only [hM0, ↓reduceDIte]
    exact hinf0
  have hslast : s (Fin.last M) = PcMap.rightEnd (hab := hab) := by
    change (if hk : M < M then _ else PcMap.rightEnd (hab := hab)) = _
    simp only [lt_irrefl M, ↓reduceDIte]
  refine ⟨M, s, e, rfl, hM, Order.isStrictIntervalSubdivision_iff.mpr ⟨hsMono, hs0, hslast⟩,
    fun i ↦ ?_⟩
  rw [hs_castSucc, hs_succ, he_val]
  exact Ioo_subset_of_ordConnected (hord _ (hU_mem i)) (hne _ (hU_mem i))

end SubdivisionBuilder

section SubmultiplicativityAndLapEntropy

/-- The interior of an order-connected subset of `Set.Icc a b` is order-connected. -/
theorem ordConnected_interior {a b : ℝ} {P : Set (Set.Icc a b)} (hP : P.OrdConnected) :
    (interior P).OrdConnected := ⟨fun x hx y hy z hz ↦ by
  rcases eq_or_lt_of_le hz.1 with rfl | hxz
  · exact hx
  · rcases eq_or_lt_of_le hz.2 with rfl | hzy
    · exact hy
    · exact (isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
        hP.out (interior_subset hx) (interior_subset hy) ⟨hw.1.le, hw.2.le⟩) ⟨hxz, hzy⟩⟩

/-- If an order-connected subset `P ⊆ Set.Icc a b` has non-empty interior, then
`closure (interior P) = closure P`. -/
theorem closure_interior_eq_of_ordConnected {a b : ℝ} {P : Set (Set.Icc a b)}
    (hP : P.OrdConnected) (hne : (interior P).Nonempty) : closure (interior P) = closure P := by
  refine Set.Subset.antisymm (closure_mono interior_subset) (isClosed_closure.closure_subset_iff.mpr
    fun x hxP ↦ ?_)
  obtain ⟨z, hzInt⟩ := hne
  have hzP : z ∈ P := interior_subset hzInt
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · have hz_lt : (x : ℝ) < z := Subtype.coe_lt_coe.mpr hxz
    let δ : ℝ := min (((z : ℝ) - x) / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (by linarith) (half_pos hε)
    have hδ_le : δ ≤ ((z : ℝ) - x) / 2 := min_le_left _ _
    let y : Set.Icc a b := ⟨(x : ℝ) + δ, ⟨by linarith [x.2.1, hδ], by linarith [z.2.2]⟩⟩
    have hxy : x < y := Subtype.coe_lt_coe.mp (by dsimp [y]; linarith)
    have hyz : y < z := Subtype.coe_lt_coe.mp (by dsimp [y]; linarith)
    have hyInt : y ∈ interior P := (isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
      hP.out hxP hzP ⟨hw.1.le, hw.2.le⟩) ⟨hxy, hyz⟩
    refine ⟨y, hyInt, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, show (x : ℝ) - y = -δ by dsimp [y]; ring, abs_neg,
      abs_of_pos hδ]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  · exact ⟨x, hzInt, by simp [hε]⟩
  · have hx_lt : (z : ℝ) < x := Subtype.coe_lt_coe.mpr hzx
    let δ : ℝ := min (((x : ℝ) - z) / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (by linarith) (half_pos hε)
    have hδ_le : δ ≤ ((x : ℝ) - z) / 2 := min_le_left _ _
    let y : Set.Icc a b := ⟨(x : ℝ) - δ, ⟨by linarith [z.2.1], by linarith [x.2.2, hδ]⟩⟩
    have hzy : z < y := Subtype.coe_lt_coe.mp (by dsimp [y]; linarith)
    have hyx : y < x := Subtype.coe_lt_coe.mp (by dsimp [y]; linarith)
    have hyInt : y ∈ interior P := (isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
      hP.out hzP hxP ⟨hw.1.le, hw.2.le⟩) ⟨hzy, hyx⟩
    refine ⟨y, hyInt, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, show (x : ℝ) - y = δ by dsimp [y]; ring, abs_of_pos hδ]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)

private lemma strictMonoOn_or_strictAntiOn_iterate_Ioo_local {a b : ℝ} {hab : a < b}
    (f : PcMap hab) {n : ℕ} {u v : Set.Icc a b} (huv : u < v)
    (hdisj : Disjoint (f.critRefinement.iterBoundarySet n) (Set.Ioo u v)) :
    StrictMonoOn (f^[n]) (Set.Ioo u v) ∨ StrictAntiOn (f^[n]) (Set.Ioo u v) := by
  have hsub_bd : f.iterBoundarySet n ⊆ f.critRefinement.iterBoundarySet n := by
    intro x hx
    rcases f.mem_iterBoundarySet_iff.mp hx with ⟨j, hj, hbd⟩
    refine f.critRefinement.mem_iterBoundarySet_iff.mpr ⟨j, hj, ?_⟩
    rw [funext f.critRefinement_apply, f.boundarySet_critRefinement]
    exact Or.inl hbd
  have hdisj_f : Disjoint (Set.Ioo u v) (f.iterBoundarySet n) :=
    (hdisj.mono_left hsub_bd).symm
  have hcont := f.continuousOn_iterate_of_disjoint_iterBoundarySet hdisj_f
  have hnocrit : ∀ x ∈ Set.Ioo u v, ¬ IsCriticalPoint (f^[n]) (Set.Ioo u v) x := fun x hx hc ↦
    Set.disjoint_left.mp hdisj
      (f.critSet_iterate_subset (Set.subset_compl_iff_disjoint_right.mpr hdisj_f) hc) hx
  exact strictMonoOn_or_strictAntiOn_Ioo_of_no_crit huv Subset.rfl hcont hnocrit

/-- Any monotone or antitone continuous extension `F` of `f^[m]` on the interior of an
order-connected set `P` is strictly monotone or strictly antitone on `interior P`. -/
theorem strictMonoOn_or_strictAntiOn_of_isMonoContExtOn_iterate {a b : ℝ} {hab : a < b}
    (f : PcMap hab) (m : ℕ) {P : Set (Set.Icc a b)} (hP : P.OrdConnected)
    {F : Set.Icc a b → Set.Icc a b}
    (hFmono : MonotoneOn F (interior P) ∨ AntitoneOn F (interior P))
    (hFlim : ∀ x ∈ interior P, Tendsto (f^[m]) (𝓝[≠] x) (𝓝 (F x))) :
    StrictMonoOn F (interior P) ∨ StrictAntiOn F (interior P) := by
  have hint_ord := ordConnected_interior hP
  have hconst_absurd : ∀ x ∈ interior P, ∀ y ∈ interior P, x < y →
      (∀ t ∈ Set.Ioo x y, F t = F x) → False := by
    intro x hx y hy hxy hconst
    obtain ⟨v, hxv, hdisj⟩ := exists_disjoint_Ioo_right
      ((f.critRefinement.finite_iterBoundarySet m).union (f.finite_iterBoundarySet m)) hxy
    let w := min v y
    have hxw : x < w := lt_min hxv hxy
    have hdisj_g : Disjoint (f.critRefinement.iterBoundarySet m) (Set.Ioo x w) :=
      (hdisj.mono_left Set.subset_union_left).mono_right
        (Set.Ioo_subset_Ioo_right (min_le_left v y))
    have hmono_iter := strictMonoOn_or_strictAntiOn_iterate_Ioo_local f hxw hdisj_g
    have hfx_eq : ∀ t ∈ Set.Ioo x w, f^[m] t = F x := fun t ht ↦ by
      have hty : t < y := ht.2.trans_le (min_le_right v y)
      have ht_int : t ∈ interior P := hint_ord.out hx hy ⟨ht.1.le, hty.le⟩
      have ht_not : t ∉ f.iterBoundarySet m :=
        Set.disjoint_right.mp (hdisj.mono_left Set.subset_union_right)
          ⟨ht.1, ht.2.trans_le (min_le_left v y)⟩
      have hle : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ h ↦ ne_of_gt h
      have := (nhdsGT_neBot_of_lt ht.2).mono hle
      have h1 := tendsto_nhds_unique
        (f.continuousAt_iterate_of_notMem_iterBoundarySet ht_not).continuousWithinAt
        (hFlim t ht_int)
      exact h1.trans (hconst t ⟨ht.1, hty⟩)
    let m₀ := midIcc x w
    let t₁ := midIcc x m₀
    let t₂ := midIcc m₀ w
    have ht12 : t₁ < t₂ := (midIcc_lt (lt_midIcc hxw)).trans (lt_midIcc (midIcc_lt hxw))
    have ht₁ : t₁ ∈ Set.Ioo x w :=
      ⟨lt_midIcc (lt_midIcc hxw), ht12.trans (midIcc_lt (midIcc_lt hxw))⟩
    have ht₂ : t₂ ∈ Set.Ioo x w :=
      ⟨(lt_midIcc (lt_midIcc hxw)).trans ht12, midIcc_lt (midIcc_lt hxw)⟩
    have hne_f : f^[m] t₁ ≠ f^[m] t₂ := hmono_iter.elim (fun hm ↦ (hm ht₁ ht₂ ht12).ne)
      (fun ha ↦ (ha ht₁ ht₂ ht12).ne')
    exact hne_f ((hfx_eq t₁ ht₁).trans (hfx_eq t₂ ht₂).symm)
  rcases hFmono with hm | ha
  · refine Or.inl fun x hx y hy hxy ↦ lt_of_le_of_ne (hm hx hy hxy.le) fun heq ↦ ?_
    exact hconst_absurd x hx y hy hxy (fun t ht ↦ le_antisymm
      (heq ▸ hm (hint_ord.out hx hy ⟨ht.1.le, ht.2.le⟩) hy ht.2.le)
      (hm hx (hint_ord.out hx hy ⟨ht.1.le, ht.2.le⟩) ht.1.le))
  · refine Or.inr fun x hx y hy hxy ↦ lt_of_le_of_ne (ha hx hy hxy.le) fun heq ↦ ?_
    exact hconst_absurd x hx y hy hxy (fun t ht ↦ le_antisymm
      (ha hx (hint_ord.out hx hy ⟨ht.1.le, ht.2.le⟩) ht.1.le)
      (heq ▸ ha (hint_ord.out hx hy ⟨ht.1.le, ht.2.le⟩) hy ht.2.le))

private lemma mem_closure_sdiff_finite_of_isOpen {a b : ℝ} {hab : a < b}
    {U E : Set (Set.Icc a b)} (hUo : IsOpen U) (hE : E.Finite) :
    U ⊆ closure (U \ E) := fun x hxU ↦ by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases Metric.isOpen_iff.mp hUo x hxU with ⟨δ, hδ, hball⟩
  let r := min ε δ
  have hr : 0 < r := lt_min hε hδ
  have hex : ∃ u v : ℝ, u < v ∧
      ∀ t ∈ Set.Ioo u v, ∃ ht : t ∈ Set.Icc a b, (⟨t, ht⟩ : Set.Icc a b) ∈ Metric.ball x r := by
    by_cases hax : a < (x : ℝ)
    · refine ⟨max a ((x : ℝ) - r / 2), (x : ℝ), max_lt hax (by linarith), fun t ht ↦ ?_⟩
      have htIcc : t ∈ Set.Icc a b := ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans x.2.2⟩
      refine ⟨htIcc, ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (x : ℝ) - r / 2 < t := (le_max_right _ _).trans_lt ht.1
      exact abs_lt.mpr ⟨by linarith, by linarith [ht.2]⟩
    · have hxa : (x : ℝ) = a := le_antisymm (le_of_not_gt hax) x.2.1
      refine ⟨a, min b (a + r / 2), lt_min hab (by linarith), fun t ht ↦ ?_⟩
      have htIcc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      refine ⟨htIcc, ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hxa]
      have h2 : t < a + r / 2 := ht.2.trans_le (min_le_right _ _)
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith⟩
  obtain ⟨u, v, huv, hIoo⟩ := hex
  have hnot : ¬ (∀ t ∈ Set.Ioo u v, ∃ ht, (⟨t, ht⟩ : Set.Icc a b) ∈ E) := by
    intro hall
    have hcount : (Set.Ioo u v).Countable := by
      let φ : Set.Ioo u v → E := fun t ↦ ⟨⟨t.1, (hall t.1 t.2).1⟩, (hall t.1 t.2).2⟩
      have hinj : Function.Injective φ := fun s t hst ↦
        Subtype.ext (congrArg (fun p : E ↦ (p.1 : ℝ)) hst)
      have : Finite E := hE
      exact Set.countable_coe_iff.mpr hinj.countable
    have hle : Cardinal.mk (Set.Ioo u v) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hcount
    rw [Cardinal.mk_Ioo_real huv] at hle
    exact (Cardinal.aleph0_lt_continuum.trans_le hle).false
  push Not at hnot
  obtain ⟨t, ht, hnotE⟩ := hnot
  obtain ⟨htIcc, htBall⟩ := hIoo t ht
  let y : Set.Icc a b := ⟨t, htIcc⟩
  refine ⟨y, ⟨hball (Metric.ball_subset_ball (min_le_right ε δ) htBall), fun hyE ↦
    hnotE htIcc hyE⟩, ?_⟩
  rw [dist_comm]
  exact Metric.ball_subset_ball (min_le_left ε δ) htBall

/-- Submultiplicativity `c_{m + n} ≤ c_m * c_n` (`main.tex:190`) for every `PcMap`. -/
theorem monotonePieceCount_iterate_add_le {a b : ℝ} {hab : a < b} (f : PcMap hab) (m n : ℕ) :
    monotonePieceCount hab (f^[m + n]) ≤
      monotonePieceCount hab (f^[m]) * monotonePieceCount hab (f^[n]) := by
  classical
  obtain ⟨_, partM, hpartM, hcard_m⟩ :=
    exists_isMonotonePartition_card_eq hab (monotonePartitions_iterate_nonempty f m)
  obtain ⟨_, partN, hpartN, hcard_n⟩ :=
    exists_isMonotonePartition_card_eq hab (monotonePartitions_iterate_nonempty f n)
  rw [mem_monotonePartitions_iff, isMonotonePartition_iff] at hpartM hpartN
  choose F hFcont hFmono hFlim using
    fun p : partM ↦ isMonoContExtOn_iff.mp (hpartM.2.2 p.1 p.2).2.2
  choose G hGcont hGmono hGlim using
    fun q : partN ↦ isMonoContExtOn_iff.mp (hpartN.2.2 q.1 q.2).2.2
  have hFstrict :
      ∀ p : partM, StrictMonoOn (F p) (interior p.1) ∨ StrictAntiOn (F p) (interior p.1) :=
    fun p ↦ strictMonoOn_or_strictAntiOn_of_isMonoContExtOn_iterate f m
      (hpartM.2.2 p.1 p.2).1 (hFmono p) (hFlim p)
  let cell : partM → partN → Set (Set.Icc a b) := fun p q ↦ interior (interior p.1 ∩ F p ⁻¹' q.1)
  have hcell_ord : ∀ p q, (cell p q).OrdConnected := fun p q ↦ by
    refine ordConnected_interior ⟨fun x hx y hy z hz ↦ ?_⟩
    have hzInt := (ordConnected_interior (hpartM.2.2 p.1 p.2).1).out hx.1 hy.1 hz
    refine ⟨hzInt, ?_⟩
    rcases hFmono p with hm | ha
    · exact (hpartN.2.2 q.1 q.2).1.out hx.2 hy.2 ⟨hm hx.1 hzInt hz.1, hm hzInt hy.1 hz.2⟩
    · exact (hpartN.2.2 q.1 q.2).1.out hy.2 hx.2 ⟨ha hzInt hy.1 hz.2, ha hx.1 hzInt hz.1⟩
  let goodPairs : Finset (partM × partN) := Finset.univ.filter fun pq ↦ (cell pq.1 pq.2).Nonempty
  let 𝒰 : Finset (Set (Set.Icc a b)) := goodPairs.image fun pq ↦ cell pq.1 pq.2
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := fun U hU ↦ by
    rcases Finset.mem_image.mp hU with ⟨_, _, rfl⟩; exact isOpen_interior
  have h𝒰_ne : ∀ U ∈ 𝒰, U.Nonempty := fun U hU ↦ by
    rcases Finset.mem_image.mp hU with ⟨pq, hpq, rfl⟩
    exact (Finset.mem_filter.mp hpq).2
  have h𝒰_ord : ∀ U ∈ 𝒰, U.OrdConnected := fun U hU ↦ by
    rcases Finset.mem_image.mp hU with ⟨pq, _, rfl⟩; exact hcell_ord pq.1 pq.2
  have h𝒰_disj : (𝒰 : Set (Set (Set.Icc a b))).PairwiseDisjoint _root_.id := by
    intro U hU V hV hUV
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hU) with ⟨⟨p₁, q₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hV) with ⟨⟨p₂, q₂⟩, _, rfl⟩
    refine Set.disjoint_left.mpr fun x hxU hxV ↦ ?_
    have hxU' := interior_subset hxU
    have hxV' := interior_subset hxV
    by_cases hp : p₁ = p₂
    · subst hp
      have hq : q₁ ≠ q₂ := fun h ↦ hUV (by subst h; rfl)
      exact Set.disjoint_left.mp (hpartN.1 q₁.2 q₂.2 (fun h ↦ hq (Subtype.ext h))) hxU'.2 hxV'.2
    · exact Set.disjoint_left.mp (hpartM.1 p₁.2 p₂.2 (fun h ↦ hp (Subtype.ext h)))
        (interior_subset hxU'.1) (interior_subset hxV'.1)
  have hcov_p : ∀ p : partM, interior p.1 ⊆ ⋃ U ∈ 𝒰, closure U := fun p ↦ by
    let badQ : Finset partN := Finset.univ.filter fun q : partN ↦ ¬ (cell p q).Nonempty
    let S : partN → Set (Set.Icc a b) := fun q ↦ interior p.1 ∩ F p ⁻¹' q.1
    have hS_ord : ∀ q : partN, (S q).OrdConnected := fun q ↦ ⟨fun x hx y hy z hz ↦ by
      have hz_int := (ordConnected_interior (hpartM.2.2 p.1 p.2).1).out hx.1 hy.1 hz
      refine ⟨hz_int, ?_⟩
      rcases hFmono p with hm | ha
      · exact (hpartN.2.2 q.1 q.2).1.out hx.2 hy.2 ⟨hm hx.1 hz_int hz.1, hm hz_int hy.1 hz.2⟩
      · exact (hpartN.2.2 q.1 q.2).1.out hy.2 hx.2 ⟨ha hz_int hy.1 hz.2, ha hx.1 hz_int hz.1⟩⟩
    have hS_bad_sub : ∀ q ∈ badQ, (S q).Subsingleton := fun q hq x hx y hy ↦ by
      by_contra hne
      have hnot := (Finset.mem_filter.mp hq).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : midIcc x y ∈ cell p q :=
          (isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
            (hS_ord q).out hx hy ⟨hw.1.le, hw.2.le⟩) ⟨lt_midIcc hlt, midIcc_lt hlt⟩
        exact hnot ⟨_, hm⟩
      · have hm : midIcc y x ∈ cell p q :=
          (isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
            (hS_ord q).out hy hx ⟨hw.1.le, hw.2.le⟩) ⟨lt_midIcc hgt, midIcc_lt hgt⟩
        exact hnot ⟨_, hm⟩
    let E : Set (Set.Icc a b) := ⋃ q ∈ badQ, S q
    have hE_fin : E.Finite := badQ.finite_toSet.biUnion fun q hq ↦ (hS_bad_sub q hq).finite
    have hsub_clo : interior p.1 \ E ⊆ ⋃ U ∈ 𝒰, closure U := fun x ⟨hx_int, hxnotE⟩ ↦ by
      have hFx_cov : F p x ∈ ⋃ Q ∈ partN, Q := hpartN.2.1.symm ▸ Set.mem_univ _
      rcases Set.mem_iUnion₂.mp hFx_cov with ⟨Q, hQ, hFxQ⟩
      let q : partN := ⟨Q, hQ⟩
      have hxSq : x ∈ S q := ⟨hx_int, hFxQ⟩
      have hq_good : (cell p q).Nonempty := by
        by_contra hbad
        exact hxnotE (Set.mem_iUnion₂.mpr
          ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩, hxSq⟩)
      have hpq : (p, q) ∈ goodPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_good⟩
      refine Set.mem_iUnion₂.mpr ⟨cell p q, Finset.mem_image_of_mem _ hpq, ?_⟩
      rw [closure_interior_eq_of_ordConnected (hS_ord q) hq_good]
      exact subset_closure hxSq
    have hclosed_rhs : IsClosed (⋃ U ∈ 𝒰, closure U) :=
      𝒰.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    exact (@mem_closure_sdiff_finite_of_isOpen a b hab (interior p.1) E isOpen_interior
      hE_fin).trans (hclosed_rhs.closure_subset_iff.mpr hsub_clo)
  have h𝒰_cov : (⋃ U ∈ 𝒰, closure U) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hxcov : x ∈ ⋃ P ∈ partM, P := hpartM.2.1.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion₂.mp hxcov with ⟨P, hP, hxP⟩
    let p : partM := ⟨P, hP⟩
    have hx_clo : x ∈ closure (interior p.1) := by
      rw [closure_interior_eq_of_ordConnected (hpartM.2.2 P hP).1 (hpartM.2.2 P hP).2.1]
      exact subset_closure hxP
    have hclosed_rhs : IsClosed (⋃ U ∈ 𝒰, closure U) :=
      𝒰.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    exact hclosed_rhs.closure_subset_iff.mpr (hcov_p p) hx_clo
  have h𝒰_nonempty : 𝒰.Nonempty := by
    have hx : PcMap.leftEnd (hab := hab) ∈ ⋃ U ∈ 𝒰, closure U := h𝒰_cov.symm ▸ Set.mem_univ _
    rcases Set.mem_iUnion₂.mp hx with ⟨U, hU, _⟩
    exact ⟨U, hU⟩
  obtain ⟨M, s, e, hMeq, hM, hs, hesub⟩ := exists_subdiv_of_pairwiseDisjoint_isOpen_ordConnected
    h𝒰_nonempty h𝒰_open h𝒰_ne h𝒰_ord h𝒰_disj h𝒰_cov
  have hM_le : M ≤ partM.card * partN.card := by
    calc
      M = 𝒰.card := hMeq
      _ ≤ goodPairs.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (partM × partN)).card := Finset.card_filter_le _ _
      _ = partM.card * partN.card := by simp
  obtain ⟨partMN, hpartMN, hcard_mn⟩ := isMonotonePartition_subdiv_of_Ioo (hab := hab) (f^[m + n])
    ⟨f.iterBoundarySet (m + n), f.finite_iterBoundarySet (m + n),
      fun _ ht ↦ f.continuousAt_iterate_of_notMem_iterBoundarySet ht⟩ hM hs fun i ↦ by
    have he_mem : (e i).1 ∈ 𝒰 := (e i).2
    obtain ⟨⟨p, q⟩, _, hUeq⟩ := Finset.mem_image.mp he_mem
    have hIoo_sub : Set.Ioo (s i.castSucc) (s i.succ) ⊆ cell p q := by
      simpa only [hUeq] using hesub i
    have hIoo_intP : Set.Ioo (s i.castSucc) (s i.succ) ⊆ interior p.1 := fun x hx ↦
      (interior_subset (hIoo_sub hx)).1
    have hIoo_intQ : ∀ x ∈ Set.Ioo (s i.castSucc) (s i.succ), F p x ∈ interior q.1 := by
      intro x hx
      let t₁ := midIcc (s i.castSucc) x
      let t₂ := midIcc x (s i.succ)
      have ht1 : t₁ ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
        ⟨lt_midIcc hx.1, (midIcc_lt hx.1).trans hx.2⟩
      have ht2 : t₂ ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
        ⟨hx.1.trans (lt_midIcc hx.2), midIcc_lt hx.2⟩
      have ht1x : t₁ < x := midIcc_lt hx.1
      have hxt2 : x < t₂ := lt_midIcc hx.2
      have hq1 : F p t₁ ∈ q.1 := (interior_subset (hIoo_sub ht1)).2
      have hq2 : F p t₂ ∈ q.1 := (interior_subset (hIoo_sub ht2)).2
      rcases hFstrict p with hm | ha
      · have h1 := hm (hIoo_intP ht1) (hIoo_intP hx) ht1x
        have h2 := hm (hIoo_intP hx) (hIoo_intP ht2) hxt2
        exact (isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
          (hpartN.2.2 q.1 q.2).1.out hq1 hq2 ⟨hw.1.le, hw.2.le⟩) ⟨h1, h2⟩
      · have h1 := ha (hIoo_intP hx) (hIoo_intP ht2) hxt2
        have h2 := ha (hIoo_intP ht1) (hIoo_intP hx) ht1x
        exact (isOpen_Ioo.subset_interior_iff.mpr fun w hw ↦
          (hpartN.2.2 q.1 q.2).1.out hq2 hq1 ⟨hw.1.le, hw.2.le⟩) ⟨h1, h2⟩
    let H : Set.Icc a b → Set.Icc a b := fun x ↦ G q (F p x)
    have hHcont : ContinuousOn H (Set.Ioo (s i.castSucc) (s i.succ)) :=
      (hGcont q).comp ((hFcont p).mono hIoo_intP) hIoo_intQ
    have hHmono : MonotoneOn H (Set.Ioo (s i.castSucc) (s i.succ)) ∨
        AntitoneOn H (Set.Ioo (s i.castSucc) (s i.succ)) := by
      rcases hFstrict p with hmF | haF <;> rcases hGmono q with hmG | haG
      · exact Or.inl fun x hx y hy hxy ↦
          hmG (hIoo_intQ x hx) (hIoo_intQ y hy) (hmF.monotoneOn (hIoo_intP hx) (hIoo_intP hy) hxy)
      · exact Or.inr fun x hx y hy hxy ↦
          haG (hIoo_intQ x hx) (hIoo_intQ y hy) (hmF.monotoneOn (hIoo_intP hx) (hIoo_intP hy) hxy)
      · exact Or.inr fun x hx y hy hxy ↦
          hmG (hIoo_intQ y hy) (hIoo_intQ x hx) (haF.antitoneOn (hIoo_intP hx) (hIoo_intP hy) hxy)
      · exact Or.inl fun x hx y hy hxy ↦
          haG (hIoo_intQ y hy) (hIoo_intQ x hx) (haF.antitoneOn (hIoo_intP hx) (hIoo_intP hy) hxy)
    let Ebad : Set (Set.Icc a b) :=
      f.iterBoundarySet m ∪ (Set.Ioo (s i.castSucc) (s i.succ) ∩ F p ⁻¹' f.iterBoundarySet n)
    have hF_inj : Set.InjOn (F p) (Set.Ioo (s i.castSucc) (s i.succ)) :=
      ((hFstrict p).elim StrictMonoOn.injOn StrictAntiOn.injOn).mono hIoo_intP
    have hEbad_fin : Ebad.Finite := by
      refine (f.finite_iterBoundarySet m).union ?_
      have himg : (F p '' (Set.Ioo (s i.castSucc) (s i.succ) ∩
          F p ⁻¹' f.iterBoundarySet n)).Finite :=
        (f.finite_iterBoundarySet n).subset (Set.image_subset_iff.mpr Set.inter_subset_right)
      exact himg.of_finite_image (hF_inj.mono Set.inter_subset_left)
    have hHlim : ∀ x ∈ Set.Ioo (s i.castSucc) (s i.succ),
        Tendsto (f^[m + n]) (𝓝[≠] x) (𝓝 (H x)) := fun x hx ↦ by
      have hclosed : IsClosed (Ebad \ {x}) := (hEbad_fin.subset Set.sdiff_subset).isClosed
      have hnhds : Set.Ioo (s i.castSucc) (s i.succ) ∩ (Ebad \ {x})ᶜ ∈ 𝓝[≠] x :=
        nhdsWithin_le_nhds (Filter.inter_mem (isOpen_Ioo.mem_nhds hx)
          (hclosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
      have hH_at : ContinuousAt H x :=
        (hHcont x hx).continuousAt (isOpen_Ioo.mem_nhds hx)
      refine (hH_at.continuousWithinAt (s := {x}ᶜ)).congr' ?_
      filter_upwards [hnhds, self_mem_nhdsWithin] with w hw hne_wx
      have hw_not_bad : w ∉ Ebad := fun h ↦ hw.2 ⟨h, hne_wx⟩
      have hw_not_m : w ∉ f.iterBoundarySet m := fun h ↦ hw_not_bad (Or.inl h)
      have hFw_not_n : F p w ∉ f.iterBoundarySet n := fun h ↦
        hw_not_bad (Or.inr ⟨hw.1, h⟩)
      have hle_w : 𝓝[>] w ≤ 𝓝[≠] w := nhdsWithin_mono w fun _ h ↦ ne_of_gt h
      have := (nhdsGT_neBot_of_lt hw.1.2).mono hle_w
      have hfm_w : f^[m] w = F p w := tendsto_nhds_unique
        (f.continuousAt_iterate_of_notMem_iterBoundarySet hw_not_m).continuousWithinAt
        (hFlim p w (hIoo_intP hw.1))
      have hq_nhds := hIoo_intQ w hw.1
      have hle_Fw : (𝓝[≠] (F p w)).NeBot := by
        obtain ⟨y₁, hy₁, hy₁_lt⟩ : ∃ y₁ ∈ interior q.1, y₁ < F p w := by
          rcases Metric.isOpen_iff.mp isOpen_interior (F p w) hq_nhds with ⟨ε, hε, hball⟩
          by_cases ha_lt : a < (F p w : ℝ)
          · let y₁ : Set.Icc a b := ⟨max a ((F p w : ℝ) - ε / 2),
              ⟨le_max_left _ _, max_le hab.le (by linarith [(F p w).2.2])⟩⟩
            have hy1_lt : y₁ < F p w := Subtype.coe_lt_coe.mp (max_lt ha_lt (by linarith))
            have hy1_ball : y₁ ∈ Metric.ball (F p w) ε := by
              rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
              have h1 : (F p w : ℝ) - ε / 2 ≤ y₁ := le_max_right _ _
              have h2 : (y₁ : ℝ) < F p w := hy1_lt
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            exact ⟨y₁, hball hy1_ball, hy1_lt⟩
          · exfalso
            have hFa : (F p w : ℝ) = a := le_antisymm (le_of_not_gt ha_lt) (F p w).2.1
            let t₀ := midIcc (s i.castSucc) w
            have ht₀ : t₀ ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
              ⟨lt_midIcc hw.1.1, (midIcc_lt hw.1.1).trans hw.1.2⟩
            have ht₀_lt_w : t₀ < w := midIcc_lt hw.1.1
            have hFa_le : (F p w : ℝ) ≤ (F p t₀ : ℝ) := by
              rw [hFa]; exact (F p t₀).2.1
            rcases hFstrict p with hm | ha
            · exact (hm (hIoo_intP ht₀) (hIoo_intP hw.1) ht₀_lt_w).not_ge
                (Subtype.coe_le_coe.mp hFa_le)
            · let t₃ := midIcc w (s i.succ)
              have ht₃ : t₃ ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
                ⟨hw.1.1.trans (lt_midIcc hw.1.2), midIcc_lt hw.1.2⟩
              have hw_lt_t₃ : w < t₃ := lt_midIcc hw.1.2
              have hFa_le3 : (F p w : ℝ) ≤ (F p t₃ : ℝ) := by
                rw [hFa]; exact (F p t₃).2.1
              exact (ha (hIoo_intP hw.1) (hIoo_intP ht₃) hw_lt_t₃).not_ge
                (Subtype.coe_le_coe.mp hFa_le3)
        have hle_lt : 𝓝[<] (F p w) ≤ 𝓝[≠] (F p w) := nhdsWithin_mono _ fun _ h ↦ ne_of_lt h
        exact (nhdsLT_neBot_of_lt hy₁_lt).mono hle_lt
      have hfn_Fw : f^[n] (F p w) = G q (F p w) := tendsto_nhds_unique
        (f.continuousAt_iterate_of_notMem_iterBoundarySet hFw_not_n).continuousWithinAt
        (hGlim q (F p w) hq_nhds)
      change G q (F p w) = f^[m + n] w
      rw [add_comm m n, Function.iterate_add_apply, hfm_w, hfn_Fw]
    exact isMonoContExtOn_iff.mpr ⟨H, hHcont, hHmono, hHlim⟩
  exact (monotonePieceCount_le_of_isMonotonePartition (mem_monotonePartitions_iff.mp hpartMN)).trans
    (hcard_mn.symm ▸ hcard_m ▸ hcard_n ▸ hM_le)

/-- Subadditivity of `n ↦ Real.log (monotonePieceCount hab (f^[n]))` (`main.tex:190`). -/
theorem subadditive_log_monotonePieceCount {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    Subadditive (fun n : ℕ ↦ Real.log (monotonePieceCount hab (f^[n]) : ℝ)) := fun m n ↦ by
  have hm_pos : (0 : ℝ) < (monotonePieceCount hab (f^[m]) : ℝ) :=
    Nat.cast_pos.mpr (one_le_monotonePieceCount_iterate f m)
  have hn_pos : (0 : ℝ) < (monotonePieceCount hab (f^[n]) : ℝ) :=
    Nat.cast_pos.mpr (one_le_monotonePieceCount_iterate f n)
  have hmn_pos : (0 : ℝ) < (monotonePieceCount hab (f^[m + n]) : ℝ) :=
    Nat.cast_pos.mpr (one_le_monotonePieceCount_iterate f (m + n))
  rw [← Real.log_mul hm_pos.ne' hn_pos.ne']
  exact Real.log_le_log hmn_pos (by exact_mod_cast monotonePieceCount_iterate_add_le f m n)

/-- Misiurewicz--Szlenk monotonicity-piece growth rate `lim_{n → ∞} (log c_n) / n`
(`main.tex:190`), defined via Fekete's infimum formula. -/
noncomputable def lapEntropy {a b : ℝ} (hab : a < b) (f : PcMap hab) : ℝ :=
  sInf ((fun n : ℕ ↦ Real.log (monotonePieceCount hab (f^[n]) : ℝ) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional expansion of `lapEntropy`. -/
theorem lapEntropy_def {a b : ℝ} (hab : a < b) (f : PcMap hab) :
    lapEntropy hab f =
      sInf ((fun n : ℕ ↦ Real.log (monotonePieceCount hab (f^[n]) : ℝ) / (n : ℝ)) ''
        Set.Ici 1) := by rfl

/-- Nonnegativity of `lapEntropy`. -/
theorem lapEntropy_nonneg {a b : ℝ} (hab : a < b) (f : PcMap hab) : 0 ≤ lapEntropy hab f := by
  rw [lapEntropy_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_monotonePieceCount_iterate f n)))
    (Nat.cast_nonneg n)

/-- Refining critical points preserves `lapEntropy` (`main.tex:980`). -/
@[simp]
theorem lapEntropy_critRefinement {a b : ℝ} (hab : a < b) (f : PcMap hab) :
    lapEntropy hab f.critRefinement = lapEntropy hab f := by
  simp only [lapEntropy_def, funext f.critRefinement_apply]

/-- Fekete convergence `lim_{n → ∞} (log c_n) / n = lapEntropy hab f` (`main.tex:190`). -/
theorem tendsto_log_monotonePieceCount_div {a b : ℝ} (hab : a < b) (f : PcMap hab) :
    Tendsto (fun n : ℕ ↦ Real.log (monotonePieceCount hab (f^[n]) : ℝ) / (n : ℝ)) atTop
      (𝓝 (lapEntropy hab f)) := by
  have hbdd : BddBelow (Set.range fun n : ℕ ↦
      Real.log (monotonePieceCount hab (f^[n]) : ℝ) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_monotonePieceCount_iterate f n)))
      (Nat.cast_nonneg n)
  have hlim := (subadditive_log_monotonePieceCount f).tendsto_lim hbdd
  rw [lapEntropy_def]
  rwa [Subadditive.lim] at hlim

end SubmultiplicativityAndLapEntropy

end Papers.arxiv_2404_10867
