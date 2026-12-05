module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.PolygonalAndCurveClass
public import TauCeti.Topology.JordanCurve.Basic

import TauCeti.Topology.JordanCurve.Interval

/-!
# Greedy Loop Excision and Jordan Curve Extraction

Greedy loop-excision sequences `seqT` and `seqS`, finite termination under `(A1)`–`(A3)`, and
Jordan closed curve extraction (`sec:curve`, `fig:jordan`) for Kuniyasu Misu, *"A game-theoretic
approach to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `LocalInjectiveAtZero`, `seqT`, `seqS`, `seqT_lt_seqS_of_lt`, `exists_greedy_exit`,
  `excisedPartial`, `excisedLen`, `excisedCurve`, `isJordanCurve_excisedCurve`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-- Local injectivity assumption `(A3)` at `0` (`sec:curve`): `γ|_{[0, N)}` is injective in
`[0, δ)` for some `δ > 0`. -/
def LocalInjectiveAtZero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) : Prop :=
  ∃ δ > 0, ∀ t ∈ Set.Ico (0 : ℝ) δ, InjectiveAtOn γ (Set.Ico 0 (N : ℝ)) t

/-- Unfolding lemma for `LocalInjectiveAtZero`. -/
theorem localInjectiveAtZero_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    LocalInjectiveAtZero γ N ↔
      ∃ δ > 0, ∀ t ∈ Set.Ico (0 : ℝ) δ, InjectiveAtOn γ (Set.Ico 0 (N : ℝ)) t := by
  rw [LocalInjectiveAtZero]

/-- Characterization lemma for `LocalInjectiveAtZero`. -/
@[simp]
theorem localInjectiveAtZero_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    LocalInjectiveAtZero γ N ↔
      ∃ δ > 0, ∀ t ∈ Set.Ico (0 : ℝ) δ, InjectiveAtOn γ (Set.Ico 0 (N : ℝ)) t :=
  Iff.rfl

private def seqSStep (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (t : ℝ) : ℝ :=
  sSup {τ ∈ Set.Icc t (N : ℝ) | ∀ u ∈ Set.Ioo t τ, InjectiveAtOn γ (Set.Ioc t (N : ℝ)) u}

/-- Greedy loop-removal start times `seqT γ N k` (`0`-indexed, `seqT γ N 0 = 0`). -/
def seqT (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sSup {τ ∈ Set.Icc (0 : ℝ) (N : ℝ) | γ τ = γ (seqSStep γ N (seqT γ N k))}

/-- Greedy loop-removal end times `seqS γ N k` (`0`-indexed). -/
def seqS (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (k : ℕ) : ℝ :=
  seqSStep γ N (seqT γ N k)

@[simp]
theorem seqT_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) : seqT γ N 0 = 0 := by
  rw [seqT]

theorem seqS_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (k : ℕ) :
    seqS γ N k = sSup {τ ∈ Set.Icc (seqT γ N k) (N : ℝ) |
      ∀ u ∈ Set.Ioo (seqT γ N k) τ, InjectiveAtOn γ (Set.Ioc (seqT γ N k) (N : ℝ)) u} := by
  rw [seqS, seqSStep]

theorem seqT_succ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (k : ℕ) :
    seqT γ N (k + 1) = sSup {τ ∈ Set.Icc (0 : ℝ) (N : ℝ) | γ τ = γ (seqS γ N k)} := by
  rw [seqT, seqS]

theorem seqT_nonneg_and_le (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (k : ℕ) :
    0 ≤ seqT γ N k ∧ seqT γ N k ≤ (N : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hs_ge : seqT γ N k ≤ seqS γ N k := by
        rw [seqS_def]
        exact le_csSup ⟨N, fun _ h ↦ h.1.2⟩ ⟨⟨le_rfl, ih.2⟩, fun _ h ↦ (h.1.not_ge h.2.le).elim⟩
      have hs_le : seqS γ N k ≤ N := by
        rw [seqS_def]
        exact csSup_le ⟨seqT γ N k, ⟨le_rfl, ih.2⟩, fun _ h ↦ (h.1.not_ge h.2.le).elim⟩
          fun _ h ↦ h.1.2
      rw [seqT_succ]
      refine ⟨(ih.1.trans hs_ge).trans (le_csSup ⟨N, fun _ h ↦ h.1.2⟩
        ⟨⟨ih.1.trans hs_ge, hs_le⟩, rfl⟩), ?_⟩
      exact csSup_le ⟨seqS γ N k, ⟨ih.1.trans hs_ge, hs_le⟩, rfl⟩ fun _ h ↦ h.1.2

theorem seqT_le_seqS (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (k : ℕ) :
    seqT γ N k ≤ seqS γ N k := by
  have h := (seqT_nonneg_and_le γ N k).2
  rw [seqS_def]
  exact le_csSup ⟨N, fun _ h' ↦ h'.1.2⟩ ⟨⟨le_rfl, h⟩, fun _ hu ↦ (hu.1.not_ge hu.2.le).elim⟩

theorem seqS_le_N (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (k : ℕ) :
    seqS γ N k ≤ (N : ℝ) := by
  have h := (seqT_nonneg_and_le γ N k).2
  rw [seqS_def]
  exact csSup_le ⟨seqT γ N k, ⟨le_rfl, h⟩, fun _ hu ↦ (hu.1.not_ge hu.2.le).elim⟩
    fun _ h' ↦ h'.1.2

theorem seqS_le_seqT_succ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) (k : ℕ) :
    seqS γ N k ≤ seqT γ N (k + 1) := by
  have hs0 : 0 ≤ seqS γ N k := (seqT_nonneg_and_le γ N k).1.trans (seqT_le_seqS γ N k)
  rw [seqT_succ]
  exact le_csSup ⟨N, fun _ h ↦ h.1.2⟩ ⟨⟨hs0, seqS_le_N γ N k⟩, rfl⟩

theorem concatCurve_seqT_succ {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap) (k : ℕ) :
    concatCurve γMap N CMap (seqT (concatCurve γMap N CMap) N (k + 1)) =
      concatCurve γMap N CMap (seqS (concatCurve γMap N CMap) N k) := by
  let γ := concatCurve γMap N CMap
  have hs_mem : seqS γ N k ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
    ⟨(seqT_nonneg_and_le γ N k).1.trans (seqT_le_seqS γ N k), seqS_le_N γ N k⟩
  let S : Set ℝ := Set.Icc (0 : ℝ) (N : ℝ) ∩ γ ⁻¹' {γ (seqS γ N k)}
  have hS_closed : IsClosed S := (continuousOn_concatCurve hA1 hA2).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_singleton (x := γ (seqS γ N k)))
  have hS_eq : S = {τ ∈ Set.Icc (0 : ℝ) (N : ℝ) | γ τ = γ (seqS γ N k)} := rfl
  rw [seqT_succ, ← hS_eq]
  exact (hS_closed.csSup_mem ⟨seqS γ N k, hs_mem, rfl⟩ ⟨N, fun _ h ↦ h.1.2⟩).2

theorem injectiveAtOn_of_mem_Ioo_seqS (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (seqT γ N k) (seqS γ N k)) :
    InjectiveAtOn γ (Set.Ioc (seqT γ N k) (N : ℝ)) u := by
  have hle := (seqT_nonneg_and_le γ N k).2
  let S : Set ℝ := {τ ∈ Set.Icc (seqT γ N k) (N : ℝ) |
    ∀ x ∈ Set.Ioo (seqT γ N k) τ, InjectiveAtOn γ (Set.Ioc (seqT γ N k) (N : ℝ)) x}
  have hne : S.Nonempty := ⟨seqT γ N k, ⟨le_rfl, hle⟩, fun _ hx ↦ (hx.1.not_ge hx.2.le).elim⟩
  have hlt : u < sSup S := (seqS_def γ N k).symm ▸ hu.2
  have hS_bdd : BddAbove S := ⟨N, fun (_ : ℝ) (h : _ ∈ S) ↦ h.1.2⟩
  obtain ⟨τ, hτ, huτ⟩ := (lt_csSup_iff hS_bdd hne).mp hlt
  exact hτ.2 u ⟨hu.1, huτ⟩

private lemma exists_Ioo_subset_A_sdiff_B
    {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    (r : Fin N) :
    let γ := concatCurve γMap N CMap
    let A_r : Set ℝ := {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | ∀ k : Fin N, r.1 < k.1 → γ t ∉ CMap k}
    let B_r : Set ℝ := {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) |
      ¬ InjectiveAtOn γ (Set.Ioo (r.1 : ℝ) (r.1 + 1)) t}
    IsFiniteUnionOfIoo A_r ∧ B_r.Finite := by
  obtain ⟨_, h𝒞, _, _⟩ := (closedCurveCondition_iff _ _ _ _ _).mp hA2
  let γ := concatCurve γMap N CMap
  refine ⟨?_, ?_⟩
  · have hstep : ∀ s : Finset (Fin N), IsFiniteUnionOfIoo
        {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | ∀ k ∈ s, r.1 < k.1 → γ t ∉ CMap k} := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          convert isFiniteUnionOfIoo_Ioo (r.1 : ℝ) (r.1 + 1)
          simp
      | @insert k s _ ih =>
          by_cases hrk : r.1 < k.1
          · have hUk : IsFiniteUnionOfIoo
                {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | γ t ∉ CMap k} := by
              have heq : {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | γ t ∉ CMap k} =
                  {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | -(r.1 : ℝ) + 1 * t ∈
                    {u ∈ Set.Ioo (0 : ℝ) 1 | γMap (CMap r) u ∉ CMap k}} := by
                ext t
                simp only [mem_Ioo, neg_add_eq_sub, one_mul]
                refine ⟨fun ⟨ht, hnot⟩ ↦ ⟨ht, ⟨by linarith, by linarith⟩, ?_⟩,
                  fun ⟨ht, _, hnot⟩ ↦ ⟨ht, ?_⟩⟩
                · change concatCurve γMap N CMap t ∉ CMap k at hnot
                  rwa [← concatCurve_apply_of_mem_Icc hA2 r ⟨ht.1.le, ht.2.le⟩]
                · change concatCurve γMap N CMap t ∉ CMap k
                  rwa [concatCurve_apply_of_mem_Icc hA2 r ⟨ht.1.le, ht.2.le⟩]
              rw [heq]
              exact (((curveClassCondition_iff _ _).mp hA1 (CMap r) (h𝒞 r)).2.2.2
                (CMap k) (h𝒞 k)).preimage_affine (-(r.1 : ℝ)) zero_lt_one (r.1 : ℝ) (r.1 + 1)
            have heq : {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) |
                ∀ j ∈ insert k s, r.1 < j.1 → γ t ∉ CMap j} =
                {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | γ t ∉ CMap k} ∩
                  {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | ∀ j ∈ s, r.1 < j.1 → γ t ∉ CMap j} := by
              ext t; simp only [mem_inter_iff, Finset.mem_insert, forall_eq_or_imp]
              exact ⟨fun ⟨ht, h1, h2⟩ ↦ ⟨⟨ht, h1 hrk⟩, ⟨ht, h2⟩⟩,
                fun ⟨⟨ht, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨ht, fun _ ↦ h1, h2⟩⟩
            rw [heq]; exact hUk.inter ih
          · have heq : {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) |
                ∀ j ∈ insert k s, r.1 < j.1 → γ t ∉ CMap j} =
                {t ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | ∀ j ∈ s, r.1 < j.1 → γ t ∉ CMap j} := by
              ext t; simp only [Finset.mem_insert, forall_eq_or_imp]
              exact ⟨fun ⟨ht, _, h⟩ ↦ ⟨ht, h⟩, fun ⟨ht, h⟩ ↦ ⟨ht, fun hlt ↦ (hrk hlt).elim, h⟩⟩
            rw [heq]; exact ih
    simpa using hstep Finset.univ
  · have hinj : Function.Injective (fun t : ℝ ↦ t - (r.1 : ℝ)) := fun _ _ h ↦ by linarith
    refine (((curveClassCondition_iff _ _).mp hA1 (CMap r) (h𝒞 r)).2.2.1.preimage
        hinj.injOn).subset
      fun t ⟨ht, hnot⟩ ↦ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun hci ↦ hnot ?_⟩
    rw [injectiveAtOn_iff]
    intro s hs heq
    change concatCurve γMap N CMap s = concatCurve γMap N CMap t at heq
    rw [concatCurve_apply_of_mem_Icc hA2 r ⟨hs.1.le, hs.2.le⟩,
      concatCurve_apply_of_mem_Icc hA2 r ⟨ht.1.le, ht.2.le⟩] at heq
    linarith [((injectiveAtOn_iff _ _ _).mp hci) (s - (r.1 : ℝ))
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ heq]

private lemma exists_Ioo_right_disjoint_finite {t : ℝ} {F : Set ℝ} (hF : F.Finite) {δ : ℝ}
    (hδ : 0 < δ) : ∃ δ' > 0, δ' ≤ δ ∧ ∀ u ∈ Set.Ioo t (t + δ'), u ∉ F := by
  classical
  let P := hF.toFinset.filter (fun x ↦ t < x)
  by_cases hP : P.Nonempty
  · let m := P.inf' hP id
    have hm : t < m := by
      obtain ⟨x, hx, heq⟩ := P.exists_mem_eq_inf' hP id
      have hmx : m = x := heq
      rw [hmx]; exact (Finset.mem_filter.mp hx).2
    refine ⟨min δ (m - t), lt_min hδ (sub_pos.mpr hm), min_le_left _ _, fun u hu huF ↦ ?_⟩
    have hle : m ≤ u := Finset.inf'_le id (Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr huF, hu.1⟩)
    linarith [hu.2, min_le_right δ (m - t)]
  · refine ⟨δ, hδ, le_rfl, fun u hu huF ↦ hP ⟨u, Finset.mem_filter.mpr
      ⟨hF.mem_toFinset.mpr huF, hu.1⟩⟩⟩

private lemma notMem_CMap_of_eq_seqS
    {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    {l : ℕ} {r k : Fin N} (hrk : r.1 < k.1)
    (ht_lt : seqT (concatCurve γMap N CMap) N (l + 1) < (r.1 : ℝ) + 1)
    {x : ℝ} (hx : concatCurve γMap N CMap x =
      concatCurve γMap N CMap (seqS (concatCurve γMap N CMap) N l))
    (hx_mem : concatCurve γMap N CMap x ∈ CMap k) : False := by
  obtain ⟨_, h𝒞, _, _⟩ := (closedCurveCondition_iff _ _ _ _ _).mp hA2
  rw [← ((curveClassCondition_iff _ _).mp hA1 (CMap k) (h𝒞 k)).2.1] at hx_mem
  obtain ⟨u, hu, hu_eq⟩ := hx_mem
  have hτ : (k.1 : ℝ) + u ∈ {τ ∈ Set.Icc (0 : ℝ) (N : ℝ) |
      concatCurve γMap N CMap τ =
        concatCurve γMap N CMap (seqS (concatCurve γMap N CMap) N l)} := by
    refine ⟨⟨by linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1), hu.1], by
      have : (k.1 : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      linarith [hu.2]⟩, ?_⟩
    rw [concatCurve_apply_of_mem_Icc hA2 k ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      add_sub_cancel_left, hu_eq, ← hx]
  have hle : (k.1 : ℝ) + u ≤ seqT (concatCurve γMap N CMap) N (l + 1) := by
    rw [seqT_succ]; exact le_csSup ⟨N, fun _ h ↦ h.1.2⟩ hτ
  have hrk' : (r.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast hrk
  linarith [hu.1]

private lemma exists_good_right_nhd
    {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    {r : Fin N} {s : ℝ} (hs_lo : (r.1 : ℝ) ≤ s) (hs_hi : s < (r.1 : ℝ) + 1)
    (hnot_CMap : ∀ k : Fin N, r.1 < k.1 → concatCurve γMap N CMap s ∉ CMap k)
    (hγs_ne_N : concatCurve γMap N CMap s ≠ concatCurve γMap N CMap (N : ℝ)) :
    let γ := concatCurve γMap N CMap
    ∃ δ > 0, s + δ ≤ (r.1 : ℝ) + 1 ∧ ∀ u ∈ Set.Ioo s (s + δ),
      (∀ k : Fin N, r.1 < k.1 → γ u ∉ CMap k) ∧
      InjectiveAtOn γ (Set.Ioo (r.1 : ℝ) (r.1 + 1)) u ∧ γ u ≠ γ (N : ℝ) := by
  classical
  obtain ⟨_, h𝒞, _, _⟩ := (closedCurveCondition_iff _ _ _ _ _).mp hA2
  let γ := concatCurve γMap N CMap
  have hAB := exists_Ioo_subset_A_sdiff_B hA1 hA2 r
  let A_r : Set ℝ := {u ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) | ∀ k : Fin N, r.1 < k.1 → γ u ∉ CMap k}
  have hs_cc : s ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
    ⟨(Nat.cast_nonneg r.1).trans hs_lo, hs_hi.le.trans (by exact_mod_cast r.isLt)⟩
  have hsub_A : ∃ δ₁ > 0, s + δ₁ ≤ (r.1 : ℝ) + 1 ∧ Set.Ioo s (s + δ₁) ⊆ A_r := by
    rcases eq_or_lt_of_le hs_lo with heq_r | hlt_r
    · by_contra hno
      have hno' : ¬ ∃ δ > 0, Set.Ioo (r.1 : ℝ) ((r.1 : ℝ) + δ) ⊆ A_r := by
        rintro ⟨δ, hδ, hsub⟩
        exact hno ⟨min δ 1, lt_min hδ zero_lt_one, by linarith [min_le_right δ 1],
          fun u hu ↦ hsub ⟨heq_r ▸ hu.1, by linarith [hu.2, min_le_left δ 1]⟩⟩
      obtain ⟨δ, hδ, hdisj⟩ := exists_Ioo_disjoint_of_not_subset_Ioo
        (by linarith : (r.1 : ℝ) < (r.1 : ℝ) + 1) hAB.1 (fun _ ⟨h, _⟩ ↦ h) hno'
      let seq : ℕ → ℝ := fun n ↦ (r.1 : ℝ) + min (δ / 2) (1 / ((n : ℝ) + 2))
      have hseq_mem : ∀ n, seq n ∈ Set.Ioo (r.1 : ℝ) (r.1 + δ) := fun n ↦
        ⟨lt_add_of_pos_right _ (lt_min (half_pos hδ) (by positivity)),
          by linarith [min_le_left (δ / 2) (1 / ((n : ℝ) + 2))]⟩
      have hseq_oo : ∀ n, seq n ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) := fun n ↦
        ⟨(hseq_mem n).1, by linarith [min_le_right (δ / 2) (1 / ((n : ℝ) + 2)),
          show (1 : ℝ) / ((n : ℝ) + 2) < 1 by rw [div_lt_one (by positivity)]; linarith]⟩
      have hpick : ∀ n : ℕ, ∃ k : Fin N, r.1 < k.1 ∧ γ (seq n) ∈ CMap k := fun n ↦ by
        by_contra hnone; push Not at hnone
        have hin : seq n ∈ Set.Ioo (r.1 : ℝ) (r.1 + δ) ∩ A_r := ⟨hseq_mem n, hseq_oo n, hnone⟩
        rw [hdisj] at hin; exact hin
      choose kf hkf_gt hkf_mem using hpick
      obtain ⟨k, hk_inf⟩ := Finite.exists_infinite_fiber kf
      have hk_set : (kf ⁻¹' {k}).Infinite := Set.infinite_coe_iff.mp hk_inf
      have hrk : r.1 < k.1 := by obtain ⟨n, rfl⟩ := hk_inf.nonempty; exact hkf_gt n
      have hC_closed : IsClosed (CMap k) := by
        rw [← ((curveClassCondition_iff _ _).mp hA1 (CMap k) (h𝒞 k)).2.1]
        exact (isCompact_Icc.image_of_continuousOn
          ((curveClassCondition_iff _ _).mp hA1 (CMap k) (h𝒞 k)).1).isClosed
      have hγs_mem : γ s ∈ CMap k := by
        refine hC_closed.closure_eq ▸ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
        obtain ⟨η, hη, hη_ball⟩ :=
          Metric.continuousWithinAt_iff.mp ((continuousOn_concatCurve hA1 hA2) s hs_cc) ε hε
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
        obtain ⟨n, hn1, hn2⟩ :=
          (hk_set.sdiff (Finset.finite_toSet (Finset.range (m + 2)))).nonempty
        have hnm : m + 2 ≤ n := by
          by_contra hlt; exact hn2 (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        have h1n : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ n + 2))
        have hdist_seq : dist (seq n) s < η := by
          rw [← heq_r, Real.dist_eq, add_sub_cancel_left,
            abs_of_nonneg (lt_min (half_pos hδ) (by positivity)).le]
          exact (min_le_right _ _).trans_lt (h1n.trans_lt hm)
        have hseq_cc : seq n ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
          ⟨(Nat.cast_nonneg r.1).trans (hseq_oo n).1.le,
            (hseq_oo n).2.le.trans (by exact_mod_cast r.isLt)⟩
        have hkn : kf n = k := Set.mem_preimage.mp hn1
        exact ⟨γ (seq n), hkn ▸ hkf_mem n,
          dist_comm (γ s) (γ (seq n)) ▸ hη_ball hseq_cc hdist_seq⟩
      exact hnot_CMap k hrk hγs_mem
    · obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp hAB.1.isOpen s ⟨⟨hlt_r, hs_hi⟩, hnot_CMap⟩
      refine ⟨min δ ((r.1 : ℝ) + 1 - s), lt_min hδ (sub_pos.mpr hs_hi),
        by linarith [min_le_right δ ((r.1 : ℝ) + 1 - s)], fun u hu ↦ hδ_ball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
      linarith [hu.2, min_le_left δ ((r.1 : ℝ) + 1 - s)]
  obtain ⟨δ₁, hδ₁, hδ₁_le, hδ₁_A⟩ := hsub_A
  obtain ⟨δ₂, hδ₂, hδ₂_le, hδ₂_B⟩ := exists_Ioo_right_disjoint_finite hAB.2 hδ₁
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp
    ((continuousOn_concatCurve hA1 hA2) s hs_cc) _ (dist_pos.mpr hγs_ne_N)
  refine ⟨min δ₂ η, lt_min hδ₂ hη, by linarith [min_le_left δ₂ η], fun u hu ↦ ?_⟩
  have hu_1 : u ∈ Set.Ioo s (s + δ₁) :=
    ⟨hu.1, hu.2.trans_le (by linarith [min_le_left δ₂ η])⟩
  have hu_2 : u ∈ Set.Ioo s (s + δ₂) :=
    ⟨hu.1, hu.2.trans_le (by linarith [min_le_left δ₂ η])⟩
  refine ⟨(hδ₁_A hu_1).2, (injectiveAtOn_iff _ _ _).mpr fun v hv heq ↦ ?_, fun heqN ↦ ?_⟩
  · by_contra hne
    exact hδ₂_B u hu_2
      ⟨(hδ₁_A hu_1).1, fun hinj ↦ hne (((injectiveAtOn_iff _ _ _).mp hinj) v hv heq)⟩
  · have hu_cc : u ∈ Set.Icc (0 : ℝ) (N : ℝ) := ⟨hs_cc.1.trans hu.1.le,
      by linarith [hu.2, min_le_left δ₂ η, hδ₂_le, hδ₁_le, (by exact_mod_cast r.isLt :
        (r.1 : ℝ) + 1 ≤ N)]⟩
    have hdu : dist u s < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2, min_le_right δ₂ η]
    have h := hη_ball hu_cc hdu
    change concatCurve γMap N CMap u = concatCurve γMap N CMap (N : ℝ) at heqN
    rw [heqN, dist_comm] at h
    exact h.false

private lemma eq_of_mem_Ioo_right_of_mem_A_not_B
    {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    {r : Fin N} {s u v : ℝ} (hs_lo : (r.1 : ℝ) ≤ s) (_hu_lo : s < u)
    (_hu_hi : u < (r.1 : ℝ) + 1)
    (hu_A : ∀ k : Fin N, r.1 < k.1 → concatCurve γMap N CMap u ∉ CMap k)
    (hu_inj : InjectiveAtOn (concatCurve γMap N CMap) (Set.Ioo (r.1 : ℝ) (r.1 + 1)) u)
    (hu_N : concatCurve γMap N CMap u ≠ concatCurve γMap N CMap (N : ℝ))
    (hsv : s < v) (hvN : v ≤ (N : ℝ))
    (heq : concatCurve γMap N CMap v = concatCurve γMap N CMap u) :
    v = u := by
  rcases lt_or_ge v ((r.1 : ℝ) + 1) with hv_lt | hv_ge
  · exact ((injectiveAtOn_iff _ _ _).mp hu_inj) v ⟨hs_lo.trans_lt hsv, hv_lt⟩ heq
  · by_cases hv_eqN : v = (N : ℝ)
    · exact absurd (heq.symm.trans (hv_eqN ▸ rfl)) hu_N
    · have hv0 : 0 ≤ v := (Nat.cast_nonneg r.1).trans (hs_lo.trans hsv.le)
      let k : Fin N := ⟨Nat.floor v, (Nat.floor_lt hv0).mpr (hvN.lt_of_ne hv_eqN)⟩
      have hrk : r.1 < k.1 := Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hv_ge))
      exact (hu_A k hrk (heq ▸ concatCurve_mem_CMap hA1 hA2 hv0 (hvN.lt_of_ne hv_eqN))).elim

theorem seqT_lt_seqS_of_lt {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    (hA3 : LocalInjectiveAtZero (concatCurve γMap N CMap) N)
    {j : ℕ} (hj : seqT (concatCurve γMap N CMap) N j < (N : ℝ)) :
    seqT (concatCurve γMap N CMap) N j < seqS (concatCurve γMap N CMap) N j := by
  classical
  obtain ⟨hN, _, _, _⟩ := (closedCurveCondition_iff _ _ _ _ _).mp hA2
  let γ := concatCurve γMap N CMap
  cases j with
  | zero =>
      obtain ⟨δ, hδ, hδ_inj⟩ := hA3
      let τ := min (δ / 2) (N : ℝ)
      have hτ_pos : 0 < τ := lt_min (half_pos hδ) (by exact_mod_cast hN)
      have hτ_mem : τ ∈ {τ ∈ Set.Icc (seqT γ N 0) (N : ℝ) |
          ∀ u ∈ Set.Ioo (seqT γ N 0) τ, InjectiveAtOn γ (Set.Ioc (seqT γ N 0) (N : ℝ)) u} := by
        refine ⟨⟨by simp [hτ_pos.le], min_le_right _ _⟩, fun u hu ↦
          (injectiveAtOn_iff _ _ _).mpr fun s hs heq ↦ ?_⟩
        simp only [seqT_zero] at hu hs
        have hu_ico : u ∈ Set.Ico (0 : ℝ) δ :=
          ⟨hu.1.le, hu.2.trans_le ((min_le_left _ _).trans (by linarith))⟩
        rcases hs.2.lt_or_eq with hs_lt | rfl
        · exact ((injectiveAtOn_iff _ _ _).mp (hδ_inj u hu_ico)) s ⟨hs.1.le, hs_lt⟩ heq
        · have heq0 : γ u = γ 0 := heq.symm.trans (concatCurve_zero_eq_end hA2).symm
          exact absurd (((injectiveAtOn_iff _ _ _).mp (hδ_inj 0 ⟨le_rfl, hδ⟩)) u
            ⟨hu.1.le, hu.2.trans_le (min_le_right _ _)⟩ heq0) hu.1.ne'
      rw [seqT_zero, seqS_def]
      exact hτ_pos.trans_le (le_csSup ⟨N, fun _ h ↦ h.1.2⟩ hτ_mem)
  | succ l =>
      let t := seqT γ N (l + 1)
      have ht_nonneg : 0 ≤ t := (seqT_nonneg_and_le γ N (l + 1)).1
      have hγt_ne_N : γ t ≠ γ (N : ℝ) := by
        intro heq
        have hle : (N : ℝ) ≤ t := by
          dsimp only [t]; rw [seqT_succ]
          exact le_csSup ⟨N, fun _ h ↦ h.1.2⟩
            ⟨⟨by positivity, le_rfl⟩, heq.symm.trans (concatCurve_seqT_succ hA1 hA2 l)⟩
        linarith
      let r : Fin N := ⟨Nat.floor t, (Nat.floor_lt ht_nonneg).mpr hj⟩
      have hnot_CMap : ∀ k : Fin N, r.1 < k.1 → γ t ∉ CMap k := fun k hrk hmem ↦
        notMem_CMap_of_eq_seqS hA1 hA2 hrk (Nat.lt_floor_add_one t)
          (concatCurve_seqT_succ hA1 hA2 l) hmem
      obtain ⟨δ, hδ, hδ_le, hδ_good⟩ := exists_good_right_nhd hA1 hA2 (Nat.floor_le ht_nonneg)
        (Nat.lt_floor_add_one t) hnot_CMap hγt_ne_N
      have hτ_mem : t + δ ∈ {τ ∈ Set.Icc t (N : ℝ) |
          ∀ u ∈ Set.Ioo t τ, InjectiveAtOn γ (Set.Ioc t (N : ℝ)) u} := by
        refine ⟨⟨by linarith, hδ_le.trans (by exact_mod_cast r.isLt)⟩, fun u hu ↦
          (injectiveAtOn_iff _ _ _).mpr fun v hv heq ↦ ?_⟩
        obtain ⟨hu_A, hu_inj, hu_N⟩ := hδ_good u hu
        exact eq_of_mem_Ioo_right_of_mem_A_not_B hA1 hA2 (r := r) (s := t)
          (Nat.floor_le ht_nonneg) hu.1 (hu.2.trans_le hδ_le) hu_A hu_inj hu_N
          hv.1 hv.2 heq
      have hbdd : BddAbove {τ ∈ Set.Icc t (N : ℝ) |
          ∀ u ∈ Set.Ioo t τ, InjectiveAtOn γ (Set.Ioc t (N : ℝ)) u} := ⟨N, fun _ h ↦ h.1.2⟩
      have hle := le_csSup hbdd hτ_mem
      rw [seqS_def]
      linarith

/-- Greedy termination (`sec:curve`): `seqS γ N m = N` or `seqT γ N (m + 1) = N` for some `m`. -/
theorem exists_greedy_exit {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    (hA3 : LocalInjectiveAtZero (concatCurve γMap N CMap) N) :
    ∃ m : ℕ, seqS (concatCurve γMap N CMap) N m = (N : ℝ) ∨
      seqT (concatCurve γMap N CMap) N (m + 1) = (N : ℝ) := by
  classical
  obtain ⟨hN, _, _, _⟩ := (closedCurveCondition_iff _ _ _ _ _).mp hA2
  let γ := concatCurve γMap N CMap
  by_contra hno; push Not at hno
  have hT_lt : ∀ k, seqT γ N k < (N : ℝ) := by
    intro k; cases k with
    | zero => simpa using hN
    | succ k => exact (seqT_nonneg_and_le γ N (k + 1)).2.lt_of_ne (hno k).2
  have hTS_lt : ∀ k, seqT γ N k < seqS γ N k := fun k ↦ seqT_lt_seqS_of_lt hA1 hA2 hA3 (hT_lt k)
  have hT_strict : StrictMono (seqT γ N) :=
    strictMono_nat_of_lt_succ fun k ↦ (hTS_lt k).trans_le (seqS_le_seqT_succ γ N k)
  have hfl_fin : ∀ r : Fin N, {k : ℕ | Nat.floor (seqT γ N k) = r.1}.Finite := by
    intro r
    let F_r := {k : ℕ | Nat.floor (seqT γ N k) = r.1}
    change F_r.Finite
    by_cases hF : F_r.Nonempty
    · let k₀ : ℕ := Nat.find hF
      have hk₀_mem : k₀ ∈ F_r := Nat.find_spec hF
      have hk₀_min : ∀ k ∈ F_r, k₀ ≤ k := fun k hk ↦ Nat.find_min' hF hk
      let B_r : Set ℝ := {u ∈ Set.Ioo (r.1 : ℝ) (r.1 + 1) |
        ¬ InjectiveAtOn γ (Set.Ioo (r.1 : ℝ) (r.1 + 1)) u}
      have hsub : F_r ⊆ insert k₀ ((seqT γ N) ⁻¹' B_r) := by
        intro k hk
        by_cases heq : k = k₀
        · exact Or.inl heq
        · refine Or.inr ?_
          have hlt : k₀ < k := (hk₀_min k hk).lt_of_ne (Ne.symm heq)
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hj_fl : Nat.floor (seqT γ N j) = r.1 := by
            have h1 := Nat.floor_mono (hT_strict.monotone (Nat.le_of_lt_succ hlt))
            have h2 := Nat.floor_mono (hT_strict (Nat.lt_succ_self j)).le
            rw [hk₀_mem] at h1; rw [hk] at h2; omega
          let s := seqS γ N j
          have hs_lo : (r.1 : ℝ) < s := by
            rw [← hj_fl]
            exact (Nat.floor_le (seqT_nonneg_and_le γ N j).1).trans_lt (hTS_lt j)
          have hs_hi : s < (r.1 : ℝ) + 1 :=
            (seqS_le_seqT_succ γ N j).trans_lt (hk ▸ Nat.lt_floor_add_one _)
          have hs_A : ∀ i : Fin N, r.1 < i.1 → γ s ∉ CMap i := fun i hri hmem ↦
            notMem_CMap_of_eq_seqS hA1 hA2 hri (hk ▸ Nat.lt_floor_add_one _) rfl hmem
          have hγs_ne_N : γ s ≠ γ (N : ℝ) := by
            intro heqN
            have hle : (N : ℝ) ≤ seqT γ N (j + 1) := by
              rw [seqT_succ]
              exact le_csSup ⟨N, fun _ h ↦ h.1.2⟩ ⟨⟨by positivity, le_rfl⟩, heqN.symm⟩
            exact (hT_lt (j + 1)).not_ge hle
          obtain ⟨δ, hδ, hδ_le, hδ_good⟩ :=
            exists_good_right_nhd hA1 hA2 hs_lo.le hs_hi hs_A hγs_ne_N
          have hs_not_inj : ¬ InjectiveAtOn γ (Set.Ioc (seqT γ N j) N) s := by
            intro hs_inj
            have h_inj_oo : ∀ u ∈ Set.Ioo s (s + δ),
                InjectiveAtOn γ (Set.Ioc (seqT γ N j) N) u := by
              intro u hu
              rw [injectiveAtOn_iff]
              intro v hv heq_uv
              have hu_ioc : u ∈ Set.Ioc (seqT γ N j) (N : ℝ) :=
                ⟨(hTS_lt j).trans hu.1, (hu.2.trans_le hδ_le).le.trans (by exact_mod_cast r.isLt)⟩
              obtain ⟨hu_A, hu_inj, hu_N⟩ := hδ_good u hu
              rcases lt_trichotomy v s with hvs | rfl | hsv
              · exact (((injectiveAtOn_iff _ _ _).mp
                    (injectiveAtOn_of_mem_Ioo_seqS γ N j ⟨hv.1, hvs⟩))
                  u hu_ioc heq_uv.symm).symm
              · exact (((injectiveAtOn_iff _ _ _).mp hs_inj) u hu_ioc heq_uv.symm).symm
              · exact eq_of_mem_Ioo_right_of_mem_A_not_B hA1 hA2 (r := r) (s := s) hs_lo.le hu.1
                  (hu.2.trans_le hδ_le) hu_A hu_inj hu_N hsv hv.2 heq_uv
            have hmemS : s + δ ∈ {τ ∈ Set.Icc (seqT γ N j) (N : ℝ) |
                ∀ u ∈ Set.Ioo (seqT γ N j) τ,
                  InjectiveAtOn γ (Set.Ioc (seqT γ N j) (N : ℝ)) u} := by
              refine ⟨⟨by linarith [hTS_lt j],
                hδ_le.trans (by exact_mod_cast r.isLt)⟩, fun u hu ↦ ?_⟩
              rcases lt_trichotomy u s with hus | rfl | hsu
              · exact injectiveAtOn_of_mem_Ioo_seqS γ N j ⟨hu.1, hus⟩
              · exact hs_inj
              · exact h_inj_oo u ⟨hsu, hu.2⟩
            have hle : s + δ ≤ seqS γ N j := by
              rw [seqS_def]; exact le_csSup ⟨N, fun _ h ↦ h.1.2⟩ hmemS
            linarith
          rw [injectiveAtOn_iff] at hs_not_inj
          push Not at hs_not_inj
          obtain ⟨v, hv, hv_eq, hvs_ne⟩ := hs_not_inj
          have hsv : s < v := lt_or_gt_of_ne hvs_ne |>.elim (fun hlt ↦ absurd
            (((injectiveAtOn_iff _ _ _).mp (injectiveAtOn_of_mem_Ioo_seqS γ N j ⟨hv.1, hlt⟩)) s
              ⟨hTS_lt j, seqS_le_N γ N j⟩ hv_eq.symm) hvs_ne.symm) id
          have hv_le : v ≤ seqT γ N (j + 1) := by
            rw [seqT_succ]
            exact le_csSup ⟨N, fun _ h ↦ h.1.2⟩
              ⟨⟨(seqT_nonneg_and_le γ N j).1.trans hv.1.le, hv.2⟩, hv_eq⟩
          refine ⟨⟨hs_lo.trans (hsv.trans_le hv_le), hk ▸ Nat.lt_floor_add_one _⟩, fun hinj ↦ ?_⟩
          have heq_st := ((injectiveAtOn_iff _ _ _).mp hinj) s ⟨hs_lo, hs_hi⟩
            (concatCurve_seqT_succ hA1 hA2 j).symm
          linarith [hsv.trans_le hv_le]
      exact ((exists_Ioo_subset_A_sdiff_B hA1 hA2 r).2.preimage hT_strict.injective.injOn).insert
        k₀ |>.subset hsub
    · rw [Set.not_nonempty_iff_eq_empty.mp hF]; exact Set.finite_empty
  have huniv : (Set.univ : Set ℕ).Finite := by
    have heq : (Set.univ : Set ℕ) = ⋃ r : Fin N, {k : ℕ | Nat.floor (seqT γ N k) = r.1} := by
      ext k; simp only [mem_univ, mem_iUnion, true_iff]
      exact ⟨⟨Nat.floor (seqT γ N k), (Nat.floor_lt (seqT_nonneg_and_le γ N k).1).mpr
        (hT_lt k)⟩, rfl⟩
    rw [heq]; exact Set.finite_iUnion hfl_fin
  exact Set.infinite_univ huniv

/-- Partial sum `∑ i ∈ Finset.range k, (seqS γ N i - seqT γ N i)` (`sec:curve`). -/
def excisedPartial (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (seqS γ N i - seqT γ N i)

/-- Total parameter length `T = ∑ i ∈ Finset.range (m + 1), (seqS γ N i - seqT γ N i)`. -/
def excisedLen (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N m : ℕ) : ℝ :=
  excisedPartial γ N (m + 1)

/-- Loop-excised curve `γ̂ : ℝ → ℝ²` (`\hat{\gamma}` in `sec:curve`). -/
def excisedCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, t => γ t
  | k + 1, t =>
      if t ≤ excisedPartial γ N (k + 1) then excisedCurve γ N k t
      else γ (t - excisedPartial γ N (k + 1) + seqT γ N (k + 1))

theorem excisedPartial_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    excisedPartial γ N 0 = 0 := by
  simp [excisedPartial]

theorem excisedPartial_succ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N k : ℕ) :
    excisedPartial γ N (k + 1) = excisedPartial γ N k + (seqS γ N k - seqT γ N k) :=
  Finset.sum_range_succ _ _

theorem excisedPartial_mono (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    Monotone (excisedPartial γ N) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [excisedPartial_succ]; linarith [seqT_le_seqS γ N k]

theorem excisedLen_pos {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    (hA3 : LocalInjectiveAtZero (concatCurve γMap N CMap) N) (m : ℕ) :
    0 < excisedLen (concatCurve γMap N CMap) N m := by
  obtain ⟨hN, _, _, _⟩ := (closedCurveCondition_iff _ _ _ _ _).mp hA2
  let γ := concatCurve γMap N CMap
  have h0 : 0 < seqS γ N 0 - seqT γ N 0 := by
    have hlt := seqT_lt_seqS_of_lt hA1 hA2 hA3 (j := 0) (by simpa using hN)
    linarith
  have h1 : excisedPartial γ N 1 = seqS γ N 0 - seqT γ N 0 := by simp [excisedPartial]
  exact h0.trans_le (h1 ▸ excisedPartial_mono γ N (Nat.succ_le_succ (Nat.zero_le m)))

private lemma seqT_mono_of_le (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) {j k : ℕ} (h : j ≤ k) :
    seqT γ N j ≤ seqT γ N k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
      exact (ih (Nat.le_add_right j d)).trans
        ((seqT_le_seqS γ N (j + d)).trans (seqS_le_seqT_succ γ N (j + d)))

private lemma excisedCurve_apply_of_mem_Icc
    {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap) :
    ∀ m k : ℕ, k ≤ m → ∀ t ∈ Set.Icc (excisedPartial (concatCurve γMap N CMap) N k)
      (excisedPartial (concatCurve γMap N CMap) N (k + 1)),
      excisedCurve (concatCurve γMap N CMap) N m t =
        concatCurve γMap N CMap (t - excisedPartial (concatCurve γMap N CMap) N k +
          seqT (concatCurve γMap N CMap) N k)
  | 0, k, hk, t, _ => by
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      simp [excisedCurve, excisedPartial_zero, seqT_zero]
  | m + 1, k, hk, t, ht => by
      let γ := concatCurve γMap N CMap
      by_cases hkm : k ≤ m
      · rw [excisedCurve]
        split_ifs with hle
        · exact excisedCurve_apply_of_mem_Icc hA1 hA2 m k hkm t ht
        · exact (hle (ht.2.trans (excisedPartial_mono γ N (Nat.succ_le_succ hkm)))).elim
      · obtain rfl : k = m + 1 := by omega
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · rw [excisedCurve]
          split_ifs with hle
          · rw [excisedCurve_apply_of_mem_Icc hA1 hA2 m m le_rfl (excisedPartial γ N (m + 1))
              ⟨excisedPartial_mono γ N (Nat.le_succ m), le_rfl⟩, excisedPartial_succ γ N m,
              show excisedPartial γ N m + (seqS γ N m - seqT γ N m) - excisedPartial γ N m +
                seqT γ N m = seqS γ N m by ring, sub_self, zero_add]
            exact (concatCurve_seqT_succ hA1 hA2 m).symm
          · exact (hle le_rfl).elim
        · rw [excisedCurve]
          split_ifs with hle
          · exact (hgt.not_ge hle).elim
          · rfl

private lemma excisedPartial_split {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {N m : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t < excisedLen γ N m) :
    ∃ k ≤ m, t ∈ Set.Ico (excisedPartial γ N k) (excisedPartial γ N (k + 1)) := by
  classical
  have hfind : ∃ k ≤ m, t < excisedPartial γ N (k + 1) := ⟨m, le_rfl, htT⟩
  let k := Nat.find hfind
  have hk := Nat.find_spec hfind
  refine ⟨k, hk.1, ?_, hk.2⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0, excisedPartial_zero]; exact ht0
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    by_contra hlt; push Not at hlt
    rw [hk', Nat.succ_eq_add_one] at hlt
    exact Nat.find_min hfind (by omega : k' < k) ⟨by omega, hlt⟩

/-- Excised curve starting at `γ 0` and returning to `γ 0` at `T` forms a Jordan curve
(`sec:curve`). -/
theorem isJordanCurve_excisedCurve {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2))}
    (hA1 : CurveClassCondition 𝒞 γMap) (hA2 : ClosedCurveCondition 𝒞 γMap C N CMap)
    (hA3 : LocalInjectiveAtZero (concatCurve γMap N CMap) N) {m : ℕ}
    (hm : seqS (concatCurve γMap N CMap) N m = (N : ℝ) ∨
      seqT (concatCurve γMap N CMap) N (m + 1) = (N : ℝ)) :
    let γ := concatCurve γMap N CMap
    let T := excisedLen γ N m
    let γHat := excisedCurve γ N m
    TauCeti.IsJordanCurve (γHat '' Set.Icc 0 T) ∧
      TauCeti.IsJordanCurve (euc2EquivComplex '' (γHat '' Set.Icc 0 T)) ∧
      γHat '' Set.Icc 0 T ⊆ C ∧ γ 0 ∈ γHat '' Set.Icc 0 T := by
  classical
  let γ := concatCurve γMap N CMap
  let T := excisedLen γ N m
  let γHat := excisedCurve γ N m
  have hT_pos : 0 < T := excisedLen_pos hA1 hA2 hA3 m
  have h0_le : ∀ k : ℕ, 0 ≤ excisedPartial γ N k := fun k ↦
    (excisedPartial_zero γ N).symm.trans_le (excisedPartial_mono γ N (Nat.zero_le k))
  have h0_eq : γHat 0 = γ 0 := by
    have h := excisedCurve_apply_of_mem_Icc hA1 hA2 m 0 (Nat.zero_le m) 0
      ⟨(excisedPartial_zero γ N).le, h0_le 1⟩
    simpa [excisedPartial_zero, seqT_zero] using h
  have hT_eq : γHat T = γ 0 := by
    have h := excisedCurve_apply_of_mem_Icc hA1 hA2 m m le_rfl T
      ⟨excisedPartial_mono γ N (Nat.le_succ m), le_rfl⟩
    dsimp only [γHat, T, excisedLen] at h ⊢
    rw [h, excisedPartial_succ γ N m, show excisedPartial γ N m + (seqS γ N m - seqT γ N m) -
      excisedPartial γ N m + seqT γ N m = seqS γ N m by ring]
    rcases hm with hSm | hTm
    · rw [hSm]; exact (concatCurve_zero_eq_end hA2).symm
    · rw [← concatCurve_seqT_succ hA1 hA2 m, hTm]; exact (concatCurve_zero_eq_end hA2).symm
  have hcont : ContinuousOn γHat (Set.Icc 0 T) := by
    have hind : ∀ k : ℕ, k ≤ m → ContinuousOn γHat (Set.Icc 0 (excisedPartial γ N (k + 1))) := by
      intro k hk
      induction k with
      | zero =>
          have h1 : ContinuousOn (fun t ↦ γ (t - excisedPartial γ N 0 + seqT γ N 0))
              (Set.Icc 0 (excisedPartial γ N 1)) :=
            (continuousOn_concatCurve hA1 hA2).comp
              ((continuous_id.sub continuous_const).add continuous_const).continuousOn
              fun t ht ↦ by
                simp only [excisedPartial_zero, seqT_zero, sub_zero, add_zero] at ht ⊢
                exact ⟨ht.1, ht.2.trans (by simpa [excisedPartial] using seqS_le_N γ N 0)⟩
          exact h1.congr fun t ht ↦ excisedCurve_apply_of_mem_Icc hA1 hA2 m 0 hk t
            ⟨(excisedPartial_zero γ N).symm.trans_le ht.1, ht.2⟩
      | succ k ih =>
          have h2 : ContinuousOn (fun t ↦ γ (t - excisedPartial γ N (k + 1) + seqT γ N (k + 1)))
              (Set.Icc (excisedPartial γ N (k + 1)) (excisedPartial γ N (k + 2))) :=
            (continuousOn_concatCurve hA1 hA2).comp
              ((continuous_id.sub continuous_const).add continuous_const).continuousOn
              fun t ht ↦ ⟨by linarith [ht.1, (seqT_nonneg_and_le γ N (k + 1)).1], by
                have hle := excisedPartial_succ γ N (k + 1)
                rw [hle] at ht; linarith [ht.2, seqS_le_N γ N (k + 1)]⟩
          have hu := (ih (Nat.le_of_succ_le hk)).union_of_isClosed
            (h2.congr fun t ht ↦ excisedCurve_apply_of_mem_Icc hA1 hA2 m (k + 1) hk t ht)
            isClosed_Icc isClosed_Icc
          rwa [Set.Icc_union_Icc_eq_Icc (h0_le (k + 1)) (excisedPartial_mono γ N (Nat.le_succ _))]
            at hu
    exact hind m le_rfl
  have hinj : Set.InjOn γHat (Set.Ico 0 T) := by
    intro t₁ ht₁ t₂ ht₂ heq
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · exact (this ht₂ ht₁ heq.symm (not_le.mp hle).le).symm
    obtain ⟨k₁, hk₁, ht₁_ico⟩ := excisedPartial_split ht₁.1 ht₁.2
    obtain ⟨k₂, hk₂, ht₂_ico⟩ := excisedPartial_split ht₂.1 ht₂.2
    have hk_le : k₁ ≤ k₂ := by
      by_contra hgt; push Not at hgt
      linarith [ht₁_ico.1, ht₂_ico.2, excisedPartial_mono γ N hgt]
    dsimp only [γHat] at heq
    rw [excisedCurve_apply_of_mem_Icc hA1 hA2 m k₁ hk₁ t₁ ⟨ht₁_ico.1, ht₁_ico.2.le⟩,
      excisedCurve_apply_of_mem_Icc hA1 hA2 m k₂ hk₂ t₂ ⟨ht₂_ico.1, ht₂_ico.2.le⟩] at heq
    let u₁ := t₁ - excisedPartial γ N k₁ + seqT γ N k₁
    let u₂ := t₂ - excisedPartial γ N k₂ + seqT γ N k₂
    change γ u₁ = γ u₂ at heq
    have hu₁_lo : seqT γ N k₁ ≤ u₁ := by dsimp only [u₁]; linarith [ht₁_ico.1]
    have hu₁_hi : u₁ < seqS γ N k₁ := by
      dsimp only [u₁]; rw [excisedPartial_succ] at ht₁_ico; linarith [ht₁_ico.2]
    have hu₂_lo : seqT γ N k₂ ≤ u₂ := by dsimp only [u₂]; linarith [ht₂_ico.1]
    have hu₂_hi : u₂ < seqS γ N k₂ := by
      dsimp only [u₂]; rw [excisedPartial_succ] at ht₂_ico; linarith [ht₂_ico.2]
    have hsucc : ∀ {a b : ℕ}, a < b → seqS γ N a ≤ seqT γ N b := fun hab ↦
      (seqS_le_seqT_succ γ N _).trans (seqT_mono_of_le γ N hab)
    have hu₁₂ : u₁ ≤ u₂ := by
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · dsimp only [u₁, u₂]; linarith
      · linarith [hsucc hlt]
    have hu_eq : u₁ = u₂ := by
      refine le_antisymm hu₁₂ ?_
      by_contra hlt; push Not at hlt
      rcases eq_or_lt_of_le hu₁_lo with hu₁_eq | hu₁_gt
      · cases k₁ with
        | zero =>
            obtain ⟨δ, hδ, hδ_inj⟩ := hA3
            rw [seqT_zero] at hu₁_eq
            have h0eq : u₂ = 0 := ((injectiveAtOn_iff _ _ _).mp (hδ_inj 0 ⟨le_rfl, hδ⟩)) u₂
              ⟨hu₁_eq ▸ hlt.le, hu₂_hi.trans_le (seqS_le_N γ N k₂)⟩ (hu₁_eq ▸ heq.symm)
            linarith
        | succ l =>
            have hle_sup : u₂ ≤ seqT γ N (l + 1) := by
              rw [seqT_succ]
              exact le_csSup ⟨N, fun _ h ↦ h.1.2⟩
                ⟨⟨(seqT_nonneg_and_le γ N (l + 1)).1.trans (hu₁_eq ▸ hlt.le),
                  hu₂_hi.le.trans (seqS_le_N γ N k₂)⟩,
                  heq.symm.trans (hu₁_eq ▸ concatCurve_seqT_succ hA1 hA2 l)⟩
            linarith
      · have h := ((injectiveAtOn_iff _ _ _).mp
            (injectiveAtOn_of_mem_Ioo_seqS γ N k₁ ⟨hu₁_gt, hu₁_hi⟩)) u₂
          ⟨hu₁_gt.trans hlt, hu₂_hi.le.trans (seqS_le_N γ N k₂)⟩ heq.symm
        linarith
    rcases eq_or_lt_of_le hk_le with rfl | hlt
    · dsimp only [u₁, u₂] at hu_eq; linarith
    · linarith [hsucc hlt]
  have hsub : γHat '' Set.Icc 0 T ⊆ C := by
    rw [← concatCurve_image_Icc hA1 hA2]
    rintro p ⟨t, ht, rfl⟩
    by_cases hteq : t = T
    · rw [hteq, hT_eq]; exact ⟨0, ⟨le_rfl, Nat.cast_nonneg N⟩, rfl⟩
    · obtain ⟨k, hk, ht_ico⟩ := excisedPartial_split ht.1 (ht.2.lt_of_ne hteq)
      dsimp only [γHat]
      rw [excisedCurve_apply_of_mem_Icc hA1 hA2 m k hk t ⟨ht_ico.1, ht_ico.2.le⟩]
      refine ⟨t - excisedPartial γ N k + seqT γ N k, ⟨by linarith [(seqT_nonneg_and_le γ N k).1,
        ht_ico.1], ?_⟩, rfl⟩
      have h2 := ht_ico.2; rw [excisedPartial_succ] at h2
      linarith [seqS_le_N γ N k]
  have hJC : TauCeti.IsJordanCurve (γHat '' Set.Icc 0 T) :=
    TauCeti.isJordanCurve_image_Icc hT_pos hcont (h0_eq.trans hT_eq.symm) hinj
  refine ⟨hJC, (TauCeti.isJordanCurve_image_homeomorph_iff euc2EquivComplex.toHomeomorph).mpr hJC,
    hsub, ⟨0, ⟨le_rfl, hT_pos.le⟩, h0_eq⟩⟩

end Papers.arxiv_2403_00358
