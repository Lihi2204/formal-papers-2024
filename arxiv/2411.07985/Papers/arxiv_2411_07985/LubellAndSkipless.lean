module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Galliano, Ross J. Kang, "Largest
   component in Boolean sublattices", arXiv:2411.07985, https://arxiv.org/abs/2411.07985.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07985.Defs

/-!
# Lubell Function, Skiplessness, and Partitioning

Formalization of Subsections 2.1 and 2.2 (up to the partitioning lemma) of Galliano and Kang,
*Largest component in Boolean sublattices* (`arXiv:2411.07985`).

## Main declarations

- `Papers.arxiv_2411_07985.lubell_eq_sum_inv_choose`,
  `Papers.arxiv_2411_07985.card_le_lubell_mul_choose_half`,
  `Papers.arxiv_2411_07985.la_le_lubellStar_mul_choose_half`,
  `Papers.arxiv_2411_07985.laMid_le_lubellStarMid_mul_choose_half`: Lubell identity and
  equivalence bounds for $\mathrm{La}(n, t)$ and $\mathrm{La}(n, t, k)$.
- `Papers.arxiv_2411_07985.exists_isSkipless_hasMaxComponentOrder_card_eq_la`,
  `Papers.arxiv_2411_07985.exists_isSkipless_hasMaxComponentOrder_card_eq_laMid`: existence of
  skipless optimal families.
- `Papers.arxiv_2411_07985.avgLubell_eq_sum_exactMeetingPerms`,
  `Papers.arxiv_2411_07985.lubell_le_avgLubell`: restricted average identities and bounds.
- `Papers.arxiv_2411_07985.exists_partition_avgLubell_lt`,
  `Papers.arxiv_2411_07985.not_partitioning_literal`,
  `Papers.arxiv_2411_07985.partitioning`,
  `Papers.arxiv_2411_07985.exists_component_avgLubell_ge_avgLubell`: counterexample to the
  unrestricted partition inequality, repaired partition lemma under disjoint `meetingPerms`, and
  connected-component corollary.

## Source correspondence

Corresponds to `condsperner.tex` (`arXiv:2411.07985`, 17 March 2025), Subsections 2.1–2.2
(lines 242–367): Lemma `\label{Lubell function}`, Lemma `\label{equivalence}`, equation
`(modified equiv)`, Lemma `\label{skipless}` and its $\mathrm{La}(n, t, k)$ analogue,
$\overline{\Lambda}$ formula and lower bound, and Lemma `\label{partitioning}`.

## Formalization notes

- Lemma `\label{partitioning}` (`condsperner.tex:357-367`) fails without pairwise disjointness of
  $S(\mathcal{F}_i)$ (`not_partitioning_literal`, witnessed at $n = 2, k = 2$,
  $\mathcal{F} = \{\{0\}, \{0, 1\}\}$). Requiring pairwise disjoint `meetingPerms (P i)` repairs it
  (`partitioning`, `exists_component_avgLubell_ge_avgLubell`).
- In `condsperner.tex:348,352`, the index upper bound in $\overline{\Lambda}(n, \mathcal{F})$ is
  written as $n$ instead of $n + 1$ (`avgLubell_eq_sum_exactMeetingPerms` vs.
  `not_avgLubell_eq_sum_Icc_n`).
- Lemma `\label{equivalence}` (`condsperner.tex:281-287`) assumes $n \ge 1$ and $1 \le t \le 2^n$,
  which are unnecessary (`la_le_lubellStar_mul_choose_half`).
-/

public section

namespace Papers.arxiv_2411_07985

open Finset

/-! ### 1. Lubell Identity and Equivalence Bounds -/

section LubellBounds

/-- For any family `ℱ` of subsets of `Fin n`, `lubell n ℱ` equals the sum over `F ∈ ℱ` of
`(n.choose F.card)⁻¹`. -/
theorem lubell_eq_sum_inv_choose (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    lubell n ℱ = ∑ F ∈ ℱ, ((n.choose F.card : ℝ)⁻¹) := by
  rw [lubell_def]
  have hsum : (∑ σ : Equiv.Perm (Fin n), (permMeetsCount ℱ σ : ℝ)) =
      ∑ F ∈ ℱ, (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ ↦ F ∈ Finset.permChain σ)).card : ℝ) := by
    have hnat : ∑ σ : Equiv.Perm (Fin n), permMeetsCount ℱ σ =
        ∑ F ∈ ℱ, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ ↦ F ∈ Finset.permChain σ)).card := by
      simp_rw [permMeetsCount_def, Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hmul : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ F ∈ Finset.permChain σ)).card : ℝ) * (n.choose F.card : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Finset.card_filter_mem_permChain_mul_choose F
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have hch : (n.choose F.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by simpa using F.card_le_univ)).ne'
  rw [← div_eq_mul_inv, div_eq_iff hfac, eq_comm]
  calc (n.choose F.card : ℝ)⁻¹ * (n.factorial : ℝ)
      = (n.choose F.card : ℝ)⁻¹ * ((((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ ↦ F ∈ Finset.permChain σ)).card : ℝ) * (n.choose F.card : ℝ)) := by rw [hmul]
    _ = (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ ↦ F ∈ Finset.permChain σ)).card : ℝ) := by
        rw [mul_left_comm, inv_mul_cancel₀ hch, mul_one]

/-- Every family `ℱ` of subsets of `Fin n` satisfies `|ℱ| ≤ lubell n ℱ * choose n (n / 2)`. -/
theorem card_le_lubell_mul_choose_half (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    (ℱ.card : ℝ) ≤ lubell n ℱ * (n.choose (n / 2) : ℝ) := by
  rw [lubell_eq_sum_inv_choose, Finset.sum_mul]
  calc (ℱ.card : ℝ) = ∑ _F ∈ ℱ, (1 : ℝ) := by simp
    _ ≤ ∑ F ∈ ℱ, (n.choose F.card : ℝ)⁻¹ * (n.choose (n / 2) : ℝ) := by
      refine Finset.sum_le_sum fun F _ ↦ ?_
      have hpos : (0 : ℝ) < (n.choose F.card : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by simpa using F.card_le_univ))
      rw [inv_mul_eq_div, one_le_div hpos]
      exact_mod_cast Nat.choose_le_middle F.card n

/-- For all `n` and `t`, `la n t ≤ lubellStar n t * choose n (n / 2)`. -/
theorem la_le_lubellStar_mul_choose_half (n t : ℕ) :
    (la n t : ℝ) ≤ lubellStar n t * (n.choose (n / 2) : ℝ) := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_hasMaxComponentOrder_card_eq_la n t
  rw [← hcard]
  exact (card_le_lubell_mul_choose_half n ℱ).trans
    (mul_le_mul_of_nonneg_right (lubell_le_lubellStar hℱ) (Nat.cast_nonneg _))

/-- For all `n`, `t`, and `k`, `laMid n t k ≤ lubellStarMid n t k * choose n (n / 2)`. -/
theorem laMid_le_lubellStarMid_mul_choose_half (n t k : ℕ) :
    (laMid n t k : ℝ) ≤ lubellStarMid n t k * (n.choose (n / 2) : ℝ) := by
  obtain ⟨ℱ, hℱ, hmid, hcard⟩ := exists_hasMaxComponentOrder_card_eq_laMid n t k
  rw [← hcard]
  exact (card_le_lubell_mul_choose_half n ℱ).trans
    (mul_le_mul_of_nonneg_right (lubell_le_lubellStarMid hℱ hmid) (Nat.cast_nonneg _))

end LubellBounds

/-! ### 2. Optimal Skipless Families -/

section SkiplessOptimal

private noncomputable def skipCount {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℕ :=
  let _ := Classical.decPred (IsSkipOf ℱ)
  (Finset.univ.filter (IsSkipOf ℱ)).card

private lemma walk_mem_and_reachable {n : ℕ} {ℱ ℱ'' M : Finset (Finset (Fin n))}
    (hM_sub : ∀ {W : Finset (Fin n)}, W ∈ ℱ'' → W ∉ M → W ∈ ℱ)
    (hM_adj : ∀ {u v : ↥ℱ''}, (compGraph ℱ'').Adj u v → (u.1 ∈ M ↔ v.1 ∈ M))
    {u v : ↥ℱ''} (p : (compGraph ℱ'').Walk u v) :
    (u.1 ∈ M ↔ v.1 ∈ M) ∧
      ∀ (hu : u.1 ∉ M) (hv : v.1 ∉ M),
        (compGraph ℱ).Reachable ⟨u.1, hM_sub u.2 hu⟩ ⟨v.1, hM_sub v.2 hv⟩ := by
  induction p with
  | nil => exact ⟨Iff.rfl, fun _ _ ↦ SimpleGraph.Reachable.refl _⟩
  | @cons a b c hadj _ ih =>
    refine ⟨(hM_adj hadj).trans ih.1, fun ha hc ↦ ?_⟩
    have hb : b.1 ∉ M := fun hbm ↦ ha ((hM_adj hadj).mpr hbm)
    have hcomp := compGraph_adj_iff.mp hadj
    have hadj' : (compGraph ℱ).Adj ⟨a.1, hM_sub a.2 ha⟩ ⟨b.1, hM_sub b.2 hb⟩ :=
      compGraph_adj_iff.mpr ⟨fun heq ↦ hcomp.1 (Subtype.ext (Subtype.mk.inj heq)), hcomp.2⟩
    exact hadj'.reachable.trans (ih.2 hb hc)

private lemma skipless_step {n t' : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : hasMaxComponentOrder ℱ (t' + 1)) {Y : Finset (Fin n)} (hY : IsSkipOf ℱ Y) :
    ∃ ℱ'' : Finset (Finset (Fin n)),
      ℱ''.card = ℱ.card ∧ hasMaxComponentOrder ℱ'' (t' + 1) ∧
      skipCount ℱ'' < skipCount ℱ ∧
      ∀ m₁ m₂ : ℕ, (∀ F ∈ ℱ, m₁ ≤ F.card ∧ F.card ≤ m₂) →
        ∀ F ∈ ℱ'', m₁ ≤ F.card ∧ F.card ≤ m₂ := by
  classical
  obtain ⟨hYn, X, hX, Z, hZ, hXY, hYZ⟩ := isSkipOf_iff.mp hY
  let C : (compGraph ℱ).ConnectedComponent := (compGraph ℱ).connectedComponentMk ⟨X, hX⟩
  obtain ⟨Xmax, hXmax_mem, hXmax_max⟩ :=
    (compFinset ℱ C).exists_max_image Finset.card (compFinset_nonempty ℱ C)
  have hXmax_ℱ : Xmax ∈ ℱ := compFinset_subset ℱ C hXmax_mem
  have hXmax_C : (compGraph ℱ).connectedComponentMk ⟨Xmax, hXmax_ℱ⟩ = C :=
    (mem_compFinset_iff.mp hXmax_mem).2
  have hXmax_top : ∀ W ∈ ℱ, Xmax ⊆ W → W = Xmax := fun W hW hsub ↦ by
    by_contra hne
    have hadj : (compGraph ℱ).Adj ⟨Xmax, hXmax_ℱ⟩ ⟨W, hW⟩ :=
      compGraph_adj_iff.mpr ⟨fun h ↦ hne (Subtype.mk.inj h).symm, Or.inl hsub⟩
    have hWC : W ∈ compFinset ℱ C := mem_compFinset_iff.mpr
      ⟨hW, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hXmax_C⟩
    exact hne (eq_of_subset_of_card_le hsub (hXmax_max W hWC)).symm
  have hnot_Xmax_Y : ¬ Xmax ⊆ Y := fun hsub ↦ by
    have hXZ := hXmax_top Z hZ (hsub.trans hYZ)
    exact hYn (Finset.Subset.antisymm hYZ (by rw [hXZ]; exact hsub) ▸ hZ)
  let ℱ' : Finset (Finset (Fin n)) := insert Y ℱ
  let ℱ'' : Finset (Finset (Fin n)) := ℱ'.erase Xmax
  have hXmax_ℱ' : Xmax ∈ ℱ' := Finset.mem_insert_of_mem hXmax_ℱ
  have hcard : ℱ''.card = ℱ.card := by
    rw [Finset.card_erase_of_mem hXmax_ℱ', Finset.card_insert_of_notMem hYn, Nat.add_sub_cancel]
  have hY_ℱ'' : Y ∈ ℱ'' :=
    Finset.mem_erase.mpr ⟨fun heq ↦ hYn (heq ▸ hXmax_ℱ), Finset.mem_insert_self Y ℱ⟩
  have hℱ''_sub : ℱ'' ⊆ ℱ' := Finset.erase_subset _ _
  have hskips : skipCount ℱ'' < skipCount ℱ := by
    dsimp [skipCount]
    convert Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro W hW
      obtain ⟨hWn, A, hA, B, hB, hAW, hWB⟩ := isSkipOf_iff.mp (Finset.mem_filter.mp hW).2
      have hWXmax : W ≠ Xmax := fun heq ↦ by
        subst heq
        rcases Finset.mem_insert.mp (hℱ''_sub hB) with rfl | hBℱ
        · exact hnot_Xmax_Y hWB
        · exact (Finset.mem_erase.mp hB).1 (hXmax_top B hBℱ hWB)
      have hWnℱ : W ∉ ℱ := fun hWℱ ↦
        hWn (Finset.mem_erase.mpr ⟨hWXmax, Finset.mem_insert_of_mem hWℱ⟩)
      have hA' : ∃ A₀ ∈ ℱ, A₀ ⊆ W := by
        rcases Finset.mem_insert.mp (hℱ''_sub hA) with rfl | hAℱ
        · exact ⟨X, hX, hXY.trans hAW⟩
        · exact ⟨A, hAℱ, hAW⟩
      have hB' : ∃ B₀ ∈ ℱ, W ⊆ B₀ := by
        rcases Finset.mem_insert.mp (hℱ''_sub hB) with rfl | hBℱ
        · exact ⟨Z, hZ, hWB.trans hYZ⟩
        · exact ⟨B, hBℱ, hWB⟩
      obtain ⟨A₀, hA₀, hA₀W⟩ := hA'
      obtain ⟨B₀, hB₀, hWB₀⟩ := hB'
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ W, isSkipOf_iff.mpr ⟨hWnℱ, A₀, hA₀, B₀, hB₀, hA₀W, hWB₀⟩⟩
    · intro heq
      have hmem : Y ∈ Finset.univ.filter (IsSkipOf ℱ) := by
        convert Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact (isSkipOf_iff.mp hmem.2).1 hY_ℱ''
  have hcomp : hasMaxComponentOrder ℱ'' (t' + 1) := by
    let M : Finset (Finset (Fin n)) := insert Y ((compFinset ℱ C).erase Xmax)
    have hZ_C : Z ∈ compFinset ℱ C := by
      by_cases hXZeq : X = Z
      · subst hXZeq; exact mem_compFinset_iff.mpr ⟨hZ, rfl⟩
      · have hadj : (compGraph ℱ).Adj ⟨X, hX⟩ ⟨Z, hZ⟩ :=
          compGraph_adj_iff.mpr ⟨fun h ↦ hXZeq (Subtype.mk.inj h), Or.inl (hXY.trans hYZ)⟩
        exact mem_compFinset_iff.mpr
          ⟨hZ, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm⟩
    have hY_comp : ∀ U ∈ ℱ, (U ⊆ Y ∨ Y ⊆ U) → U ∈ compFinset ℱ C := fun U hU hUY ↦ by
      rcases hUY with hUY | hYU
      · by_cases heq : U = Z
        · exact heq ▸ hZ_C
        · have hadj : (compGraph ℱ).Adj ⟨U, hU⟩ ⟨Z, hZ⟩ :=
            compGraph_adj_iff.mpr ⟨fun h ↦ heq (Subtype.mk.inj h), Or.inl (hUY.trans hYZ)⟩
          exact mem_compFinset_iff.mpr ⟨hU,
            (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans
              (mem_compFinset_iff.mp hZ_C).2⟩
      · by_cases heq : U = X
        · exact heq ▸ mem_compFinset_iff.mpr ⟨hX, rfl⟩
        · have hadj : (compGraph ℱ).Adj ⟨U, hU⟩ ⟨X, hX⟩ :=
            compGraph_adj_iff.mpr ⟨fun h ↦ heq (Subtype.mk.inj h), Or.inr (hXY.trans hYU)⟩
          exact mem_compFinset_iff.mpr ⟨hU, SimpleGraph.ConnectedComponent.sound hadj.reachable⟩
    have hM_sub : ∀ {W : Finset (Fin n)}, W ∈ ℱ'' → W ∉ M → W ∈ ℱ := fun {W} hW hWnM ↦ by
      rcases Finset.mem_insert.mp (hℱ''_sub hW) with hWY | hWℱ
      · exact absurd (hWY ▸ Finset.mem_insert_self Y _) hWnM
      · exact hWℱ
    have hM_adj : ∀ {u v : ↥ℱ''}, (compGraph ℱ'').Adj u v → (u.1 ∈ M ↔ v.1 ∈ M) := by
      have hdir : ∀ {u v : ↥ℱ''}, (compGraph ℱ'').Adj u v → u.1 ∈ M → v.1 ∈ M := by
        intro u v hadj huM
        by_contra hvM
        have hvℱ : v.1 ∈ ℱ := hM_sub v.2 hvM
        have hv_nC : v.1 ∉ compFinset ℱ C := fun hvC ↦ hvM
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp v.2).1, hvC⟩))
        have hcomp_uv := compGraph_adj_iff.mp hadj
        rcases Finset.mem_insert.mp huM with huY | huC
        · rw [huY] at hcomp_uv
          exact hv_nC (hY_comp v.1 hvℱ (by tauto))
        · have huC' : u.1 ∈ compFinset ℱ C := (Finset.mem_erase.mp huC).2
          have huℱ : u.1 ∈ ℱ := compFinset_subset ℱ C huC'
          have hadj_ℱ : (compGraph ℱ).Adj ⟨u.1, huℱ⟩ ⟨v.1, hvℱ⟩ :=
            compGraph_adj_iff.mpr
              ⟨fun heq ↦ hcomp_uv.1 (Subtype.ext (Subtype.mk.inj heq)), hcomp_uv.2⟩
          exact hv_nC (mem_compFinset_iff.mpr ⟨hvℱ,
            (SimpleGraph.ConnectedComponent.sound hadj_ℱ.reachable).symm.trans
              (mem_compFinset_iff.mp huC').2⟩)
      intro u v hadj
      exact ⟨hdir hadj, hdir hadj.symm⟩
    have hM_card : M.card ≤ t' + 1 := by
      have hC_le : (compFinset ℱ C).card ≤ t' + 1 :=
        (hasMaxComponentOrder_iff_card_compFinset.mp hℱ) C
      calc M.card ≤ ((compFinset ℱ C).erase Xmax).card + 1 := Finset.card_insert_le _ _
        _ = ((compFinset ℱ C).card - 1) + 1 := by rw [Finset.card_erase_of_mem hXmax_mem]
        _ ≤ t' + 1 := Nat.add_le_add_right (Nat.sub_le_sub_right hC_le 1) 1
    rw [hasMaxComponentOrder_iff_card_compFinset]
    intro C''
    obtain ⟨u₀, hu₀⟩ := C''.exists_rep
    by_cases hu₀M : u₀.1 ∈ M
    · refine (Finset.card_le_card fun W hW ↦ ?_).trans hM_card
      obtain ⟨_, hWC''⟩ := mem_compFinset_iff.mp hW
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hu₀.trans hWC''.symm)
      exact (walk_mem_and_reachable hM_sub hM_adj p).1.mp hu₀M
    · have hu₀ℱ : u₀.1 ∈ ℱ := hM_sub u₀.2 hu₀M
      let C₀ := (compGraph ℱ).connectedComponentMk ⟨u₀.1, hu₀ℱ⟩
      refine (Finset.card_le_card fun W hW ↦ ?_).trans
        ((hasMaxComponentOrder_iff_card_compFinset.mp hℱ) C₀)
      obtain ⟨hW_mem, hWC''⟩ := mem_compFinset_iff.mp hW
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hu₀.trans hWC''.symm)
      have hp := walk_mem_and_reachable hM_sub hM_adj p
      have hWnM : W ∉ M := fun hWM ↦ hu₀M (hp.1.mpr hWM)
      exact mem_compFinset_iff.mpr
        ⟨hM_sub hW_mem hWnM, (SimpleGraph.ConnectedComponent.sound (hp.2 hu₀M hWnM)).symm⟩
  refine ⟨ℱ'', hcard, hcomp, hskips, fun m₁ m₂ hmid F hF ↦ ?_⟩
  rcases Finset.mem_insert.mp (hℱ''_sub hF) with rfl | hFℱ
  · exact ⟨(hmid X hX).1.trans (Finset.card_le_card hXY),
      (Finset.card_le_card hYZ).trans (hmid Z hZ).2⟩
  · exact hmid F hFℱ

/-- For any `n` and `t ≥ 1`, there exists a skipless optimal family of cardinality `la n t` whose
connected components in `compGraph` all have order at most `t`. -/
theorem exists_isSkipless_hasMaxComponentOrder_card_eq_la {n t : ℕ} (ht : 1 ≤ t) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsSkipless ℱ ∧ hasMaxComponentOrder ℱ t ∧ ℱ.card = la n t := by
  classical
  cases t with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
  | succ t' =>
    let cands : Finset (Finset (Finset (Fin n))) :=
      Finset.univ.filter fun ℱ ↦ hasMaxComponentOrder ℱ (t' + 1) ∧ ℱ.card = la n (t' + 1)
    have hcands : cands.Nonempty := by
      obtain ⟨ℱ₀, hℱ₀, hcard₀⟩ := exists_hasMaxComponentOrder_card_eq_la n (t' + 1)
      exact ⟨ℱ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℱ₀, hcard₀⟩⟩
    obtain ⟨ℱ, hℱ_mem, hℱ_min⟩ := cands.exists_min_image skipCount hcands
    obtain ⟨hℱ_comp, hℱ_card⟩ := (Finset.mem_filter.mp hℱ_mem).2
    refine ⟨ℱ, ?_, hℱ_comp, hℱ_card⟩
    rw [isSkipless_iff_not_exists_isSkipOf]
    rintro ⟨Y, hY⟩
    obtain ⟨ℱ'', hcard'', hcomp'', hskips'', _⟩ := skipless_step hℱ_comp hY
    exact absurd hskips'' (Nat.not_lt.mpr (hℱ_min ℱ''
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp'', hcard''.trans hℱ_card⟩)))

/-- For any `n`, `k`, and `t ≥ 1`, there exists a skipless optimal layer-restricted family of
cardinality `laMid n t k` with component orders at most `t` and set sizes in `[k, n - k]`. -/
theorem exists_isSkipless_hasMaxComponentOrder_card_eq_laMid {n t k : ℕ} (ht : 1 ≤ t) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsSkipless ℱ ∧ hasMaxComponentOrder ℱ t ∧
        (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) ∧ ℱ.card = laMid n t k := by
  classical
  cases t with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
  | succ t' =>
    let cands : Finset (Finset (Finset (Fin n))) :=
      Finset.univ.filter fun ℱ ↦
        hasMaxComponentOrder ℱ (t' + 1) ∧
          (∀ F ∈ ℱ, k ≤ F.card ∧ F.card ≤ n - k) ∧ ℱ.card = laMid n (t' + 1) k
    have hcands : cands.Nonempty := by
      obtain ⟨ℱ₀, hℱ₀, hmid₀, hcard₀⟩ := exists_hasMaxComponentOrder_card_eq_laMid n (t' + 1) k
      exact ⟨ℱ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℱ₀, hmid₀, hcard₀⟩⟩
    obtain ⟨ℱ, hℱ_mem, hℱ_min⟩ := cands.exists_min_image skipCount hcands
    obtain ⟨hℱ_comp, hℱ_mid, hℱ_card⟩ := (Finset.mem_filter.mp hℱ_mem).2
    refine ⟨ℱ, ?_, hℱ_comp, hℱ_mid, hℱ_card⟩
    rw [isSkipless_iff_not_exists_isSkipOf]
    rintro ⟨Y, hY⟩
    obtain ⟨ℱ'', hcard'', hcomp'', hskips'', hmid''⟩ := skipless_step hℱ_comp hY
    exact absurd hskips'' (Nat.not_lt.mpr (hℱ_min ℱ'' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hcomp'', hmid'' k (n - k) hℱ_mid, hcard''.trans hℱ_card⟩)))

end SkiplessOptimal

/-! ### 3. Restricted Average, Partition Counterexample, and Repaired Partition Lemma -/

section Partitioning

/-- Expresses `avgLubell n ℱ` via the exact-meeting-count partition `exactMeetingPerms ℱ i` over
`i ∈ Finset.Icc 1 (n + 1)`. -/
theorem avgLubell_eq_sum_exactMeetingPerms (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    avgLubell n ℱ =
      (∑ i ∈ Finset.Icc 1 (n + 1), (i : ℝ) * ((exactMeetingPerms ℱ i).card : ℝ)) /
        ((meetingPerms ℱ).card : ℝ) := by
  rw [avgLubell_def]
  congr 1
  have hnat : ∑ σ ∈ meetingPerms ℱ, permMeetsCount ℱ σ =
      ∑ i ∈ Finset.Icc 1 (n + 1), i * (exactMeetingPerms ℱ i).card := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := meetingPerms ℱ)
      (t := Finset.Icc 1 (n + 1)) (f := permMeetsCount ℱ) (g := permMeetsCount ℱ)
      (fun σ hσ ↦ by
        rw [meetingPerms_def, Finset.mem_filter] at hσ
        exact Finset.mem_Icc.mpr ⟨hσ.2, permMeetsCount_le_succ ℱ σ⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfilt : (meetingPerms ℱ).filter (fun σ ↦ permMeetsCount ℱ σ = i) =
        exactMeetingPerms ℱ i := by
      ext σ
      simp only [Finset.mem_filter, meetingPerms_def, exactMeetingPerms_def, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_Icc.mp hi).1, h⟩⟩
    rw [hfilt]
    calc ∑ σ ∈ exactMeetingPerms ℱ i, permMeetsCount ℱ σ
        = ∑ _σ ∈ exactMeetingPerms ℱ i, i :=
          Finset.sum_congr rfl fun σ hσ ↦ mem_exactMeetingPerms_iff.mp hσ
      _ = i * (exactMeetingPerms ℱ i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast hnat

/-- Counterexample showing that summing `avgLubell` only up to `n` instead of `n + 1` fails in
general: for `n = 1` and `ℱ = {∅, {0}}`, the unique permutation meets `ℱ` twice (`2 > 1`). -/
theorem not_avgLubell_eq_sum_Icc_n :
    ¬ ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))), 1 ≤ n → ℱ.Nonempty →
      avgLubell n ℱ =
        (∑ i ∈ Finset.Icc 1 n, (i : ℝ) * ((exactMeetingPerms ℱ i).card : ℝ)) /
          ((meetingPerms ℱ).card : ℝ) := by
  intro h
  let ℱ : Finset (Finset (Fin 1)) := {∅, Finset.univ}
  have heq := h 1 ℱ le_rfl ⟨∅, Finset.mem_insert_self _ _⟩
  have h1 : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ ↦ Subsingleton.elim σ 1
  have hcnt : permMeetsCount ℱ (1 : Equiv.Perm (Fin 1)) = 2 := by
    rw [permMeetsCount_def]
    have hfilt : ℱ.filter (· ∈ Finset.permChain (1 : Equiv.Perm (Fin 1))) = ℱ := by
      rw [Finset.filter_eq_self]
      intro A hA
      rw [Finset.mem_permChain_iff]
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · simp [Finset.permChainSet_def]
      · rw [Finset.mem_singleton.mp hA']
        ext x; simp [Finset.permChainSet_def, Fin.eq_zero x]
    rw [hfilt, Finset.card_pair]
    intro hemp
    exact Finset.notMem_empty (0 : Fin 1) (hemp ▸ Finset.mem_univ (0 : Fin 1))
  have hmeet : meetingPerms ℱ = {1} := by
    ext σ; rw [meetingPerms_def, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun _ ↦ h1 σ, fun hσ ↦ ⟨Finset.mem_univ _, hσ ▸ hcnt ▸ by decide⟩⟩
  have hexact : exactMeetingPerms ℱ 1 = ∅ := by
    ext σ
    simp only [mem_exactMeetingPerms_iff, Finset.notMem_empty, iff_false]
    rw [h1 σ, hcnt]; decide
  rw [avgLubell_def, hmeet, Finset.sum_singleton, hcnt, Finset.card_singleton,
    Finset.Icc_self, Finset.sum_singleton, hexact, Finset.card_empty] at heq
  norm_num at heq

/-- For every family `ℱ` of subsets of `Fin n`, `lubell n ℱ ≤ avgLubell n ℱ`. -/
theorem lubell_le_avgLubell (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    lubell n ℱ ≤ avgLubell n ℱ := by
  by_cases hne : (meetingPerms ℱ).Nonempty
  · have hsum : (∑ σ : Equiv.Perm (Fin n), (permMeetsCount ℱ σ : ℝ)) =
        ∑ σ ∈ meetingPerms ℱ, (permMeetsCount ℱ σ : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
      rw [meetingPerms_def, Finset.mem_filter] at hσ
      push Not at hσ
      simp [Nat.lt_one_iff.mp (hσ (Finset.mem_univ σ))]
    rw [lubell_def, avgLubell_def, hsum]
    refine div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Nat.cast_pos.mpr hne.card_pos) ?_
    have hcard : (meetingPerms ℱ).card ≤ n.factorial := by
      calc (meetingPerms ℱ).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
            Finset.card_le_univ _
        _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ σ : Equiv.Perm (Fin n), permMeetsCount ℱ σ = 0 := fun σ ↦ by
      have hσ : σ ∉ meetingPerms ℱ := hne ▸ Finset.notMem_empty σ
      rw [meetingPerms_def, Finset.mem_filter] at hσ
      push Not at hσ
      exact Nat.lt_one_iff.mp (hσ (Finset.mem_univ σ))
    rw [lubell_def, avgLubell_def, hne, Finset.card_empty, Finset.sum_empty]
    simp [hzero]

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  rcases Nat.eq_zero_or_pos (σ 0).val with h0 | h0
  · have h0' : σ 0 = 0 := Fin.ext h0
    have h1' : σ 1 = 1 := by
      have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      omega
    exact Or.inl (Equiv.ext fun i ↦ by fin_cases i <;> simp [h0', h1'])
  · have h0' : σ 0 = 1 := Fin.ext (by have := (σ 0).isLt; omega)
    have h1' : σ 1 = 0 := by
      have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      omega
    exact Or.inr (Equiv.ext fun i ↦ by fin_cases i <;> simp [h0', h1'])

private lemma mem_permChain_fin2_singleton0 (σ : Equiv.Perm (Fin 2)) :
    ({0} : Finset (Fin 2)) ∈ Finset.permChain σ ↔ σ = 1 := by
  rw [Finset.mem_permChain_iff, Finset.card_singleton]
  rcases perm_fin2_cases σ with rfl | rfl
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    ext x; fin_cases x <;> simp [Finset.permChainSet_def]
  · constructor
    · intro heq
      have h0 : (0 : Fin 2) ∈ Finset.permChainSet (Equiv.swap 0 1) 1 :=
        heq ▸ Finset.mem_singleton_self 0
      rw [Finset.mem_permChainSet_iff] at h0
      simp at h0
    · intro h
      have h0 := congrArg (fun π : Equiv.Perm (Fin 2) ↦ π 0) h
      simp at h0

private lemma mem_permChain_fin2_univ (σ : Equiv.Perm (Fin 2)) :
    ({0, 1} : Finset (Fin 2)) ∈ Finset.permChain σ := by
  rw [Finset.mem_permChain_iff]
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [hcard]
  exact Finset.eq_of_subset_of_card_le (fun x _ ↦ by fin_cases x <;> simp)
    (by rw [Finset.card_permChainSet σ le_rfl, hcard])

/-- Explicit counterexample witnessing `not_partitioning_literal`: for `n = 2`,
`ℱ = {{0}, {0, 1}}`, and `P = ![{{0}}, {{0, 1}}]`, all partition hypotheses hold while
`avgLubell 2 (P i) = 1 < 3 / 2 = avgLubell 2 ℱ` for every `i : Fin 2`. -/
theorem exists_partition_avgLubell_lt :
    ∃ (ℱ : Finset (Finset (Fin 2))) (P : Fin 2 → Finset (Finset (Fin 2))),
      ℱ.Nonempty ∧ (∀ i, (P i).Nonempty) ∧
        (Set.univ : Set (Fin 2)).PairwiseDisjoint P ∧
        Finset.univ.biUnion P = ℱ ∧
        ∀ i, avgLubell 2 (P i) < avgLubell 2 ℱ := by
  let A : Finset (Fin 2) := {0}
  let B : Finset (Fin 2) := {0, 1}
  let ℱ : Finset (Finset (Fin 2)) := {A, B}
  let P : Fin 2 → Finset (Finset (Fin 2)) := fun i ↦ if i = 0 then {A} else {B}
  have hAB : A ≠ B := by decide
  have hne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h ↦ by
    have h0 := congrArg (fun π : Equiv.Perm (Fin 2) ↦ π 0) h
    simp at h0
  have hmeet_P0 : meetingPerms (P 0) = {1} := by
    ext σ; rw [mem_meetingPerms_iff, Finset.mem_singleton]
    simp only [P, ↓reduceIte, Finset.mem_singleton, exists_eq_left]
    exact mem_permChain_fin2_singleton0 σ
  have hmeet_P1 : meetingPerms (P 1) = Finset.univ := by
    ext σ; rw [mem_meetingPerms_iff]
    simp only [P, Fin.isValue, one_ne_zero, ↓reduceIte, Finset.mem_singleton, exists_eq_left,
      Finset.mem_univ, iff_true]
    exact mem_permChain_fin2_univ σ
  have hmeet_ℱ : meetingPerms ℱ = Finset.univ := by
    ext σ; rw [mem_meetingPerms_iff]
    exact ⟨fun _ ↦ Finset.mem_univ σ, fun _ ↦
      ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self B), mem_permChain_fin2_univ σ⟩⟩
  have hcnt_P0 : permMeetsCount (P 0) 1 = 1 := by
    change permMeetsCount {A} 1 = 1
    rw [permMeetsCount_singleton, ite_eq_left_iff]
    exact fun h ↦ absurd ((mem_permChain_fin2_singleton0 1).mpr rfl) h
  have hcnt_P1 : ∀ σ : Equiv.Perm (Fin 2), permMeetsCount (P 1) σ = 1 := fun σ ↦ by
    change permMeetsCount {B} σ = 1
    rw [permMeetsCount_singleton, ite_eq_left_iff]
    exact fun h ↦ absurd (mem_permChain_fin2_univ σ) h
  have hcnt_ℱ_1 : permMeetsCount ℱ 1 = 2 := by
    rw [permMeetsCount_def, Finset.filter_eq_self.mpr fun X hX ↦ by
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact (mem_permChain_fin2_singleton0 1).mpr rfl
      · rw [Finset.mem_singleton.mp hX']; exact mem_permChain_fin2_univ 1, Finset.card_pair hAB]
  have hcnt_ℱ_swap : permMeetsCount ℱ (Equiv.swap 0 1) = 1 := by
    rw [permMeetsCount_def]
    have hfilt : ℱ.filter (· ∈ Finset.permChain (Equiv.swap 0 1)) = {B} := by
      ext X; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hX, hch⟩ ↦ by
        rcases Finset.mem_insert.mp hX with rfl | hX'
        · exact absurd ((mem_permChain_fin2_singleton0 _).mp hch) hne_swap.symm
        · exact Finset.mem_singleton.mp hX',
        fun hX ↦ ⟨hX ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B),
          hX ▸ mem_permChain_fin2_univ _⟩⟩
    rw [hfilt, Finset.card_singleton]
  have huniv_perm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact perm_fin2_cases σ
  have havg_P0 : avgLubell 2 (P 0) = 1 := by
    rw [avgLubell_def, hmeet_P0, Finset.sum_singleton, hcnt_P0, Finset.card_singleton]; norm_num
  have havg_P1 : avgLubell 2 (P 1) = 1 := by
    rw [avgLubell_def, hmeet_P1, huniv_perm, Finset.sum_pair hne_swap, hcnt_P1 1,
      hcnt_P1 (Equiv.swap 0 1), Finset.card_pair hne_swap]; norm_num
  have havg_ℱ : avgLubell 2 ℱ = 3 / 2 := by
    rw [avgLubell_def, hmeet_ℱ, huniv_perm, Finset.sum_pair hne_swap, hcnt_ℱ_1, hcnt_ℱ_swap,
      Finset.card_pair hne_swap]; norm_num
  refine ⟨ℱ, P, ⟨A, Finset.mem_insert_self _ _⟩, fun i ↦ by fin_cases i <;> simp [P], ?_, ?_, ?_⟩
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [Function.onFun, P] using Finset.disjoint_singleton.mpr hAB
    · simpa [Function.onFun, P] using Finset.disjoint_singleton.mpr (fun h ↦ hAB h.symm)
    · exact absurd rfl hij
  · ext X
    simp [P, ℱ, Fin.exists_fin_two]
  · exact Fin.forall_fin_two.mpr ⟨by rw [havg_P0, havg_ℱ]; norm_num,
      by rw [havg_P1, havg_ℱ]; norm_num⟩

/-- Disproof of the literal partition inequality without disjointness of `meetingPerms`:
retaining all standing hypotheses `1 ≤ n`, `1 ≤ k`, `ℱ.Nonempty`, `∀ i, (P i).Nonempty`,
pairwise disjointness of `P`, and `biUnion P = ℱ`, the conclusion
`avgLubell n ℱ ≤ avgLubell n (P i)` can fail for every `i`. -/
theorem not_partitioning_literal :
    ¬ ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (ℱ : Finset (Finset (Fin n))) (P : Fin k → Finset (Finset (Fin n))),
        ℱ.Nonempty → (∀ i, (P i).Nonempty) →
        (Set.univ : Set (Fin k)).PairwiseDisjoint P →
        Finset.univ.biUnion P = ℱ →
        lubell n ℱ ≤ avgLubell n ℱ ∧ ∃ i : Fin k, avgLubell n ℱ ≤ avgLubell n (P i) := by
  intro h
  obtain ⟨ℱ, P, hℱ, hPne, hdisj, hunion, hlt⟩ := exists_partition_avgLubell_lt
  obtain ⟨_, i, hi⟩ := h 2 2 (by decide) (by decide) ℱ P hℱ hPne hdisj hunion
  exact not_lt_of_ge hi (hlt i)

/-- Two subfamilies with no comparable pair across them have disjoint meeting-permutation sets. -/
theorem disjoint_meetingPerms_of_incomparable {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hinc : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ A ⊆ B ∧ ¬ B ⊆ A) :
    Disjoint (meetingPerms 𝒜) (meetingPerms ℬ) := by
  rw [Finset.disjoint_left]
  intro σ hσ₁ hσ₂
  obtain ⟨A, hA, hAσ⟩ := mem_meetingPerms_iff.mp hσ₁
  obtain ⟨B, hB, hBσ⟩ := mem_meetingPerms_iff.mp hσ₂
  have hnot := hinc A hA B hB
  by_cases hAB : A = B
  · exact hnot.1 (hAB ▸ Finset.Subset.rfl)
  · rcases Finset.isChain_permChain σ (Finset.mem_coe.mpr hAσ) (Finset.mem_coe.mpr hBσ) hAB with
      hsub | hsub
    · exact hnot.1 hsub
    · exact hnot.2 hsub

/-- Distinct connected components of `compGraph ℱ` have disjoint meeting-permutation sets. -/
theorem disjoint_meetingPerms_compFinset {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    {C₁ C₂ : (compGraph ℱ).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (meetingPerms (compFinset ℱ C₁)) (meetingPerms (compFinset ℱ C₂)) := by
  refine disjoint_meetingPerms_of_incomparable fun A hA B hB ↦ ?_
  obtain ⟨hAℱ, hc₁⟩ := mem_compFinset_iff.mp hA
  obtain ⟨hBℱ, hc₂⟩ := mem_compFinset_iff.mp hB
  have hAB : A ≠ B := fun heq ↦
    Finset.disjoint_left.mp (compFinset_disjoint ℱ hne) hA (heq ▸ hB)
  have hnot_adj : ¬ (compGraph ℱ).Adj ⟨A, hAℱ⟩ ⟨B, hBℱ⟩ := fun hadj ↦
    hne (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hc₂))
  rw [compGraph_adj_iff] at hnot_adj
  push Not at hnot_adj
  exact hnot_adj fun heq ↦ hAB (Subtype.mk.inj heq)

/-- Repaired partitioning lemma over any finset index `s`: if `P` partitions a nonempty family
`ℱ` and the sets `meetingPerms (P i)` are pairwise disjoint on `s`, then
`lubell n ℱ ≤ avgLubell n ℱ ≤ avgLubell n (P i)` for some `i ∈ s`. -/
theorem partitioning_finset {n : ℕ} {ι : Type*} {s : Finset ι}
    {ℱ : Finset (Finset (Fin n))} {P : ι → Finset (Finset (Fin n))}
    (hℱ : ℱ.Nonempty) (hdisj : (s : Set ι).PairwiseDisjoint P)
    (hunion : s.biUnion P = ℱ)
    (hmeet : (s : Set ι).PairwiseDisjoint fun i ↦ meetingPerms (P i)) :
    ∃ i ∈ s, lubell n ℱ ≤ avgLubell n ℱ ∧ avgLubell n ℱ ≤ avgLubell n (P i) := by
  have hmeet_union : meetingPerms ℱ = s.biUnion (fun i ↦ meetingPerms (P i)) := by
    ext σ; simp only [mem_meetingPerms_iff, Finset.mem_biUnion, ← hunion]
    exact ⟨fun ⟨F, ⟨i, hi, hFP⟩, hFσ⟩ ↦ ⟨i, hi, F, hFP, hFσ⟩,
      fun ⟨i, hi, F, hFP, hFσ⟩ ↦ ⟨F, ⟨i, hi, hFP⟩, hFσ⟩⟩
  have hmeet_card : ((meetingPerms ℱ).card : ℝ) = ∑ i ∈ s, ((meetingPerms (P i)).card : ℝ) := by
    exact_mod_cast (by rw [hmeet_union, Finset.card_biUnion hmeet] :
      (meetingPerms ℱ).card = ∑ i ∈ s, (meetingPerms (P i)).card)
  have hmeet_ne : (meetingPerms ℱ).Nonempty := by
    obtain ⟨F, hF⟩ := hℱ
    have hcard_pos : 0 < ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ ↦ F ∈ Finset.permChain σ).card := by
      rw [Finset.card_filter_mem_permChain]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨σ, mem_meetingPerms_iff.mpr ⟨F, hF, (Finset.mem_filter.mp hσ).2⟩⟩
  have hsum_eq : (∑ σ ∈ meetingPerms ℱ, (permMeetsCount ℱ σ : ℝ)) =
      ∑ i ∈ s, ∑ σ ∈ meetingPerms (P i), (permMeetsCount (P i) σ : ℝ) := by
    have hpt : ∀ σ, permMeetsCount ℱ σ = ∑ i ∈ s, permMeetsCount (P i) σ := fun σ ↦ by
      rw [permMeetsCount_def, ← hunion, Finset.filter_biUnion, Finset.card_biUnion
        (fun i hi j hj hij ↦ (hdisj hi hj hij).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))]
      simp_rw [permMeetsCount_def]
    have hnat : ∑ σ ∈ meetingPerms ℱ, permMeetsCount ℱ σ =
        ∑ i ∈ s, ∑ σ ∈ meetingPerms (P i), permMeetsCount (P i) σ := by
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ symm <| Finset.sum_subset
        (fun σ hσ ↦ hmeet_union ▸ Finset.mem_biUnion.mpr ⟨i, hi, hσ⟩) fun σ _ hσ ↦ by
          rw [meetingPerms_def, Finset.mem_filter] at hσ; push Not at hσ
          exact Nat.lt_one_iff.mp (hσ (Finset.mem_univ σ))
    exact_mod_cast hnat
  have hlhs : avgLubell n ℱ * ∑ i ∈ s, ((meetingPerms (P i)).card : ℝ) =
      ∑ i ∈ s, avgLubell n (P i) * ((meetingPerms (P i)).card : ℝ) := by
    rw [← hmeet_card, avgLubell_def,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hmeet_ne.card_pos.ne'), hsum_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [avgLubell_def]
    by_cases h0 : (meetingPerms (P i)).card = 0
    · rw [h0, Nat.cast_zero, mul_zero, Finset.card_eq_zero.mp h0, Finset.sum_empty]
    · exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h0)).symm
  by_contra hno
  push Not at hno
  have hlt_all : ∀ i ∈ s, avgLubell n (P i) < avgLubell n ℱ := fun i hi ↦
    hno i hi (lubell_le_avgLubell n ℱ)
  have hsum_pos : (0 : ℝ) < ∑ i ∈ s, ((meetingPerms (P i)).card : ℝ) := by
    rw [← hmeet_card]; exact Nat.cast_pos.mpr hmeet_ne.card_pos
  have hex_pos : ∃ i₀ ∈ s, (0 : ℝ) < ((meetingPerms (P i₀)).card : ℝ) := by
    by_contra h0
    push Not at h0
    have h0' : ∑ i ∈ s, ((meetingPerms (P i)).card : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (h0 i hi) (Nat.cast_nonneg _)
    linarith
  obtain ⟨i₀, hi₀, hpos₀⟩ := hex_pos
  have hstrict :
      ∑ i ∈ s, avgLubell n (P i) * ((meetingPerms (P i)).card : ℝ) <
        ∑ i ∈ s, avgLubell n ℱ * ((meetingPerms (P i)).card : ℝ) :=
    Finset.sum_lt_sum
      (fun i hi ↦ mul_le_mul_of_nonneg_right (hlt_all i hi).le (Nat.cast_nonneg _))
      ⟨i₀, hi₀, mul_lt_mul_of_pos_right (hlt_all i₀ hi₀) hpos₀⟩
  rw [← Finset.mul_sum, ← hlhs] at hstrict
  exact lt_irrefl _ hstrict

/-- Repaired partitioning lemma over `Fintype ι`: if `P` partitions a nonempty family `ℱ` and
`meetingPerms (P i)` are pairwise disjoint, then `lubell n ℱ ≤ avgLubell n ℱ ≤ avgLubell n (P i)`
for some `i : ι`. -/
theorem partitioning {n : ℕ} {ι : Type*} [Fintype ι]
    {ℱ : Finset (Finset (Fin n))} {P : ι → Finset (Finset (Fin n))}
    (hℱ : ℱ.Nonempty) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hunion : Finset.univ.biUnion P = ℱ)
    (hmeet : Pairwise fun i j ↦ Disjoint (meetingPerms (P i)) (meetingPerms (P j))) :
    ∃ i : ι, lubell n ℱ ≤ avgLubell n ℱ ∧ avgLubell n ℱ ≤ avgLubell n (P i) := by
  obtain ⟨i, _, hi⟩ := partitioning_finset hℱ
    (fun i _ j _ hij ↦ hdisj hij) hunion (fun i _ j _ hij ↦ hmeet hij)
  exact ⟨i, hi⟩

/-- Component partition corollary: for any nonempty family `ℱ`, there is a connected component `C`
of `compGraph ℱ` such that `lubell n ℱ ≤ avgLubell n ℱ ≤ avgLubell n (compFinset ℱ C)`. -/
theorem exists_component_avgLubell_ge_avgLubell {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.Nonempty) :
    ∃ C : (compGraph ℱ).ConnectedComponent,
      lubell n ℱ ≤ avgLubell n ℱ ∧ avgLubell n ℱ ≤ avgLubell n (compFinset ℱ C) := by
  classical
  let s : Finset (compGraph ℱ).ConnectedComponent :=
    ℱ.attach.image fun x ↦ (compGraph ℱ).connectedComponentMk x
  have hunion : s.biUnion (compFinset ℱ) = ℱ := by
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, s, mem_compFinset_iff]
    exact ⟨fun ⟨_, _, hF, _⟩ ↦ hF,
      fun hF ↦ ⟨(compGraph ℱ).connectedComponentMk ⟨F, hF⟩, ⟨F, hF, rfl⟩, hF, rfl⟩⟩
  obtain ⟨C, _, hC⟩ := partitioning_finset hℱ
    (fun _ _ _ _ hne ↦ compFinset_disjoint ℱ hne) hunion
    (fun _ _ _ _ hne ↦ disjoint_meetingPerms_compFinset ℱ hne)
  exact ⟨C, hC⟩

end Partitioning

end Papers.arxiv_2411_07985
