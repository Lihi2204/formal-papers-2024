module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "Compact
   majority-minority districts almost never exist", arXiv:2408.05832,
   https://arxiv.org/abs/2408.05832. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05832.Buffon

/-!
# Urn Ransacking and the Model-Free Polsby-Popper Bound

Combinatorial urn-ransacking, topological precinct-splitting dichotomies, and the deterministic
(model-free) Polsby-Popper upper bound for majority-minority voting districts in Alexeev-Mixon
(`arXiv:2408.05832v1`) under standard Lean axioms:

* Urn ransacking (`urn_lemma_real`, `urn_lemma`): if each of `s` urns holds at most `a > 0`
  green balls and at least `b > 0` more orange balls than green balls, discarding balls from
  `r` urns so that remaining green balls strictly outnumber remaining orange balls forces
  `b / (a + b) * s < r`.
* Topological precinct splitting (`unitPrecinct_subset_interior_of_disjoint_frontier`,
  `boundary_constituent_precinct_is_split`): an unsplit constituent precinct lies wholly inside
  `interior D` (hence is an inner precinct of `S` whenever `D ⊆ S`), and every constituent
  precinct whose open interior meets `frontier S` is necessarily split by `frontier D`.
* Model-free Polsby-Popper bound (`model_free`): under uniform minority cap `a` per precinct,
  majority margin `b` on inner precincts of `S`, and population cap `c` per `1 / k`-side census
  block, any majority-minority district `D ⊆ S` with rectifiable Jordan frontier and population
  `d > 4 c` satisfies `polsbyPopper D ≤ 8 π ((a + b) / b) (k / (√(d / c) - 2))`.

## Main declarations

* `Papers.«arxiv-2408.05832».urn_lemma_real`, `Papers.«arxiv-2408.05832».urn_lemma`.
* `Papers.«arxiv-2408.05832».unitPrecinct_subset_interior_of_disjoint_frontier`,
  `Papers.«arxiv-2408.05832».boundary_constituent_precinct_is_split`.
* `Papers.«arxiv-2408.05832».model_free`, `Papers.«arxiv-2408.05832».scaledPrecinct`,
  `Papers.«arxiv-2408.05832».scaledPrecinctInterior`,
  `Papers.«arxiv-2408.05832».scaledCensusBlock`,
  `Papers.«arxiv-2408.05832».model_free_scaled`.

## Source correspondence

* `main.tex` (`arXiv:2408.05832v1`):
  - Section 2 (`\label{lem.urn}`, lines 110-130): `urn_lemma_real`, `urn_lemma`.
  - Section 2 (constituent/split precinct definitions and boundary observation, lines 172-186):
    `unitPrecinct_subset_interior_of_disjoint_frontier`,
    `boundary_constituent_precinct_is_split`.
  - Section 2 (`\label{thm.model free}`, lines 86-106 and proof lines 176-204): `model_free`,
    `model_free_scaled`.

See `README.md#formalization-notes` for the Jordan-curve boundary note on planar voting
districts.
-/

public section

namespace Papers.arxiv_2408_05832

open Bornology Function MeasureTheory Metric Set
open scoped ENNReal Pointwise

/-! ### 1. Urn Ransacking Lemma -/

/-- Real-valued **urn ransacking lemma**: given a finite family `U` of urns where each urn has
`g u ≤ a` green weight and `g u + b ≤ o u` orange weight (`a, b > 0`), if weights are discarded
only on `R : Finset U` (`0 ≤ g' u ≤ g u` and `0 ≤ o' u ≤ o u` everywhere, with equality outside
`R`) so that total remaining green exceeds total remaining orange, then
`b / (a + b) * |U| < |R|`. -/
theorem urn_lemma_real {U : Type*} [Fintype U] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g o g' o' : U → ℝ} (R : Finset U)
    (hg : ∀ u : U, g u ≤ a)
    (ho : ∀ u : U, g u + b ≤ o u)
    (h_discard : ∀ u : U, (0 ≤ g' u ∧ g' u ≤ g u) ∧ (0 ≤ o' u ∧ o' u ≤ o u))
    (h_untouched : ∀ u : U, u ∉ R → g' u = g u ∧ o' u = o u)
    (h_surplus : ∑ u : U, o' u < ∑ u : U, g' u) :
    b / (a + b) * (Fintype.card U : ℝ) < (R.card : ℝ) := by
  classical
  let U_rest : Finset U := Finset.univ \ R
  have hunion : R ∪ U_rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ R)
  have hdisj : Disjoint R U_rest := Finset.disjoint_sdiff
  have hcard_rest : (U_rest.card : ℝ) = (Fintype.card U : ℝ) - (R.card : ℝ) := by
    have hadd : R.card + U_rest.card = Fintype.card U := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hreal : (R.card : ℝ) + (U_rest.card : ℝ) = (Fintype.card U : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hransack_le : ∑ u ∈ R, (g' u - o' u) ≤ (R.card : ℝ) * a := by
    calc ∑ u ∈ R, (g' u - o' u)
        ≤ ∑ _u ∈ R, a := Finset.sum_le_sum fun u _ ↦ by
          linarith [(h_discard u).1.2, (h_discard u).2.1, hg u]
      _ = (R.card : ℝ) * a := by simp
  have hdeficit_ge : ((Fintype.card U : ℝ) - (R.card : ℝ)) * b ≤
      ∑ u ∈ U_rest, (o' u - g' u) := by
    rw [← hcard_rest]
    calc ((U_rest.card : ℝ) * b)
        = ∑ _u ∈ U_rest, b := by simp
      _ ≤ ∑ u ∈ U_rest, (o' u - g' u) := Finset.sum_le_sum fun u hu ↦ by
          have hun : u ∉ R := (Finset.mem_sdiff.1 hu).2
          linarith [(h_untouched u hun).1, (h_untouched u hun).2, ho u]
  have hsplit : ∑ u ∈ U_rest, (o' u - g' u) < ∑ u ∈ R, (g' u - o' u) := by
    have htot : 0 < ∑ u : U, (g' u - o' u) := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [← hunion, Finset.sum_union hdisj] at htot
    have hneg : ∑ u ∈ U_rest, (g' u - o' u) = -∑ u ∈ U_rest, (o' u - g' u) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hlt : ((Fintype.card U : ℝ) - (R.card : ℝ)) * b < (R.card : ℝ) * a :=
    hdeficit_ge.trans_lt (hsplit.trans_le hransack_le)
  have hab : 0 < a + b := add_pos ha hb
  rw [div_mul_eq_mul_div, div_lt_iff₀ hab]
  linarith

/-- Natural-number **urn ransacking lemma**: given `s = |U|` urns each containing at most `a > 0`
green balls and at least `b > 0` more orange balls than green balls, if balls are discarded from
the `r = |R|` urns in `R : Finset U` so that remaining green balls strictly exceed remaining
orange balls, then `b / (a + b) * |U| < |R|`. -/
theorem urn_lemma {U : Type*} [Fintype U] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g o g' o' : U → ℕ} (R : Finset U)
    (hg : ∀ u : U, (g u : ℝ) ≤ a)
    (ho : ∀ u : U, (g u : ℝ) + b ≤ (o u : ℝ))
    (h_discard : ∀ u : U, g' u ≤ g u ∧ o' u ≤ o u)
    (h_untouched : ∀ u : U, u ∉ R → g' u = g u ∧ o' u = o u)
    (h_surplus : ∑ u : U, o' u < ∑ u : U, g' u) :
    b / (a + b) * (Fintype.card U : ℝ) < (R.card : ℝ) := by
  refine urn_lemma_real ha hb R hg ho
    (fun u ↦ ⟨⟨Nat.cast_nonneg _, Nat.cast_le.2 (h_discard u).1⟩,
      ⟨Nat.cast_nonneg _, Nat.cast_le.2 (h_discard u).2⟩⟩)
    (fun u hu ↦ ⟨congrArg Nat.cast (h_untouched u hu).1,
      congrArg Nat.cast (h_untouched u hu).2⟩) ?_
  simpa only [Nat.cast_sum] using (Nat.cast_lt (α := ℝ)).2 h_surplus

/-! ### 2. Topological Precinct-Splitting Dichotomies -/

private lemma subset_interior_of_isPreconnected {A D : Set R2}
    (hconn : IsPreconnected A) (hne : (A ∩ D).Nonempty) (hdisj : Disjoint A (frontier D)) :
    A ⊆ interior D := by
  have hcov : A ⊆ interior D ∪ (closure D)ᶜ := by
    intro x hxA
    by_cases hxcl : x ∈ closure D
    · left
      by_contra hxint
      exact Set.disjoint_left.1 hdisj hxA ⟨hxcl, hxint⟩
    · exact Or.inr hxcl
  obtain ⟨x₀, hx₀A, hx₀D⟩ := hne
  have hx₀_int : x₀ ∈ interior D := by
    by_contra hxint
    exact Set.disjoint_left.1 hdisj hx₀A ⟨subset_closure hx₀D, hxint⟩
  exact hconn.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure) hcov ⟨x₀, hx₀A, hx₀_int⟩

/-- If a half-open unit precinct `unitPrecinct p` meets `D` and is disjoint from `frontier D`,
then `unitPrecinct p ⊆ interior D`. -/
theorem unitPrecinct_subset_interior_of_disjoint_frontier {p : ℤ × ℤ} {D : Set R2}
    (hne : (unitPrecinct p ∩ D).Nonempty) (hdisj : Disjoint (unitPrecinct p) (frontier D)) :
    unitPrecinct p ⊆ interior D :=
  subset_interior_of_isPreconnected (isPreconnected_unitPrecinct p) hne hdisj

/-- Every constituent precinct (`(unitPrecinctInterior p ∩ D).Nonempty`) of a district `D ⊆ S`
that is also a boundary precinct of the state (`(unitPrecinctInterior p ∩ frontier S).Nonempty`)
is necessarily split by the district boundary (`(unitPrecinctInterior p ∩ frontier D).Nonempty`). -/
theorem boundary_constituent_precinct_is_split {p : ℤ × ℤ} {D S : Set R2} (hDS : D ⊆ S)
    (hD : (unitPrecinctInterior p ∩ D).Nonempty)
    (hS : (unitPrecinctInterior p ∩ frontier S).Nonempty) :
    (unitPrecinctInterior p ∩ frontier D).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot
  have hsubD : unitPrecinctInterior p ⊆ interior D :=
    subset_interior_of_isPreconnected (isPreconnected_unitPrecinctInterior p) hD hnot
  have hsubS : unitPrecinctInterior p ⊆ interior S :=
    interior_maximal ((hsubD.trans interior_subset).trans hDS) (isOpen_unitPrecinctInterior p)
  obtain ⟨y, hyp, hy_frS⟩ := hS
  exact hy_frS.2 (hsubS hyp)

/-! ### 3. Model-Free Polsby-Popper Bound -/

private lemma sum_ncard_unitPrecinct_inter_eq {ι : Type*} [Finite ι]
    (loc : ι → R2) (Q : ι → Prop) {D : Set R2} {P_const : Finset (ℤ × ℤ)}
    (hP : ∀ p : ℤ × ℤ, (unitPrecinct p ∩ D).Nonempty → p ∈ P_const) :
    (∑ u : P_const, {i : ι | Q i ∧ loc i ∈ unitPrecinct u.1 ∩ D}.ncard) =
      {i : ι | Q i ∧ loc i ∈ D}.ncard := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let T : Finset ι := Finset.univ.filter fun i ↦ Q i ∧ loc i ∈ D
  have hT_card : T.card = {i : ι | Q i ∧ loc i ∈ D}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [T]
  have hfiber (u : P_const) :
      {i : ι | Q i ∧ loc i ∈ unitPrecinct u.1 ∩ D}.ncard =
        (T.filter fun i ↦ precinctIndex (loc i) = u.1).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, mem_inter_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, T]
    refine ⟨fun ⟨hQ, hup, hD⟩ ↦ ⟨⟨hQ, hD⟩, (eq_precinctIndex_of_mem_unitPrecinct hup).symm⟩,
      fun ⟨⟨hQ, hD⟩, hidx⟩ ↦ ⟨hQ, ?_, hD⟩⟩
    rw [← hidx]
    exact mem_unitPrecinct_precinctIndex (loc i)
  rw [← hT_card, Fintype.sum_congr _ _ hfiber, ← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    refine ⟨fun ⟨_, hiT, _⟩ ↦ hiT, fun hiT ↦ ?_⟩
    have hiD : loc i ∈ D := (Finset.mem_filter.1 hiT).2.2
    have hmem : precinctIndex (loc i) ∈ P_const :=
      hP (precinctIndex (loc i)) ⟨loc i, mem_unitPrecinct_precinctIndex (loc i), hiD⟩
    exact ⟨⟨precinctIndex (loc i), hmem⟩, hiT, rfl⟩
  · intro u _ v _ huv
    refine Finset.disjoint_left.2 fun i hiu hiv ↦ huv (Subtype.ext ?_)
    exact ((Finset.mem_filter.1 hiu).2).symm.trans (Finset.mem_filter.1 hiv).2

private lemma polsbyPopper_le_sixteen_pi_div_length {ι : Type*} [Finite ι]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (S : Set R2) (loc : ι → R2) (M : Set ι)
    (h_min : ∀ p : ℤ × ℤ, ({i : ι | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ) ≤ a)
    (h_maj : ∀ p : ℤ × ℤ, unitPrecinctInterior p ⊆ S →
      ({i : ι | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ) + b ≤
        ({i : ι | i ∉ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ))
    {D : Set R2} (hDS : D ⊆ S)
    (hD_bdd : IsBounded D) (hD_jordan : TauCeti.IsJordanCurve (frontier D))
    (hD_rect : μH[1] (frontier D) ≠ ∞)
    (hD_mm : IsMajorityMinority loc M D) :
    polsbyPopper D ≤
      16 * Real.pi * ((a + b) / b) * (1 / (μH[1] (frontier D)).toReal) := by
  classical
  set L : ℝ := (μH[1] (frontier D)).toReal
  have hL_pos : 0 < L := length_pos_of_isJordanCurve hD_jordan hD_rect
  have hab_div_ge : 1 ≤ (a + b) / b := (le_div_iff₀ hb).2 (by linarith)
  by_cases hL1 : L ≤ 1
  · have hpp1 : polsbyPopper D ≤ 1 := polsbyPopper_le_one hD_bdd hD_jordan hD_rect
    have hinv_ge : 1 ≤ 1 / L := (le_div_iff₀ hL_pos).2 (by linarith)
    have h16pi : 1 ≤ 16 * Real.pi := by linarith [Real.two_le_pi]
    have hprod : 1 ≤ 16 * Real.pi * ((a + b) / b) * (1 / L) := by
      have h1 : 1 ≤ 16 * Real.pi * ((a + b) / b) := by
        nlinarith
      nlinarith
    exact hpp1.trans hprod
  · have hL_gt1 : 1 < L := lt_of_not_ge hL1
    have hconst_fin : {p : ℤ × ℤ | (unitPrecinct p ∩ D).Nonempty}.Finite :=
      finite_unitPrecinct_inter_nonempty hD_bdd
    let P_const : Finset (ℤ × ℤ) := hconst_fin.toFinset
    have hP_mem (p : ℤ × ℤ) : (unitPrecinct p ∩ D).Nonempty ↔ p ∈ P_const :=
      (Set.Finite.mem_toFinset hconst_fin).symm
    let R_split : Finset P_const :=
      Finset.univ.filter fun u : P_const ↦ (unitPrecinct u.1 ∩ frontier D).Nonempty
    let g : P_const → ℕ := fun u ↦ {i : ι | i ∈ M ∧ loc i ∈ unitPrecinct u.1}.ncard
    let maj : P_const → ℕ := fun u ↦ {i : ι | i ∉ M ∧ loc i ∈ unitPrecinct u.1}.ncard
    let o : P_const → ℕ := fun u ↦
      if unitPrecinctInterior u.1 ⊆ S then maj u else maj u + g u + ⌈b⌉₊
    let g' : P_const → ℕ := fun u ↦ {i : ι | i ∈ M ∧ loc i ∈ unitPrecinct u.1 ∩ D}.ncard
    let o' : P_const → ℕ := fun u ↦ {i : ι | i ∉ M ∧ loc i ∈ unitPrecinct u.1 ∩ D}.ncard
    have hurn : b / (a + b) * (Fintype.card P_const : ℝ) < (R_split.card : ℝ) := by
      refine urn_lemma ha hb (g := g) (o := o) (g' := g') (o' := o') R_split
        (fun u ↦ h_min u.1) ?_ ?_ ?_ ?_
      · intro u
        dsimp only [o]
        split_ifs with hin
        · exact h_maj u.1 hin
        · push_cast
          linarith [Nat.le_ceil b, Nat.cast_nonneg (α := ℝ) (maj u)]
      · intro u
        refine ⟨Set.ncard_le_ncard (fun _ ⟨hM, hD⟩ ↦ ⟨hM, hD.1⟩) (Set.toFinite _), ?_⟩
        have hle_maj : o' u ≤ maj u :=
          Set.ncard_le_ncard (fun _ ⟨hM, hD⟩ ↦ ⟨hM, hD.1⟩) (Set.toFinite _)
        dsimp only [o]
        split_ifs
        · exact hle_maj
        · omega
      · intro u hu
        have hnot_split : ¬ (unitPrecinct u.1 ∩ frontier D).Nonempty := by
          simpa [R_split] using hu
        rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnot_split
        have hu_ne : (unitPrecinct u.1 ∩ D).Nonempty := (hP_mem u.1).2 u.2
        have hsub_int : unitPrecinct u.1 ⊆ interior D :=
          unitPrecinct_subset_interior_of_disjoint_frontier hu_ne hnot_split
        have hsub_D : unitPrecinct u.1 ⊆ D := hsub_int.trans interior_subset
        have hinter_eq : unitPrecinct u.1 ∩ D = unitPrecinct u.1 :=
          inter_eq_self_of_subset_left hsub_D
        have hinS : unitPrecinctInterior u.1 ⊆ S :=
          (unitPrecinctInterior_subset_unitPrecinct u.1).trans (hsub_D.trans hDS)
        refine ⟨by dsimp [g', g]; rw [hinter_eq], ?_⟩
        dsimp only [o', o, maj]
        rw [ite_eq_left hinS, hinter_eq]
      · rw [sum_ncard_unitPrecinct_inter_eq loc (· ∉ M) (fun p hp ↦ (hP_mem p).1 hp),
          sum_ncard_unitPrecinct_inter_eq loc (· ∈ M) (fun p hp ↦ (hP_mem p).1 hp)]
        exact (isMajorityMinority_iff loc M D).1 hD_mm
    have hP_le_R : (P_const.card : ℝ) ≤ (a + b) / b * (R_split.card : ℝ) := by
      rw [Fintype.card_coe] at hurn
      have hab : 0 < a + b := add_pos ha hb
      have h1 : b * (P_const.card : ℝ) < (a + b) * (R_split.card : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hab] at hurn
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      linarith
    have hR_le_4L : (R_split.card : ℝ) ≤ 4 * L := by
      let Q_fr : Set (ℤ × ℤ) := {p : ℤ × ℤ | (unitPrecinct p ∩ frontier D).Nonempty}
      have hQ_fin : Q_fr.Finite :=
        finite_unitPrecinct_inter_nonempty hD_jordan.isCompact.isBounded
      have hcard_le : R_split.card ≤ Q_fr.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn (Subtype.val : P_const → ℤ × ℤ) ?_
          Subtype.val_injective.injOn hQ_fin
        intro u hu
        have hu' : u ∈ R_split := Finset.mem_coe.1 hu
        exact (Finset.mem_filter.1 hu').2
      exact (Nat.cast_le.2 hcard_le).trans
        (card_unitPrecincts_inter_jordanCurve_le hD_jordan hD_rect hL_gt1)
    have hvol_le : volume.real D ≤ (P_const.card : ℝ) :=
      volume_real_le_card_unitPrecincts fun p hp ↦ (hP_mem p).1 hp
    have hab_nn : 0 ≤ (a + b) / b := by positivity
    have harea_le : volume.real D ≤ (a + b) / b * (4 * L) :=
      hvol_le.trans (hP_le_R.trans (mul_le_mul_of_nonneg_left hR_le_4L hab_nn))
    rw [polsbyPopper_def]
    change 4 * Real.pi * volume.real D / L ^ 2 ≤ 16 * Real.pi * ((a + b) / b) * (1 / L)
    calc 4 * Real.pi * volume.real D / L ^ 2
        ≤ 4 * Real.pi * ((a + b) / b * (4 * L)) / L ^ 2 := by
          gcongr
      _ = 16 * Real.pi * ((a + b) / b) * (1 / L) := by
          field_simp [hL_pos.ne']
          ring

/-- **Model-free Polsby-Popper theorem**: fix `k > 0` and `a, b, c > 0`. Suppose a finite
population `loc : ι → R2` with minority subset `M : Set ι` has at most `a` minority individuals
in every unit precinct, at least `b` more majority than minority individuals in every inner unit
precinct of `S` (`unitPrecinctInterior p ⊆ S`), and at most `c` individuals in every `1 / k`-side
census block `censusBlock k q`. Then every bounded majority-minority district `D ⊆ S` whose
frontier is a rectifiable Jordan curve and whose population `d = {i | loc i ∈ D}.ncard` satisfies
`4 * c < d` obeys
`polsbyPopper D ≤ 8 * π * ((a + b) / b) * (k / (√(d / c) - 2))`. -/
theorem model_free {ι : Type*} [Finite ι] {k : ℕ} (hk : 0 < k)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (S : Set R2) (loc : ι → R2) (M : Set ι)
    (h_min : ∀ p : ℤ × ℤ, ({i : ι | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ) ≤ a)
    (h_maj : ∀ p : ℤ × ℤ, unitPrecinctInterior p ⊆ S →
      ({i : ι | i ∈ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ) + b ≤
        ({i : ι | i ∉ M ∧ loc i ∈ unitPrecinct p}.ncard : ℝ))
    (h_blk : ∀ q : ℤ × ℤ, ({i : ι | loc i ∈ censusBlock k q}.ncard : ℝ) ≤ c)
    {D : Set R2} (hDS : D ⊆ S)
    (hD_bdd : IsBounded D) (hD_jordan : TauCeti.IsJordanCurve (frontier D))
    (hD_rect : μH[1] (frontier D) ≠ ∞)
    (hD_mm : IsMajorityMinority loc M D)
    (hd : 4 * c < ({i : ι | loc i ∈ D}.ncard : ℝ)) :
    polsbyPopper D ≤
      8 * Real.pi * ((a + b) / b) *
        ((k : ℝ) / (Real.sqrt (({i : ι | loc i ∈ D}.ncard : ℝ) / c) - 2)) := by
  let B : Set ι := {i : ι | loc i ∈ D}
  set d : ℝ := (B.ncard : ℝ)
  set L : ℝ := (μH[1] (frontier D)).toReal
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h4 : (2 : ℝ) ^ 2 < d / c := by
    rw [lt_div_iff₀ hc]
    linarith
  have hsqrt_gt2 : 2 < Real.sqrt (d / c) := by
    have h2 : (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) h4
  have hgap_pos : 0 < Real.sqrt (d / c) - 2 := sub_pos.2 hsqrt_gt2
  have hdiam_B : (Real.sqrt (d / c) - 2) / k ≤ Metric.diam (loc '' B) :=
    diam_ge_censusBlock hk loc hc h_blk B
  have hB_sub : loc '' B ⊆ D := by
    rintro _ ⟨i, hi, rfl⟩
    exact hi
  have hdiam_D : Metric.diam (loc '' B) ≤ Metric.diam D :=
    Metric.diam_mono hB_sub hD_bdd
  have h2diam_L : 2 * Metric.diam D ≤ L :=
    two_mul_diam_le_length hD_bdd hD_jordan hD_rect
  have hL_ge : 2 * ((Real.sqrt (d / c) - 2) / k) ≤ L := by
    linarith
  have hlow_pos : 0 < 2 * ((Real.sqrt (d / c) - 2) / k) := by positivity
  have hinv_L : 1 / L ≤ 1 / (2 * ((Real.sqrt (d / c) - 2) / k)) :=
    one_div_le_one_div_of_le hlow_pos hL_ge
  have hpp_L : polsbyPopper D ≤ 16 * Real.pi * ((a + b) / b) * (1 / L) :=
    polsbyPopper_le_sixteen_pi_div_length ha hb S loc M h_min h_maj hDS hD_bdd
      hD_jordan hD_rect hD_mm
  have hcoeff_nn : 0 ≤ 16 * Real.pi * ((a + b) / b) := by positivity
  calc polsbyPopper D
      ≤ 16 * Real.pi * ((a + b) / b) * (1 / L) := hpp_L
    _ ≤ 16 * Real.pi * ((a + b) / b) * (1 / (2 * ((Real.sqrt (d / c) - 2) / k))) :=
        mul_le_mul_of_nonneg_left hinv_L hcoeff_nn
    _ = 8 * Real.pi * ((a + b) / b) * ((k : ℝ) / (Real.sqrt (d / c) - 2)) := by
        field_simp [hk0.ne', hgap_pos.ne']
        ring

/-! ### 4. Arbitrary Precinct-Grid Scale Reduction -/

/-- The half-open square precinct of side length `s` indexed by `p : ℤ × ℤ`:
`[s * p.1, s * (p.1 + 1)) × [s * p.2, s * (p.2 + 1))`. -/
noncomputable def scaledPrecinct (s : ℝ) (p : ℤ × ℤ) : Set R2 :=
  s • unitPrecinct p

/-- Unapplied definitional equation for `scaledPrecinct`. -/
theorem scaledPrecinct_def : scaledPrecinct = fun s p ↦ s • unitPrecinct p := by
  rfl

@[simp]
theorem scaledPrecinct_apply (s : ℝ) (p : ℤ × ℤ) :
    scaledPrecinct s p = s • unitPrecinct p := by
  rfl

/-- The open interior of `scaledPrecinct s p`. -/
noncomputable def scaledPrecinctInterior (s : ℝ) (p : ℤ × ℤ) : Set R2 :=
  s • unitPrecinctInterior p

/-- Unapplied definitional equation for `scaledPrecinctInterior`. -/
theorem scaledPrecinctInterior_def :
    scaledPrecinctInterior = fun s p ↦ s • unitPrecinctInterior p := by
  rfl

@[simp]
theorem scaledPrecinctInterior_apply (s : ℝ) (p : ℤ × ℤ) :
    scaledPrecinctInterior s p = s • unitPrecinctInterior p := by
  rfl

/-- The `s / k`-side half-open census block indexed by `q : ℤ × ℤ` at precinct scale `s`. -/
noncomputable def scaledCensusBlock (s : ℝ) (k : ℕ) (q : ℤ × ℤ) : Set R2 :=
  s • censusBlock k q

/-- Unapplied definitional equation for `scaledCensusBlock`. -/
theorem scaledCensusBlock_def :
    scaledCensusBlock = fun s k q ↦ s • censusBlock k q := by
  rfl

@[simp]
theorem scaledCensusBlock_apply (s : ℝ) (k : ℕ) (q : ℤ × ℤ) :
    scaledCensusBlock s k q = s • censusBlock k q := by
  rfl

private lemma inv_smul_mem_iff_mem_smul {s : ℝ} (hs : s ≠ 0) (x : R2) (A : Set R2) :
    s⁻¹ • x ∈ A ↔ x ∈ s • A :=
  ⟨fun h ↦ ⟨s⁻¹ • x, h, smul_inv_smul₀ hs x⟩,
   by rintro ⟨y, hy, rfl⟩; rwa [inv_smul_smul₀ hs]⟩

/-- **Scale-invariant model-free Polsby-Popper theorem**: for an infinite axis-aligned grid of
square precincts of arbitrary side length `s > 0` subdivided into `k × k` square census blocks
(`k > 0`), under minority cap `a > 0` per precinct, majority margin `b > 0` on inner precincts of
`S`, and total population cap `c > 0` per census block, every bounded majority-minority district
`D ⊆ S` with rectifiable Jordan frontier and population `d > 4 c` satisfies
`polsbyPopper D ≤ 8 * π * ((a + b) / b) * (k / (√(d / c) - 2))`. -/
theorem model_free_scaled {ι : Type*} [Finite ι] {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (S : Set R2) (loc : ι → R2) (M : Set ι)
    (h_min : ∀ p : ℤ × ℤ, ({i : ι | i ∈ M ∧ loc i ∈ scaledPrecinct s p}.ncard : ℝ) ≤ a)
    (h_maj : ∀ p : ℤ × ℤ, scaledPrecinctInterior s p ⊆ S →
      ({i : ι | i ∈ M ∧ loc i ∈ scaledPrecinct s p}.ncard : ℝ) + b ≤
        ({i : ι | i ∉ M ∧ loc i ∈ scaledPrecinct s p}.ncard : ℝ))
    (h_blk : ∀ q : ℤ × ℤ, ({i : ι | loc i ∈ scaledCensusBlock s k q}.ncard : ℝ) ≤ c)
    {D : Set R2} (hDS : D ⊆ S)
    (hD_bdd : IsBounded D) (hD_jordan : TauCeti.IsJordanCurve (frontier D))
    (hD_rect : μH[1] (frontier D) ≠ ∞)
    (hD_mm : IsMajorityMinority loc M D)
    (hd : 4 * c < ({i : ι | loc i ∈ D}.ncard : ℝ)) :
    polsbyPopper D ≤
      8 * Real.pi * ((a + b) / b) *
        ((k : ℝ) / (Real.sqrt (({i : ι | loc i ∈ D}.ncard : ℝ) / c) - 2)) := by
  have hne : s ≠ 0 := hs.ne'
  have hinv_ne : s⁻¹ ≠ 0 := inv_ne_zero hne
  let S' : Set R2 := s⁻¹ • S
  let D' : Set R2 := s⁻¹ • D
  let loc' : ι → R2 := fun i ↦ s⁻¹ • loc i
  have hD'_eq : D = s • D' := by
    ext x
    rw [← inv_smul_mem_iff_mem_smul hne]
    simp [D', smul_mem_smul_set_iff₀ hinv_ne]
  have hpop_eq (A : Set R2) (Q : ι → Prop) :
      {i : ι | Q i ∧ loc' i ∈ A} = {i : ι | Q i ∧ loc i ∈ s • A} := by
    ext i; simp [loc', inv_smul_mem_iff_mem_smul hne]
  have htot_D : {i : ι | loc' i ∈ D'} = {i : ι | loc i ∈ D} := by
    ext i; simp [D', loc', smul_mem_smul_set_iff₀ hinv_ne]
  have hfr_eq : frontier D' = (Homeomorph.smulOfNeZero s⁻¹ hinv_ne) '' frontier D := by
    simpa [D'] using ((Homeomorph.smulOfNeZero s⁻¹ hinv_ne).image_frontier D).symm
  have hD'_jordan : TauCeti.IsJordanCurve (frontier D') := by
    rw [hfr_eq]
    exact hD_jordan.image_homeomorph (Homeomorph.smulOfNeZero s⁻¹ hinv_ne)
  have hD'_rect : μH[1] (frontier D') ≠ ∞ := by
    have hfr_smul : frontier D' = s⁻¹ • frontier D := by
      ext x; simp [hfr_eq, Homeomorph.smulOfNeZero, Set.mem_smul_set]
    rw [hfr_smul, Measure.hausdorffMeasure_smul₀ zero_le_one hinv_ne]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hD_rect
  have hD'_mm : IsMajorityMinority loc' M D' := by
    rw [isMajorityMinority_iff]
    have h1 : {i : ι | i ∉ M ∧ loc' i ∈ D'} = {i : ι | i ∉ M ∧ loc i ∈ D} := by
      rw [hpop_eq, ← hD'_eq]
    have h2 : {i : ι | i ∈ M ∧ loc' i ∈ D'} = {i : ι | i ∈ M ∧ loc i ∈ D} := by
      rw [hpop_eq, ← hD'_eq]
    rw [h1, h2]
    exact (isMajorityMinority_iff loc M D).1 hD_mm
  have hpp : polsbyPopper D = polsbyPopper D' := by
    rw [hD'_eq, polsbyPopper_smul hs]
  rw [hpp, ← htot_D]
  refine model_free hk ha hb hc S' loc' M ?_ ?_ ?_ (Set.smul_set_mono hDS) (hD_bdd.smul₀ s⁻¹)
    hD'_jordan hD'_rect hD'_mm (htot_D ▸ hd)
  · intro p
    rw [hpop_eq, ← scaledPrecinct_apply]
    exact h_min p
  · intro p hp
    have hpS : scaledPrecinctInterior s p ⊆ S := by
      rintro x ⟨y, hy, rfl⟩
      obtain ⟨z, hzS, hzy⟩ := hp hy
      have hsy : s • y = z := by rw [← hzy, smul_inv_smul₀ hne]
      dsimp only
      rwa [hsy]
    rw [hpop_eq, hpop_eq, ← scaledPrecinct_apply]
    exact h_maj p hpS
  · intro q
    have hq_eq : {i : ι | loc' i ∈ censusBlock k q} =
        {i : ι | loc i ∈ scaledCensusBlock s k q} := by
      ext i
      exact inv_smul_mem_iff_mem_smul hne (loc i) (censusBlock k q)
    rw [hq_eq]
    exact h_blk q

end Papers.arxiv_2408_05832
