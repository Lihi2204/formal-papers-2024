module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.ExtensionTheorem4
public import Papers.arxiv_2404_00078.GeneralTermination

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4 Reversed L-Surface Tower Examples 4.1 and 4.2 (`ex21`, `ex22`)

This module formalizes Examples 4.1 (`\label{ex21}`, `paper-ids-bcy.tex:1488–1517`) and 4.2
(`\label{ex22}`, `paper-ids-bcy.tex:1519–1548`) of Section 4 of `arXiv:2404.00078` (*Irreversible
and dissipative systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **Example 4.1 (`revHorizLTowerRegion`, `revHorizLTowerSystem`,
  `ex21_top_squares_subset_transientSet`, `ex21_transient_fraction_tendsto_one`)**: horizontally
  reversed L-surface with `m` extra top squares and barrier `B = [1 - b, 1)` (`0 < α < b < 1`); all
  `m + 1` upper squares lie in `transientSet`, and the transient area fraction tends to `1` as
  `m → ∞`.
- **Example 4.2 (`revVertLTowerRegion`, `revVertLTowerSystem`,
  `ex22_bottom_squares_subset_recurrentSet`, `ex22_transient_fraction_tendsto_zero`)**: vertically
  reversed L-surface with `m` extra bottom squares and barrier `B = [1 - b, 1)` (`0 < α < b < 1`,
  `Irrational α`); `transientSet` has area `1`, all `m + 1` bottom squares lie in `recurrentSet`
  (area `m + 2`), and the transient area fraction tends to `0` as `m → ∞`.

Example 4.3 (`\label{ex23}`, `paper-ids-bcy.tex:1550–1579`) is formalized in
`Papers.arxiv_2404_00078.TwoCopyRevLExample`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-! ### General Origami Street Helpers on Wall-Free Polysquare Regions -/

section PolysquareOrigamiHelpers

private lemma toOrigami_σa_snd_eq {R : Dynamics.PolysquareRegion} (c : R.squares) :
    (R.toOrigami.σa c).1.2 = c.1.2 := by
  change (if h : R.CanStepHoriz c.1 then (⟨(c.1.1 + 1, c.1.2), h.2.1⟩ : R.squares)
    else ⟨(R.horizMinX c.1 c.2, c.1.2), (R.mem_horizStreetXs_iff.mp
      (Finset.min'_mem (R.horizStreetXs c.1)
        (Dynamics.PolysquareRegion.horizStreetXs_nonempty c.2))).1⟩).1.2 = c.1.2
  split_ifs <;> rfl

private lemma toOrigami_σb_fst_eq {R : Dynamics.PolysquareRegion} (c : R.squares) :
    (R.toOrigami.σb c).1.1 = c.1.1 := by
  change (R.transposeEquiv.symm (R.transpose.horizNextCell (R.transposeEquiv c))).1.1 = c.1.1
  have h := toOrigami_σa_snd_eq (R.transposeEquiv c)
  exact h

private lemma toOrigami_σa_eq_self_of_unique_x {R : Dynamics.PolysquareRegion} (c : R.squares)
    (huniq : ∀ x : ℤ, (x, c.1.2) ∈ R.squares → x = c.1.1) :
    R.toOrigami.σa c = c := by
  let d := R.toOrigami.σa c
  have hd_snd : d.1.2 = c.1.2 := toOrigami_σa_snd_eq c
  have hd_mem : (d.1.1, c.1.2) ∈ R.squares := hd_snd ▸ d.2
  exact Subtype.ext (Prod.ext (huniq d.1.1 hd_mem) hd_snd)

private lemma toOrigami_σb_eq_self_of_unique_y {R : Dynamics.PolysquareRegion} (c : R.squares)
    (huniq : ∀ y : ℤ, (c.1.1, y) ∈ R.squares → y = c.1.2) :
    R.toOrigami.σb c = c := by
  let d := R.toOrigami.σb c
  have hd_fst : d.1.1 = c.1.1 := toOrigami_σb_fst_eq c
  have hd_mem : (c.1.1, d.1.2) ∈ R.squares := hd_fst ▸ d.2
  exact Subtype.ext (Prod.ext hd_fst (huniq d.1.2 hd_mem))

private lemma perm_apply_inv_self {Sq : Type*} (σ : Equiv.Perm Sq) (x : Sq) : σ (σ⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private lemma measurable_firstReturnTime {X : Type*} [MeasurableSpace X] {T : X → X}
    (hTm : Measurable T) {S : Set X} (hSm : MeasurableSet S) :
    Measurable (firstReturnTime T S) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have heq : firstReturnTime T S ⁻¹' {0} = (⋃ m : ℕ, T^[m + 1] ⁻¹' S)ᶜ := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun h0 m hm ↦ ?_, fun hno ↦ ?_⟩
      · have hpos := (Nat.sInf_mem (⟨m + 1, Nat.succ_pos m, hm⟩ :
          ({ n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S }).Nonempty)).1
        rw [← firstReturnTime_def, h0] at hpos; omega
      · have hemp : { n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S } = ∅ := by
          ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro hn1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn1)
          exact hno m
        rw [firstReturnTime_def, hemp, Nat.sInf_empty]
    rw [heq]; exact (MeasurableSet.iUnion fun m ↦ hSm.preimage (hTm.iterate (m + 1))).compl
  · have heq : firstReturnTime T S ⁻¹' {k} = (T^[k] ⁻¹' S) \ ⋃ m ∈ Ico 1 k, T^[m] ⁻¹' S := by
      ext p; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_iUnion, mem_Ico,
        not_exists]
      refine ⟨fun hfk ↦ ?_, fun ⟨hkp, hno⟩ ↦ le_antisymm (Nat.sInf_le ⟨hk, hkp⟩) ?_⟩
      · have hne : ({ n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S }).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [firstReturnTime_def, hemp, Nat.sInf_empty] at hfk; omega
        have hmem := Nat.sInf_mem hne; rw [← firstReturnTime_def, hfk] at hmem
        refine ⟨hmem.2, fun m ⟨hm1, hmk⟩ hmp ↦ ?_⟩
        have hle := Nat.sInf_le (s := { n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S }) ⟨hm1, hmp⟩
        rw [← firstReturnTime_def, hfk] at hle; omega
      · by_contra! hlt
        have hmem := Nat.sInf_mem (⟨k, hk, hkp⟩ : ({ n : ℕ | 1 ≤ n ∧ T^[n] p ∈ S }).Nonempty)
        exact hno _ ⟨hmem.1, hlt⟩ hmem.2
    rw [heq]; exact (hSm.preimage (hTm.iterate k)).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hSm.preimage (hTm.iterate m))

private lemma phaseMeasure_univ_eq_card {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    (P : DissipativeSystem Sq) :
    P.phaseMeasure univ = Fintype.card Sq := by
  rw [P.phaseMeasure_apply, Subtype.coe_image_univ, P.systemDomain_def, Measure.prod_prod,
    Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
    mul_one, mul_one]

end PolysquareOrigamiHelpers

/-! ### Example 4.1: Horizontally Reversed L-Surface Tower -/

section Example21

/-- Horizontally reversed L-surface with `m` extra atomic squares stacked above `(1, 1)`:
`(m + 3)` squares `{(0, 0)} ∪ {(1, j) | 0 ≤ j ≤ m + 1}` (`m = 0` is the `3`-square reversed
L-surface `{(0, 0), (1, 0), (1, 1)}`). -/
@[expose]
def revHorizLTowerRegion (m : ℕ) : Dynamics.PolysquareRegion where
  squares := insert (0, 0) ((Finset.range (m + 2)).image fun j : ℕ ↦ ((1 : ℤ), (j : ℤ)))
  horizWalls := ∅
  vertWalls := ∅

lemma mem_revHorizLTowerRegion_iff {m : ℕ} {c : ℤ × ℤ} :
    c ∈ (revHorizLTowerRegion m).squares ↔
      c = (0, 0) ∨ (c.1 = 1 ∧ 0 ≤ c.2 ∧ c.2 ≤ (m + 1 : ℤ)) := by
  simp only [revHorizLTowerRegion, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, Int.natCast_nonneg j, by omega⟩
  · rintro (rfl | ⟨hx, hy0, hym⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨c.2.toNat, by omega, Prod.ext hx.symm ?_⟩
      exact Int.toNat_of_nonneg hy0

lemma card_revHorizLTowerRegion (m : ℕ) :
    (revHorizLTowerRegion m).squares.card = m + 3 := by
  dsimp only [revHorizLTowerRegion]
  have hnot : ((0 : ℤ), (0 : ℤ)) ∉
      ((Finset.range (m + 2)).image fun j : ℕ ↦ ((1 : ℤ), (j : ℤ))) := by
    simp
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun i j h ↦ by simpa using h), Finset.card_range]

theorem isConnected_revHorizLTowerRegion (m : ℕ) :
    (revHorizLTowerRegion m).IsConnected := by
  have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ (revHorizLTowerRegion m).squares :=
    mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)
  refine Dynamics.PolysquareRegion.isConnected_of_star (c₀ := (1, 0)) h10_mem fun c hc ↦ ?_
  have hcol : ∀ k : ℕ, k ≤ m + 1 →
      Relation.ReflTransGen (revHorizLTowerRegion m).CanStep (1, 0) (1, (k : ℤ)) := by
    intro k hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine Relation.ReflTransGen.tail (ih (by omega)) (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
      · rw [Dynamics.PolysquareRegion.canStepVert_iff]
        exact ⟨mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, Int.natCast_nonneg k, by omega⟩),
          mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, by push_cast; omega⟩),
          Finset.notMem_empty _⟩
      · push_cast; rfl
  rcases mem_revHorizLTowerRegion_iff.mp hc with rfl | ⟨hx, hy0, hym⟩
  · refine Relation.ReflTransGen.single (Or.inr (Or.inl ⟨?_, rfl⟩))
    rw [Dynamics.PolysquareRegion.canStepHoriz_iff]
    exact ⟨mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl), h10_mem, Finset.notMem_empty _⟩
  · have hc_eq : c = (1, (c.2.toNat : ℤ)) := Prod.ext hx (Int.toNat_of_nonneg hy0).symm
    rw [hc_eq]
    exact hcol c.2.toNat (by omega)

private lemma revHorizL_σa_zero (m : ℕ) :
    (revHorizLTowerRegion m).toOrigami.σa ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩ =
      ⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ :=
  Dynamics.PolysquareRegion.toOrigami_σa_apply_of_canStepHoriz _
    (by
      rw [Dynamics.PolysquareRegion.canStepHoriz_iff]
      exact ⟨mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl),
        mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩),
        Finset.notMem_empty _⟩)

private lemma revHorizL_σa_one_zero (m : ℕ) :
    (revHorizLTowerRegion m).toOrigami.σa
        ⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ =
      ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩ := by
  let c₀ : (revHorizLTowerRegion m).squares :=
    ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩
  let c₁ : (revHorizLTowerRegion m).squares :=
    ⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩
  let d := (revHorizLTowerRegion m).toOrigami.σa c₁
  have hd_snd : d.1.2 = 0 := toOrigami_σa_snd_eq c₁
  rcases mem_revHorizLTowerRegion_iff.mp d.2 with hd0 | ⟨hdx, _, _⟩
  · exact Subtype.ext hd0
  · exfalso
    have hd_eq : d = c₁ := Subtype.ext (Prod.ext hdx hd_snd)
    have h01 : (revHorizLTowerRegion m).toOrigami.σa c₀ = d :=
      (revHorizL_σa_zero m).trans hd_eq.symm
    have hc_eq : c₀ = c₁ := (revHorizLTowerRegion m).toOrigami.σa.injective h01
    have h01_val : (0 : ℤ) = 1 := congrArg (fun s : (revHorizLTowerRegion m).squares ↦ s.1.1) hc_eq
    omega

private lemma revHorizL_σa_upper (m : ℕ) (c : (revHorizLTowerRegion m).squares)
    (hc : 1 ≤ c.1.2) : (revHorizLTowerRegion m).toOrigami.σa c = c :=
  toOrigami_σa_eq_self_of_unique_x c fun x hx ↦ by
    rcases mem_revHorizLTowerRegion_iff.mp hx with h0 | ⟨hx1, _, _⟩
    · have : c.1.2 = 0 := congrArg Prod.snd h0; omega
    · have hc1 : c.1.1 = 1 := by
        rcases mem_revHorizLTowerRegion_iff.mp c.2 with hc0 | ⟨h1, _, _⟩
        · have : c.1.2 = 0 := congrArg Prod.snd hc0; omega
        · exact h1
      exact hx1.trans hc1.symm

private lemma revHorizL_σb_zero (m : ℕ) :
    (revHorizLTowerRegion m).toOrigami.σb ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩ =
      ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩ :=
  toOrigami_σb_eq_self_of_unique_y _ fun y hy ↦ by
    rcases mem_revHorizLTowerRegion_iff.mp hy with h0 | ⟨h1, _, _⟩
    · exact congrArg Prod.snd h0
    · dsimp at h1; omega

private lemma revHorizL_σb_step (m : ℕ) (c : (revHorizLTowerRegion m).squares)
    (hx : c.1.1 = 1) (hy : c.1.2 < (m + 1 : ℤ)) :
    ((revHorizLTowerRegion m).toOrigami.σb c).1 = (1, c.1.2 + 1) := by
  have hy0 : 0 ≤ c.1.2 := by
    rcases mem_revHorizLTowerRegion_iff.mp c.2 with h0 | ⟨_, h0, _⟩
    · have : c.1.1 = 0 := congrArg Prod.fst h0; omega
    · exact h0
  have hstep : (revHorizLTowerRegion m).CanStepVert c.1 := by
    rw [Dynamics.PolysquareRegion.canStepVert_iff]
    exact ⟨c.2, mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨hx, by omega, by omega⟩),
      Finset.notMem_empty _⟩
  rw [Dynamics.PolysquareRegion.toOrigami_σb_apply_of_canStepVert c hstep]
  dsimp only
  rw [hx]

private lemma revHorizL_σb_top (m : ℕ) :
    (revHorizLTowerRegion m).toOrigami.σb
        ⟨(1, (m + 1 : ℤ)), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩ =
      ⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ := by
  let c_top : (revHorizLTowerRegion m).squares :=
    ⟨(1, (m + 1 : ℤ)), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩
  let d := (revHorizLTowerRegion m).toOrigami.σb c_top
  have hd_fst : d.1.1 = 1 := toOrigami_σb_fst_eq c_top
  rcases mem_revHorizLTowerRegion_iff.mp d.2 with hd0 | ⟨_, hd0, hdm⟩
  · have : d.1.1 = 0 := congrArg Prod.fst hd0; omega
  · by_cases hy0 : d.1.2 = 0
    · exact Subtype.ext (Prod.ext hd_fst hy0)
    · exfalso
      let c_prev : (revHorizLTowerRegion m).squares :=
        ⟨(1, d.1.2 - 1), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
      have hprev_eq : (revHorizLTowerRegion m).toOrigami.σb c_prev = d :=
        Subtype.ext ((revHorizL_σb_step m c_prev rfl (by dsimp [c_prev]; omega)).trans
          (Prod.ext hd_fst (by dsimp [c_prev]; ring)).symm)
      have h_eq : c_prev = c_top := (revHorizLTowerRegion m).toOrigami.σb.injective hprev_eq
      have : d.1.2 - 1 = (m + 1 : ℤ) :=
        congrArg (fun s : (revHorizLTowerRegion m).squares ↦ s.1.2) h_eq
      omega

/-- Example 4.1 dissipative system (`paper-ids-bcy.tex:1488–1517`): `revHorizLTowerRegion m` with
barrier `B = [1 - b, 1)` on the right vertical edge of `(0, 0)` jumping back to `(0, 0)`. -/
@[expose]
def revHorizLTowerSystem (m : ℕ) (b : ℝ) (_hb0 : 0 < b) (hb1 : b < 1) :
    DissipativeSystem (revHorizLTowerRegion m).squares :=
  DissipativeSystem.ofPolysquareRegion (revHorizLTowerRegion m)
    (isConnected_revHorizLTowerRegion m)
    ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩
    ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩
    (Dynamics.Origami.mem_horizStreet_self _ _)
    (fun h ↦ by
      have h1 := congrArg Subtype.val h
      rw [revHorizL_σa_zero m] at h1
      have h01 : (0 : ℤ) = 1 := congrArg Prod.fst h1
      omega)
    (Ico (1 - b) 1)
    (IsFiniteIntervalUnion.single ordConnected_Ico fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩)

lemma revHorizLTowerSystem_openBarrierSet_nonempty (m : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (revHorizLTowerSystem m b hb0 hb1).openBarrierSet.Nonempty := by
  refine ⟨1 - b / 2, ?_⟩
  rw [(revHorizLTowerSystem m b hb0 hb1).openBarrierSet_def]
  change 1 - b / 2 ∈ interior (Ico (1 - b) 1)
  rw [interior_Ico]
  exact ⟨by linarith, by linarith⟩

/-- **Example 4.1 (`\label{ex21}`, `paper-ids-bcy.tex:1488–1517`)**: for any `0 < α < b < 1` and
`m : ℕ`, every point of all `m + 1` upper atomic squares `(1, 1), ..., (1, m + 1)` (together with
the open upper triangle `1 - b < y - α * x` on `(1, 0)`) lies in the transient set
`(revHorizLTowerSystem m b hb0 hb1).transientSet α`, so
`(m + 1 : ℝ≥0∞) < (revHorizLTowerSystem m b hb0 hb1).phaseMeasure (transientSet α)`. -/
theorem ex21_top_squares_subset_transientSet (m : ℕ) {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) :
    let P := revHorizLTowerSystem m b hb0 hb1
    { p : P.SystemDomain |
        1 ≤ p.1.1.1.2 ∨ (p.1.1.1 = (1, 0) ∧ 1 - b < p.1.2.2 - α * p.1.2.1) } ⊆
      P.transientSet α ∧
    ((m + 1 : ℕ) : ℝ≥0∞) < P.phaseMeasure (P.transientSet α) := by
  intro P
  let U : Set P.SystemDomain :=
    { p | 1 ≤ p.1.1.1.2 ∨ (p.1.1.1 = (1, 0) ∧ 1 - b < p.1.2.2 - α * p.1.2.1) }
  have hU_open : IsOpen U := by
    rw [isOpen_systemDomain_iff]
    intro p hp
    have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
    rcases hp with hj1 | ⟨hc10, htri⟩
    · have hcx1 : p.1.1.1.1 = 1 := by
        rcases mem_revHorizLTowerRegion_iff.mp p.1.1.2 with h0 | ⟨hx1, _, _⟩
        · have : p.1.1.1.2 = 0 := congrArg Prod.snd h0; omega
        · exact hx1
      let r := min (1 / 2 : ℝ) ((b - α) / (2 * (1 + α)))
      have hr : 0 < r := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      refine ⟨r, hr, fun q hq ↦ ?_⟩
      rcases hq with ⟨hqc, _⟩ | ⟨_, _, hqc, hdist⟩ | ⟨_, _, _, hqc, _⟩
      · exact Or.inl (hqc ▸ hj1)
      · by_cases hj2 : 2 ≤ p.1.1.1.2
        · left
          let c_prev : (revHorizLTowerRegion m).squares :=
            ⟨(1, p.1.1.1.2 - 1), mem_revHorizLTowerRegion_iff.mpr
              (Or.inr ⟨rfl, by omega, by
                rcases mem_revHorizLTowerRegion_iff.mp p.1.1.2 with h0 | ⟨_, _, hm⟩
                · have : p.1.1.1.2 = 0 := congrArg Prod.snd h0; omega
                · omega⟩)⟩
          have hprev : P.origami.σb⁻¹ p.1.1 = c_prev := by
            apply P.origami.σb.injective
            rw [perm_apply_inv_self]
            refine Subtype.ext ?_
            exact (Prod.ext hcx1 (by dsimp [c_prev]; omega)).trans
              (revHorizL_σb_step m c_prev rfl (by
                rcases mem_revHorizLTowerRegion_iff.mp p.1.1.2 with h0 | ⟨_, _, hm⟩
                · have : p.1.1.1.2 = 0 := congrArg Prod.snd h0; omega
                · dsimp [c_prev]; omega)).symm
          rw [hqc, hprev]; dsimp [c_prev]; omega
        · have hj_eq1 : p.1.1.1.2 = 1 := by omega
          right
          let c_zero : (revHorizLTowerRegion m).squares :=
            ⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩
          have hprev0 : P.origami.σb⁻¹ p.1.1 = c_zero := by
            apply P.origami.σb.injective
            rw [perm_apply_inv_self]
            refine Subtype.ext ?_
            exact (Prod.ext hcx1 hj_eq1).trans
              (revHorizL_σb_step m c_zero rfl (by dsimp [c_zero]; positivity)).symm
          refine ⟨by rw [hqc, hprev0], ?_⟩
          have hdy : |q.1.2.2 - 1| < r := (le_max_right _ _).trans_lt hdist
          have hqy : 1 - r < q.1.2.2 := by linarith [(abs_lt.mp hdy).1]
          have hqd := DissipativeSystem.mem_systemDomain_iff.mp q.2
          have hr_le : r ≤ (b - α) / (2 * (1 + α)) := min_le_right _ _
          have hr_lt : r < b - α := by
            have hdiv : (b - α) / (2 * (1 + α)) < b - α :=
              div_lt_self (by linarith) (by linarith)
            linarith
          nlinarith [hqd.2.1]
      · left
        have hfix : P.origami.σa⁻¹ p.1.1 = p.1.1 := by
          apply P.origami.σa.injective
          rw [perm_apply_inv_self]
          exact (revHorizL_σa_upper m p.1.1 hj1).symm
        rw [hqc, hfix]; exact hj1
    · let gap := (p.1.2.2 - α * p.1.2.1) - (1 - b)
      have hgap : 0 < gap := sub_pos.mpr htri
      let r := gap / (2 * (1 + α))
      have hr : 0 < r := div_pos hgap (by positivity)
      refine ⟨r, hr, fun q hq ↦ ?_⟩
      rcases hq with ⟨hqc, hdist⟩ | ⟨_, hy0, _⟩ | ⟨hx0, _, hnotB, _⟩
      · right
        refine ⟨(congrArg Subtype.val hqc).trans hc10, ?_⟩
        have hdx : |q.1.2.1 - p.1.2.1| < r := (le_max_left _ _).trans_lt hdist
        have hdy : |q.1.2.2 - p.1.2.2| < r := (le_max_right _ _).trans_lt hdist
        have hr_mul : (1 + α) * r = gap / 2 := by
          dsimp only [r]; field_simp [show (1 + α : ℝ) ≠ 0 by positivity]
        have hdiff : |(q.1.2.2 - α * q.1.2.1) - (p.1.2.2 - α * p.1.2.1)| < gap / 2 := by
          rw [show (q.1.2.2 - α * q.1.2.1) - (p.1.2.2 - α * p.1.2.1) =
            (q.1.2.2 - p.1.2.2) - α * (q.1.2.1 - p.1.2.1) by ring]
          refine ((abs_sub _ _).trans_lt ?_).trans_eq hr_mul
          rw [abs_mul, abs_of_pos hα0]; nlinarith
        linarith [(abs_lt.mp hdiff).1]
      · exfalso
        rw [hy0] at htri
        nlinarith [hp_dom.1]
      · exfalso
        refine hnotB ⟨Subtype.ext (hc10.trans ?_), ?_⟩
        · exact (congrArg Subtype.val (revHorizL_σa_zero m)).symm
        · rw [hx0, mul_zero, sub_zero] at htri
          change p.1.2.2 ∈ closure (Ico (1 - b) 1)
          rw [closure_Ico (by linarith : (1 - b : ℝ) ≠ 1)]
          exact ⟨htri.le, hp_dom.2.2.2.le⟩
  let SafeEdge : Set ((revHorizLTowerRegion m).squares × ℝ) :=
    { q | q.1.1 = (0, 0) ∨ (q.1.1 = (1, 0) ∧ q.2 ≤ 1 - b) }
  have hSafe_inv : ∀ {q : (revHorizLTowerRegion m).squares × ℝ}, q.2 ∈ Ico 0 1 → q ∈ SafeEdge →
      P.dissipativeEdgeMap α q ∈ SafeEdge := by
    intro ⟨c, y⟩ hy hq
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, DissipativeSystem.edgeTarget_def]
    dsimp only at hy hq ⊢
    rcases hq with hc00 | ⟨hc10, hyle⟩
    · have hc_eq : c = ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩ := Subtype.ext hc00
      have hσb_pow : ∀ k : ℕ, (P.origami.σb ^ k) c = c := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hc_eq]
          exact revHorizL_σb_zero m
      rw [hσb_pow]
      by_cases hyB : Int.fract (y + α) ∈ P.barrierSet
      · rw [ite_eq_left ⟨hc_eq, hyB⟩]; exact Or.inl rfl
      · rw [ite_eq_right fun h ↦ hyB h.2]
        right
        have hσa_c : (P.origami.σa c).1 = (1, 0) := by
          rw [hc_eq]; exact congrArg Subtype.val (revHorizL_σa_zero m)
        have hnot_Ico : Int.fract (y + α) ∉ Ico (1 - b) 1 := hyB
        have hlt : Int.fract (y + α) < 1 - b := by
          by_contra! hge
          exact hnot_Ico ⟨hge, Int.fract_lt_one _⟩
        exact ⟨hσa_c, hlt.le⟩
    · have hy_sum_lt : y + α < 1 := by linarith
      have hfl0 : ⌊y + α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hy.1], hy_sum_lt⟩
      rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply]
      have hne_bar : c ≠ P.barrierSquare := fun h ↦ by
        have h1 : (1 : ℤ) = 0 := by
          have h2 : c.1 = (0, 0) := congrArg Subtype.val h
          rw [hc10] at h2
          exact congrArg Prod.fst h2
        omega
      rw [ite_eq_right fun h ↦ hne_bar h.1]
      left
      have hc_eq : c = ⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr
          (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ := Subtype.ext hc10
      rw [hc_eq]; exact congrArg Subtype.val (revHorizL_σa_one_zero m)
  have hstep_outside : ∀ {q : (revHorizLTowerRegion m).squares × ℝ}, q.2 ∈ Ico 0 1 → q ∉ SafeEdge →
      P.dissipativeEdgeMap α q ∉ SafeEdge →
      ((P.dissipativeEdgeMap α q).1.1.2 : ℝ) + (P.dissipativeEdgeMap α q).2 =
        (q.1.1.2 : ℝ) + q.2 + α := by
    intro ⟨c, y⟩ hy hnot1 hnot2
    dsimp only at hy
    have hc1 : c.1.1 = 1 ∧ 0 ≤ c.1.2 ∧ c.1.2 ≤ (m + 1 : ℤ) := by
      rcases mem_revHorizLTowerRegion_iff.mp c.2 with hc00 | h
      · exact (hnot1 (Or.inl hc00)).elim
      · exact h
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, DissipativeSystem.edgeTarget_def]
      at hnot2 ⊢
    dsimp only at hnot2 ⊢
    by_cases hlt1 : y + α < 1
    · have hfl0 : ⌊y + α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hy.1], hlt1⟩
      have hfr0 : Int.fract (y + α) = y + α := Int.fract_eq_self.mpr ⟨by linarith [hy.1], hlt1⟩
      rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hfr0] at hnot2 ⊢
      have hne_bar : c ≠ P.barrierSquare := fun h ↦ by
        have : c.1.1 = 0 := congrArg (fun s : (revHorizLTowerRegion m).squares ↦ s.1.1) h
        omega
      rw [ite_eq_right fun h ↦ hne_bar h.1] at hnot2 ⊢
      by_cases hy0 : c.1.2 = 0
      · exfalso
        have hc10 : c = ⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr
            (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ := Subtype.ext (Prod.ext hc1.1 hy0)
        refine hnot2 (Or.inl ?_)
        rw [hc10]; exact congrArg Subtype.val (revHorizL_σa_one_zero m)
      · have hj1 : 1 ≤ c.1.2 := by omega
        have hfix : P.origami.σa c = c := revHorizL_σa_upper m c hj1
        rw [hfix]; ring
    · push Not at hlt1
      have hlt2 : y + α < 2 := by linarith [hy.2]
      have hfl1 : ⌊y + α⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hfr1 : Int.fract (y + α) = y + α - 1 := by rw [Int.fract, hfl1]; push_cast; ring
      rw [hfl1, show (1 : ℤ).toNat = 1 from rfl, pow_one, hfr1] at hnot2 ⊢
      by_cases htop : c.1.2 = (m + 1 : ℤ)
      · exfalso
        have hctop : c = ⟨(1, (m + 1 : ℤ)), mem_revHorizLTowerRegion_iff.mpr
            (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩ := Subtype.ext (Prod.ext hc1.1 htop)
        have hσb_c : P.origami.σb c = ⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr
            (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ := by
          rw [hctop]
          exact revHorizL_σb_top m
        rw [hσb_c] at hnot2
        have hne_bar : (⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr
            (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ : (revHorizLTowerRegion m).squares) ≠
              P.barrierSquare :=
          fun h ↦ by
            have : (1 : ℤ) = 0 := congrArg (fun s : (revHorizLTowerRegion m).squares ↦ s.1.1) h
            omega
        rw [ite_eq_right fun h ↦ hne_bar h.1] at hnot2
        have hσa_10 : P.origami.σa (⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr
            (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ : (revHorizLTowerRegion m).squares) =
            ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩ :=
          revHorizL_σa_one_zero m
        rw [hσa_10] at hnot2
        exact hnot2 (Or.inl rfl)
      · have hlt_m : c.1.2 < (m + 1 : ℤ) := by omega
        have hσb_val : (P.origami.σb c).1 = (1, c.1.2 + 1) :=
          revHorizL_σb_step m c hc1.1 hlt_m
        have hne_bar : P.origami.σb c ≠ P.barrierSquare := fun h ↦ by
          have : (P.origami.σb c).1.1 = 0 :=
            congrArg (fun s : (revHorizLTowerRegion m).squares ↦ s.1.1) h
          rw [hσb_val] at this; omega
        rw [ite_eq_right fun h ↦ hne_bar h.1]
        have hfix : P.origami.σa (P.origami.σb c) = P.origami.σb c :=
          revHorizL_σa_upper m (P.origami.σb c) (by rw [hσb_val]; dsimp; omega)
        rw [hfix, hσb_val]; dsimp; push_cast; ring
  let N_esc : ℕ := ⌈((m + 2 : ℕ) : ℝ) / α⌉₊ + 1
  have hSafe_after : ∀ (q₀ : (revHorizLTowerRegion m).squares × ℝ), q₀.2 ∈ Ico 0 1 →
      ∀ k ≥ N_esc, (P.dissipativeEdgeMap α)^[k] q₀ ∈ SafeEdge := by
    intro q₀ hq₀ k hk
    have h_at_N : (P.dissipativeEdgeMap α)^[N_esc] q₀ ∈ SafeEdge := by
      by_contra hnotN
      have hnot_all : ∀ r ≤ N_esc, (P.dissipativeEdgeMap α)^[r] q₀ ∉ SafeEdge := by
        intro r hr hmem_r
        have hstay : ∀ d : ℕ, (P.dissipativeEdgeMap α)^[d + r] q₀ ∈ SafeEdge := by
          intro d; induction d with
          | zero => simpa using hmem_r
          | succ d ih =>
            rw [Nat.succ_add, Function.iterate_succ_apply']
            exact hSafe_inv (by
              cases d + r with
              | zero => exact hq₀
              | succ s =>
                rw [Function.iterate_succ_apply', DissipativeSystem.dissipativeEdgeMap_def,
                  edgeMapWith_def]
                exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) ih
        have := hstay (N_esc - r)
        rw [Nat.sub_add_cancel hr] at this
        exact hnotN this
      have hheight : ∀ r ≤ N_esc,
          (((P.dissipativeEdgeMap α)^[r] q₀).1.1.2 : ℝ) + ((P.dissipativeEdgeMap α)^[r] q₀).2 =
            (q₀.1.1.2 : ℝ) + q₀.2 + (r : ℝ) * α := by
        intro r hr; induction r with
        | zero => simp
        | succ r ih =>
          have hqr_Ico : ((P.dissipativeEdgeMap α)^[r] q₀).2 ∈ Ico 0 1 := by
            cases r with
            | zero => exact hq₀
            | succ s =>
              rw [Function.iterate_succ_apply', DissipativeSystem.dissipativeEdgeMap_def,
                edgeMapWith_def]
              exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          rw [Function.iterate_succ_apply',
            hstep_outside hqr_Ico (hnot_all r (by omega))
              (by have h := hnot_all (r + 1) hr; rwa [Function.iterate_succ_apply'] at h),
            ih (by omega), Nat.cast_add, Nat.cast_one]
          ring
      have htop_eq := hheight N_esc le_rfl
      have hq₀_nn : 0 ≤ (q₀.1.1.2 : ℝ) + q₀.2 := by
        rcases mem_revHorizLTowerRegion_iff.mp q₀.1.2 with h0 | ⟨_, hy0, _⟩
        · have : q₀.1.1.2 = 0 := congrArg Prod.snd h0
          rw [this]; simpa using hq₀.1
        · have : (0 : ℝ) ≤ (q₀.1.1.2 : ℝ) := by exact_mod_cast hy0
          linarith [hq₀.1]
      have hqN_lt : (((P.dissipativeEdgeMap α)^[N_esc] q₀).1.1.2 : ℝ) +
          ((P.dissipativeEdgeMap α)^[N_esc] q₀).2 < ((m + 2 : ℕ) : ℝ) := by
        have hIco : ((P.dissipativeEdgeMap α)^[N_esc] q₀).2 ∈ Ico 0 1 := by
          cases hN : N_esc with
          | zero => dsimp [N_esc] at hN; omega
          | succ s =>
            rw [Function.iterate_succ_apply', DissipativeSystem.dissipativeEdgeMap_def,
              edgeMapWith_def]
            exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        rcases mem_revHorizLTowerRegion_iff.mp ((P.dissipativeEdgeMap α)^[N_esc] q₀).1.2 with
          h0 | ⟨_, _, hym⟩
        · have : ((P.dissipativeEdgeMap α)^[N_esc] q₀).1.1.2 = 0 := congrArg Prod.snd h0
          rw [this]; push_cast; linarith [hIco.2]
        · have : (((P.dissipativeEdgeMap α)^[N_esc] q₀).1.1.2 : ℝ) ≤ (m + 1 : ℝ) := by
            exact_mod_cast hym
          push_cast; linarith [hIco.2]
      have hN_gt : ((m + 2 : ℕ) : ℝ) < (N_esc : ℝ) * α := by
        have hceil := Nat.le_ceil (((m + 2 : ℕ) : ℝ) / α)
        have hlt : (((m + 2 : ℕ) : ℝ) / α) < (N_esc : ℝ) := by
          dsimp only [N_esc]
          push_cast at hceil ⊢
          linarith
        exact (div_lt_iff₀ hα0).mp hlt
      linarith
    have hstay : ∀ d : ℕ, (P.dissipativeEdgeMap α)^[d + N_esc] q₀ ∈ SafeEdge := by
      intro d; induction d with
      | zero => simpa using h_at_N
      | succ d ih =>
        rw [Nat.succ_add, Function.iterate_succ_apply']
        exact hSafe_inv (by
          cases d + N_esc with
          | zero => exact hq₀
          | succ s =>
            rw [Function.iterate_succ_apply', DissipativeSystem.dissipativeEdgeMap_def,
              edgeMapWith_def]
            exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) ih
    have := hstay (k - N_esc)
    rwa [Nat.sub_add_cancel hk] at this
  have hsub_tr : U ⊆ P.transientSet α := by
    intro p hpU
    rw [DissipativeSystem.mem_transientSet_iff, DissipativeSystem.isWanderingPoint_def]
    let sq := √(1 + α ^ 2)
    have hsq : 0 < sq := Real.sqrt_pos.mpr (by positivity)
    refine ⟨U, hU_open, hpU, ((N_esc + 2 : ℕ) : ℝ) * sq, by positivity, fun t ht ht_gt ↦ ?_⟩
    refine disjoint_left.mpr fun p' hp'U ⟨q, _, hqp'⟩ ↦ ?_
    have hqd := DissipativeSystem.mem_systemDomain_iff.mp q.2
    have hh_gt : ((N_esc + 2 : ℕ) : ℝ) < t / sq := (lt_div_iff₀ hsq).mpr ht_gt
    have hnot_lt1 : ¬ (q.1.2.1 + t / sq < 1) := by push_cast at hh_gt; linarith [hqd.1]
    have hfl_ge : N_esc + 1 ≤ ⌊q.1.2.1 + t / sq⌋.toNat := by
      have h1 : ((N_esc + 2 : ℕ) : ℤ) ≤ ⌊q.1.2.1 + t / sq⌋ :=
        Int.le_floor.mpr (by push_cast at hh_gt ⊢; linarith [hqd.1])
      omega
    have hp'_val : p'.1 = flowWithHoriz P.origami P.edgeTarget α (t / sq) q.1 := by
      rw [← hqp', P.coe_dissipativeFlowDom, P.dissipativeFlow_def, flowWithTime_def]
    rw [flowWithHoriz_def, ite_eq_right hnot_lt1] at hp'_val
    let y₁_tot := q.1.2.2 + α * (1 - q.1.2.1)
    let startEdge : (revHorizLTowerRegion m).squares × ℝ :=
      (P.edgeTarget ((P.origami.σb ^ ⌊y₁_tot⌋.toNat) q.1.1) (Int.fract y₁_tot), Int.fract y₁_tot)
    let k_it := ⌊q.1.2.1 + t / sq⌋.toNat - 1
    have hk_ge : N_esc ≤ k_it := by dsimp only [k_it]; omega
    let after := (P.dissipativeEdgeMap α)^[k_it] startEdge
    have hafter_safe : after ∈ SafeEdge :=
      hSafe_after startEdge ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ k_it hk_ge
    have hafter_Ico : after.2 ∈ Ico 0 1 := by
      cases hk0 : k_it with
      | zero =>
        dsimp only [after]; rw [hk0]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      | succ s =>
        dsimp only [after]; rw [hk0, Function.iterate_succ_apply',
          DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    let x' := Int.fract (q.1.2.1 + t / sq)
    have hx' : x' ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    change p'.1 = ((P.origami.σb ^ ⌊after.2 + α * x'⌋.toNat) after.1, x',
      Int.fract (after.2 + α * x')) at hp'_val
    rcases hafter_safe with hc00 | ⟨hc10, hyle⟩
    · have hc_eq : after.1 = ⟨(0, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inl rfl)⟩ :=
        Subtype.ext hc00
      have hσb_pow : ∀ r : ℕ, (P.origami.σb ^ r) after.1 = after.1 := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hc_eq]
          exact revHorizL_σb_zero m
      have hp'_c : p'.1.1.1 = (0, 0) := by
        rw [hp'_val]; dsimp only; rw [hσb_pow, hc00]
      rcases hp'U with hj1 | ⟨h10, _⟩
      · rw [hp'_c] at hj1; omega
      · rw [hp'_c] at h10
        have : (0 : ℤ) = 1 := congrArg Prod.fst h10
        omega
    · have hsum_lt1 : after.2 + α * x' < 1 := by nlinarith [hx'.1, hx'.2]
      have hfl0 : ⌊after.2 + α * x'⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by nlinarith [hafter_Ico.1, hx'.1], hsum_lt1⟩
      have hfr0 : Int.fract (after.2 + α * x') = after.2 + α * x' :=
        Int.fract_eq_self.mpr ⟨by nlinarith [hafter_Ico.1, hx'.1], hsum_lt1⟩
      rw [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hfr0] at hp'_val
      rcases hp'U with hj1 | ⟨_, htri⟩
      · rw [hp'_val, hc10] at hj1; omega
      · rw [hp'_val] at htri; dsimp only at htri; linarith
  refine ⟨hsub_tr, ?_⟩
  let Upper : Set P.SystemDomain := { p | 1 ≤ p.1.1.1.2 }
  let Tri : Set P.SystemDomain :=
    { p | p.1.1.1 = (1, 0) ∧ 1 - b < p.1.2.2 - α * p.1.2.1 }
  have hUpper_m : MeasurableSet Upper := by
    have hm_c : Measurable (fun p : P.SystemDomain ↦ p.1.1) :=
      measurable_fst.comp measurable_subtype_coe
    exact ((measurable_of_countable fun c : (revHorizLTowerRegion m).squares ↦ c.1.2).comp hm_c)
      (measurableSet_Ici : MeasurableSet (Ici (1 : ℤ)))
  have hTri_o : IsOpen Tri := by
    rw [isOpen_systemDomain_iff]
    intro p hp
    obtain ⟨r, hr, hsub⟩ := (isOpen_systemDomain_iff.mp hU_open) p (Or.inr hp)
    refine ⟨r, hr, fun q hq ↦ ?_⟩
    have hsub_q := hsub hq
    rcases hq with ⟨hqc, _⟩ | ⟨_, hy0, _⟩ | ⟨hx0, _, hnotB, _⟩
    · rcases hsub_q with hj1 | h2
      · rw [hqc, hp.1] at hj1; omega
      · exact h2
    · exfalso
      have hp_tri : 1 - b < p.1.2.2 - α * p.1.2.1 := hp.2
      rw [hy0] at hp_tri
      nlinarith [(DissipativeSystem.mem_systemDomain_iff.mp p.2).1]
    · exfalso
      refine hnotB ⟨Subtype.ext (hp.1.trans ?_), ?_⟩
      · exact (congrArg Subtype.val (revHorizL_σa_zero m)).symm
      · have hp_tri : 1 - b < p.1.2.2 - α * p.1.2.1 := hp.2
        rw [hx0, mul_zero, sub_zero] at hp_tri
        change p.1.2.2 ∈ closure (Ico (1 - b) 1)
        rw [closure_Ico (by linarith : (1 - b : ℝ) ≠ 1)]
        exact ⟨hp_tri.le, (DissipativeSystem.mem_systemDomain_iff.mp p.2).2.2.2.le⟩
  have hTri_ne : Tri.Nonempty := by
    let x₀ : ℝ := 1 / 2
    let y₀ : ℝ := 1 - (b - α) / 4
    have hy₀_Ico : y₀ ∈ Ico 0 1 := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
    refine ⟨⟨(⟨(1, 0), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩,
      x₀, y₀), DissipativeSystem.mem_systemDomain_iff.mpr
        ⟨by norm_num, by norm_num, hy₀_Ico.1, hy₀_Ico.2⟩⟩, rfl, ?_⟩
    dsimp [x₀, y₀]; linarith
  have hTri_pos : 0 < P.phaseMeasure Tri := phaseMeasure_pos_of_isOpen_nonempty hTri_o hTri_ne
  have hdisj : Disjoint Upper Tri := disjoint_left.mpr fun p hp1 hp2 ↦ by
    change 1 ≤ p.1.1.1.2 at hp1
    change p.1.1.1 = (1, 0) ∧ _ at hp2
    rw [hp2.1] at hp1; omega
  have hUpper_meas : P.phaseMeasure Upper = ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [P.phaseMeasure_apply]
    let S_up : Finset (revHorizLTowerRegion m).squares := Finset.univ.filter fun c ↦ 1 ≤ c.1.2
    have himg : Subtype.val '' Upper =
        (S_up : Set (revHorizLTowerRegion m).squares) ×ˢ (Ico 0 1 ×ˢ Ico 0 1) := by
      ext ⟨c, x, y⟩
      simp only [Upper, S_up, mem_image, Subtype.exists, DissipativeSystem.mem_systemDomain_iff,
        mem_ofPred_eq, mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_Ico]
      exact ⟨fun ⟨_, hdom, hc, heq⟩ ↦ by
          rcases Prod.mk.inj heq with ⟨rfl, hxy⟩
          rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
          exact ⟨hc, ⟨hdom.1, hdom.2.1⟩, ⟨hdom.2.2.1, hdom.2.2.2⟩⟩,
        fun ⟨hc, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦ ⟨(c, x, y), ⟨hx0, hx1, hy0, hy1⟩, hc, rfl⟩⟩
    rw [himg, Measure.prod_prod, Measure.count_apply_finset, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
    have hcard_up : S_up.card = m + 1 := by
      let f : Fin (m + 1) → (revHorizLTowerRegion m).squares := fun k ↦
        ⟨(1, (k.1 + 1 : ℤ)), mem_revHorizLTowerRegion_iff.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
      have hmap : S_up = Finset.univ.image f := by
        ext c; simp only [S_up, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun hc1 ↦ ?_, ?_⟩
        · rcases mem_revHorizLTowerRegion_iff.mp c.2 with hc0 | ⟨hcx, _, hcm⟩
          · have : c.1.2 = 0 := congrArg Prod.snd hc0; omega
          · refine ⟨⟨(c.1.2 - 1).toNat, by omega⟩, Subtype.ext (Prod.ext hcx.symm ?_)⟩
            dsimp [f]; omega
        · rintro ⟨k, rfl⟩; dsimp [f]; omega
      rw [hmap, Finset.card_image_of_injective _ fun i j hij ↦ by
        have h1 := congrArg (fun s : (revHorizLTowerRegion m).squares ↦ s.1.2) hij
        dsimp [f] at h1; exact Fin.ext (by omega), Finset.card_fin]
    rw [hcard_up]
  calc ((m + 1 : ℕ) : ℝ≥0∞)
      = P.phaseMeasure Upper + 0 := by rw [hUpper_meas, add_zero]
    _ < P.phaseMeasure Upper + P.phaseMeasure Tri :=
      ENNReal.add_lt_add_left (hUpper_meas ▸ ENNReal.natCast_ne_top (m + 1)) hTri_pos
    _ = P.phaseMeasure (Upper ∪ Tri) :=
      (measure_union hdisj (measurableSet_of_isOpen_systemDomain hTri_o)).symm
    _ ≤ P.phaseMeasure (P.transientSet α) := measure_mono hsub_tr

/-- **Example 4.1 asymptotic transient dominance (`paper-ids-bcy.tex:1496–1500`)**: for any
`0 < α < b < 1`, the ratio of `phaseMeasure (transientSet α)` to total surface area `m + 3`
converges to `1` as `m → ∞`. -/
theorem ex21_transient_fraction_tendsto_one {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) :
    Tendsto (fun m : ℕ ↦
      ((revHorizLTowerSystem m b hb0 hb1).phaseMeasure
        ((revHorizLTowerSystem m b hb0 hb1).transientSet α)).toReal / ((m + 3 : ℕ) : ℝ))
      atTop (𝓝 1) := by
  have hlo_lim : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h_eq : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) =
        fun m : ℕ ↦ 1 - 2 / ((m : ℝ) + 3) := funext fun m ↦ by
      have hpos : ((m : ℝ) + 3) ≠ 0 := by positivity
      push_cast; field_simp [hpos]; ring
    rw [h_eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
    (fun m ↦ ?_) (fun m ↦ ?_)
  · let P := revHorizLTowerSystem m b hb0 hb1
    have hlt := (ex21_top_squares_subset_transientSet m hb0 hb1 hα0 hαb).2
    have hfin : P.phaseMeasure (P.transientSet α) ≠ ∞ := by
      refine ((measure_mono (subset_univ _)).trans_lt ?_).ne
      rw [phaseMeasure_univ_eq_card P, Fintype.card_coe, card_revHorizLTowerRegion m]
      exact ENNReal.natCast_lt_top _
    have hle_real : ((m + 1 : ℕ) : ℝ) ≤ (P.phaseMeasure (P.transientSet α)).toReal := by
      have h1 := (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) hfin).mpr hlt.le
      rwa [ENNReal.toReal_natCast] at h1
    exact div_le_div_of_nonneg_right hle_real (by positivity)
  · let P := revHorizLTowerSystem m b hb0 hb1
    have hle_univ : P.phaseMeasure (P.transientSet α) ≤ ((m + 3 : ℕ) : ℝ≥0∞) := by
      calc P.phaseMeasure (P.transientSet α)
          ≤ P.phaseMeasure univ := measure_mono (subset_univ _)
        _ = ((m + 3 : ℕ) : ℝ≥0∞) := by
          rw [phaseMeasure_univ_eq_card P, Fintype.card_coe, card_revHorizLTowerRegion m]
    have hle_real : (P.phaseMeasure (P.transientSet α)).toReal ≤ ((m + 3 : ℕ) : ℝ) := by
      have hfin : P.phaseMeasure (P.transientSet α) ≠ ∞ :=
        (hle_univ.trans_lt (ENNReal.natCast_lt_top _)).ne
      have h1 := (ENNReal.toReal_le_toReal hfin (ENNReal.natCast_ne_top _)).mpr hle_univ
      rwa [ENNReal.toReal_natCast] at h1
    exact (div_le_one (by positivity : (0 : ℝ) < ((m + 3 : ℕ) : ℝ))).mpr hle_real

end Example21

/-! ### Example 4.2: Vertically Reversed L-Surface Tower -/

section Example22

/-- Vertically reversed L-surface with `m` extra atomic squares below `(0, m)`:
`(m + 3)` squares `{(1, m + 1)} ∪ {(0, j) | 0 ≤ j ≤ m + 1}` (`m = 0` is the `3`-square vertically
reversed L-surface `{(0, 0), (0, 1), (1, 1)}`). -/
@[expose]
def revVertLTowerRegion (m : ℕ) : Dynamics.PolysquareRegion where
  squares := insert (1, (m + 1 : ℤ)) ((Finset.range (m + 2)).image fun j : ℕ ↦ ((0 : ℤ), (j : ℤ)))
  horizWalls := ∅
  vertWalls := ∅

lemma mem_revVertLTowerRegion_iff {m : ℕ} {c : ℤ × ℤ} :
    c ∈ (revVertLTowerRegion m).squares ↔
      c = (1, (m + 1 : ℤ)) ∨ (c.1 = 0 ∧ 0 ≤ c.2 ∧ c.2 ≤ (m + 1 : ℤ)) := by
  simp only [revVertLTowerRegion, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, Int.natCast_nonneg j, by omega⟩
  · rintro (rfl | ⟨hx, hy0, hym⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨c.2.toNat, by omega, Prod.ext hx.symm ?_⟩
      exact Int.toNat_of_nonneg hy0

lemma card_revVertLTowerRegion (m : ℕ) :
    (revVertLTowerRegion m).squares.card = m + 3 := by
  dsimp only [revVertLTowerRegion]
  have hnot : ((1 : ℤ), (m + 1 : ℤ)) ∉
      ((Finset.range (m + 2)).image fun j : ℕ ↦ ((0 : ℤ), (j : ℤ))) := by
    simp
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun i j h ↦ by simpa using h), Finset.card_range]

theorem isConnected_revVertLTowerRegion (m : ℕ) :
    (revVertLTowerRegion m).IsConnected := by
  have h00_mem : ((0 : ℤ), (0 : ℤ)) ∈ (revVertLTowerRegion m).squares :=
    mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)
  have hcol : ∀ k : ℕ, k ≤ m + 1 →
      Relation.ReflTransGen (revVertLTowerRegion m).CanStep (0, 0) (0, (k : ℤ)) := by
    intro k hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine Relation.ReflTransGen.tail (ih (by omega)) (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
      · rw [Dynamics.PolysquareRegion.canStepVert_iff]
        exact ⟨mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, Int.natCast_nonneg k, by omega⟩),
          mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, by push_cast; omega⟩),
          Finset.notMem_empty _⟩
      · push_cast; rfl
  refine Dynamics.PolysquareRegion.isConnected_of_star (c₀ := (0, 0)) h00_mem fun c hc ↦ ?_
  rcases mem_revVertLTowerRegion_iff.mp hc with rfl | ⟨hx, hy0, hym⟩
  · refine Relation.ReflTransGen.tail (hcol (m + 1) le_rfl) (Or.inl ⟨?_, ?_⟩)
    · rw [Dynamics.PolysquareRegion.canStepHoriz_iff]
      exact ⟨mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, by push_cast; omega⟩),
        mem_revVertLTowerRegion_iff.mpr (Or.inl (by push_cast; rfl)), Finset.notMem_empty _⟩
    · push_cast; rfl
  · have hc_eq : c = (0, (c.2.toNat : ℤ)) := Prod.ext hx (Int.toNat_of_nonneg hy0).symm
    rw [hc_eq]
    exact hcol c.2.toNat (by omega)

private lemma revVertL_σa_top_zero (m : ℕ) :
    (revVertLTowerRegion m).toOrigami.σa
        ⟨(0, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩ =
      ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ :=
  Dynamics.PolysquareRegion.toOrigami_σa_apply_of_canStepHoriz _
    (by
      rw [Dynamics.PolysquareRegion.canStepHoriz_iff]
      exact ⟨mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩),
        mem_revVertLTowerRegion_iff.mpr (Or.inl rfl), Finset.notMem_empty _⟩)

private lemma revVertL_σa_top_one (m : ℕ) :
    (revVertLTowerRegion m).toOrigami.σa
        ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ =
      ⟨(0, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr
        (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩ := by
  let c₀ : (revVertLTowerRegion m).squares :=
    ⟨(0, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩
  let c₁ : (revVertLTowerRegion m).squares :=
    ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩
  let d := (revVertLTowerRegion m).toOrigami.σa c₁
  have hd_snd : d.1.2 = (m + 1 : ℤ) := toOrigami_σa_snd_eq c₁
  rcases mem_revVertLTowerRegion_iff.mp d.2 with hd1 | ⟨hdx, _, _⟩
  · exfalso
    have hd_eq : d = c₁ := Subtype.ext hd1
    have h01 : (revVertLTowerRegion m).toOrigami.σa c₀ = d :=
      (revVertL_σa_top_zero m).trans hd_eq.symm
    have hc_eq : c₀ = c₁ := (revVertLTowerRegion m).toOrigami.σa.injective h01
    have h01_val : (0 : ℤ) = 1 := congrArg (fun s : (revVertLTowerRegion m).squares ↦ s.1.1) hc_eq
    omega
  · exact Subtype.ext (Prod.ext hdx hd_snd)

private lemma revVertL_σa_lower (m : ℕ) (c : (revVertLTowerRegion m).squares)
    (hc : c.1.2 ≤ (m : ℤ)) : (revVertLTowerRegion m).toOrigami.σa c = c :=
  toOrigami_σa_eq_self_of_unique_x c fun x hx ↦ by
    rcases mem_revVertLTowerRegion_iff.mp hx with h1 | ⟨hx0, _, _⟩
    · have : c.1.2 = (m + 1 : ℤ) := congrArg Prod.snd h1; omega
    · rcases mem_revVertLTowerRegion_iff.mp c.2 with hc1 | ⟨hc0, _, _⟩
      · have : c.1.2 = (m + 1 : ℤ) := congrArg Prod.snd hc1; omega
      · exact hx0.trans hc0.symm

private lemma revVertL_σb_top_one (m : ℕ) :
    (revVertLTowerRegion m).toOrigami.σb
        ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ =
      ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ :=
  toOrigami_σb_eq_self_of_unique_y _ fun y hy ↦ by
    rcases mem_revVertLTowerRegion_iff.mp hy with h1 | ⟨h0, _, _⟩
    · exact congrArg Prod.snd h1
    · dsimp at h0; omega

private lemma revVertL_σb_step (m : ℕ) (c : (revVertLTowerRegion m).squares)
    (hx : c.1.1 = 0) (hy : c.1.2 < (m + 1 : ℤ)) :
    ((revVertLTowerRegion m).toOrigami.σb c).1 = (0, c.1.2 + 1) := by
  have hy0 : 0 ≤ c.1.2 := by
    rcases mem_revVertLTowerRegion_iff.mp c.2 with h1 | ⟨_, h0, _⟩
    · have : c.1.1 = 1 := congrArg Prod.fst h1; omega
    · exact h0
  have hstep : (revVertLTowerRegion m).CanStepVert c.1 := by
    rw [Dynamics.PolysquareRegion.canStepVert_iff]
    exact ⟨c.2, mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨hx, by omega, by omega⟩),
      Finset.notMem_empty _⟩
  rw [Dynamics.PolysquareRegion.toOrigami_σb_apply_of_canStepVert c hstep]
  dsimp only
  rw [hx]

private lemma revVertL_σb_top_zero (m : ℕ) :
    (revVertLTowerRegion m).toOrigami.σb
        ⟨(0, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩ =
      ⟨(0, 0), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, le_rfl, by positivity⟩)⟩ := by
  let c_top : (revVertLTowerRegion m).squares :=
    ⟨(0, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩
  let d := (revVertLTowerRegion m).toOrigami.σb c_top
  have hd_fst : d.1.1 = 0 := toOrigami_σb_fst_eq c_top
  rcases mem_revVertLTowerRegion_iff.mp d.2 with hd1 | ⟨_, hd0, hdm⟩
  · have : d.1.1 = 1 := congrArg Prod.fst hd1; omega
  · by_cases hy0 : d.1.2 = 0
    · exact Subtype.ext (Prod.ext hd_fst hy0)
    · exfalso
      let c_prev : (revVertLTowerRegion m).squares :=
        ⟨(0, d.1.2 - 1), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
      have hprev_eq : (revVertLTowerRegion m).toOrigami.σb c_prev = d :=
        Subtype.ext ((revVertL_σb_step m c_prev rfl (by dsimp [c_prev]; omega)).trans
          (Prod.ext hd_fst (by dsimp [c_prev]; ring)).symm)
      have h_eq : c_prev = c_top := (revVertLTowerRegion m).toOrigami.σb.injective hprev_eq
      have : d.1.2 - 1 = (m + 1 : ℤ) :=
        congrArg (fun s : (revVertLTowerRegion m).squares ↦ s.1.2) h_eq
      omega

/-- Example 4.2 dissipative system (`paper-ids-bcy.tex:1519–1548`): `revVertLTowerRegion m` with
barrier `B = [1 - b, 1)` on the vertical edge separating `(0, m + 1)` and `(1, m + 1)`, jumping
back to `(0, m + 1)`. -/
@[expose]
def revVertLTowerSystem (m : ℕ) (b : ℝ) (_hb0 : 0 < b) (hb1 : b < 1) :
    DissipativeSystem (revVertLTowerRegion m).squares :=
  DissipativeSystem.ofPolysquareRegion (revVertLTowerRegion m)
    (isConnected_revVertLTowerRegion m)
    ⟨(0, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩
    ⟨(0, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩
    (Dynamics.Origami.mem_horizStreet_self _ _)
    (fun h ↦ by
      have h1 := congrArg Subtype.val h
      rw [revVertL_σa_top_zero m] at h1
      have h01 : (0 : ℤ) = 1 := congrArg Prod.fst h1
      omega)
    (Ico (1 - b) 1)
    (IsFiniteIntervalUnion.single ordConnected_Ico fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩)

lemma revVertLTowerSystem_openBarrierSet_nonempty (m : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (revVertLTowerSystem m b hb0 hb1).openBarrierSet.Nonempty := by
  refine ⟨1 - b / 2, ?_⟩
  rw [(revVertLTowerSystem m b hb0 hb1).openBarrierSet_def]
  change 1 - b / 2 ∈ interior (Ico (1 - b) 1)
  rw [interior_Ico]
  exact ⟨by linarith, by linarith⟩

private lemma revVertL_σb_top_one_pow (m : ℕ) (r : ℕ) :
    ((revVertLTowerRegion m).toOrigami.σb ^ r)
        ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ =
      ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; exact revVertL_σb_top_one m

private lemma ex22_bal_empty (m : ℕ) {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) (hα : Irrational α) :
    let P := revVertLTowerSystem m b hb0 hb1
    yCoord ((inducedAB P α) '' edgeSetA P ∩ edgeSetA P) ∩
      yCoord ((inducedAB P α) '' edgeSetA P ∩ edgeSetB P) = ∅ := by
  intro P
  have hne := revVertLTowerSystem_openBarrierSet_nonempty m hb0 hb1
  let cA : (revVertLTowerRegion m).squares := P.jumpTargetSquare
  let cB : (revVertLTowerRegion m).squares := P.origami.σa P.barrierSquare
  have hcB_val : cB = ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ :=
    revVertL_σa_top_zero m
  have hσa_cB : P.origami.σa cB = cA := by rw [hcB_val]; exact revVertL_σa_top_one m
  have hσa_cA : P.origami.σa cA = cB := rfl
  have hσb_inv_cB_pow : ∀ r : ℕ, (P.origami.σb ^ r)⁻¹ cB = cB := fun r ↦ by
    apply (P.origami.σb ^ r).injective
    rw [perm_apply_inv_self, hcB_val]; exact (revVertL_σb_top_one_pow m r).symm
  ext y
  simp only [mem_inter_iff, yCoord_def, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨qA, ⟨⟨a₁, ha₁A, ha₁_eq⟩, hqA_A⟩, rfl⟩ ⟨qB, ⟨⟨a₂, ha₂A, ha₂_eq⟩, hqB_B⟩, hyB_eq⟩
  have hqA_pair : qA = (cA, qA.2) := Prod.ext (mem_edgeSetA_iff.mp hqA_A).1 rfl
  have hqB_pair : qB = (cB, qA.2) := Prod.ext (mem_edgeSetB_iff.mp hqB_B).1 hyB_eq
  have hy_bar : qA.2 ∈ Ico (1 - b) 1 := (mem_edgeSetA_iff.mp hqA_A).2
  obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
  have hback_no_AB : ∀ (a : (revVertLTowerRegion m).squares × ℝ)
      (q : (revVertLTowerRegion m).squares × ℝ),
      a ∈ edgeSetA P → inducedAB P α a = q →
      (∀ s : ℕ, 1 ≤ s → s < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) a →
        (origamiEdgeInv P.origami α)^[s] q ∉ edgeSetAB P) ∧
      (origamiEdgeInv P.origami α)^[
        firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) a] q = a := by
    intro a q ha h_eq
    let n := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) a
    have ha_Ico : a.2 ∈ Ico 0 1 := (edgeSetAB_subset_Ico P (edgeSetA_subset_edgeSetAB P ha)).2
    have hret := mem_returnLevelSet_iff.mp (mem_returnLevelSet_firstReturnTime
      (edgeSetA_subset_edgeSetAB P ha) ⟨_, (hfwd a ha_Ico).1, (hfwd a ha_Ico).2.2⟩)
    have hinv_cancel : ∀ k ≤ n,
        (origamiEdgeInv P.origami α)^[k] ((origamiEdgeMap P.origami α)^[n] a) =
          (origamiEdgeMap P.origami α)^[n - k] a := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (by omega),
          show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply',
          origamiEdgeInv_origamiEdgeMap P.origami α]
        cases n - (k + 1) with
        | zero => exact ha_Ico
        | succ r =>
          rw [Function.iterate_succ_apply', origamiEdgeMap_def]
          exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [← h_eq, inducedAB_def]
    refine ⟨fun s hs1 hslt ↦ ?_, by simpa using hinv_cancel n le_rfl⟩
    rw [hinv_cancel s hslt.le]
    exact hret.2.2.2 (n - s) (by omega) (by omega)
  obtain ⟨hno₁, hhit₁⟩ := hback_no_AB a₁ qA ha₁A ha₁_eq
  obtain ⟨hno₂, hhit₂⟩ := hback_no_AB a₂ qB ha₂A ha₂_eq
  let k_fl : ℕ := ⌊qA.2 / α⌋.toNat
  have hk_fl_bounds : 0 ≤ qA.2 - (k_fl : ℝ) * α ∧ qA.2 - (k_fl : ℝ) * α < α := by
    have hnn : 0 ≤ ⌊qA.2 / α⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith [hy_bar.1]) hα0.le)
    have hcast : (k_fl : ℝ) = (⌊qA.2 / α⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    have hlt_fl := (div_lt_iff₀ hα0).mp (Int.lt_floor_add_one (qA.2 / α))
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hα0).mp (Int.floor_le (qA.2 / α))), by linarith⟩
  have hswap_step : ∀ {y : ℝ}, α ≤ y → y < 1 →
      origamiEdgeInv P.origami α (cA, y) = (cB, y - α) ∧
      origamiEdgeInv P.origami α (cB, y) = (cA, y - α) := by
    intro y hyα hy1
    have hfl0 : ⌊y - α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    have hfr0 : Int.fract (y - α) = y - α := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hinvA : P.origami.σa⁻¹ cA = cB := by
      apply P.origami.σa.injective; rw [perm_apply_inv_self, hσa_cB]
    have hinvB : P.origami.σa⁻¹ cB = cA := by
      apply P.origami.σa.injective; rw [perm_apply_inv_self, hσa_cA]
    simp only [origamiEdgeInv_def, hfl0, neg_zero, Int.toNat_zero, pow_zero, inv_one,
      Equiv.Perm.one_apply, hfr0, hinvA, hinvB, and_self]
  have hiter_swap : ∀ j ≤ k_fl,
      (((origamiEdgeInv P.origami α)^[j] qA = (cA, qA.2 - (j : ℝ) * α) ∧
        (origamiEdgeInv P.origami α)^[j] qB = (cB, qA.2 - (j : ℝ) * α)) ∨
       ((origamiEdgeInv P.origami α)^[j] qA = (cB, qA.2 - (j : ℝ) * α) ∧
        (origamiEdgeInv P.origami α)^[j] qB = (cA, qA.2 - (j : ℝ) * α))) := by
    intro j hj; induction j with
    | zero =>
      left
      rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Nat.cast_zero, zero_mul,
        sub_zero]
      exact ⟨hqA_pair, hqB_pair⟩
    | succ j ih =>
      have hyj_ge : α ≤ qA.2 - (j : ℝ) * α := by
        have hle : (j : ℝ) + 1 ≤ (k_fl : ℝ) := by exact_mod_cast hj
        nlinarith [hk_fl_bounds.1]
      have hyj_lt1 : qA.2 - (j : ℝ) * α < 1 := by
        have : 0 ≤ (j : ℝ) * α := by positivity
        linarith [hy_bar.2]
      have hst := hswap_step hyj_ge hyj_lt1
      have hsub_eq : qA.2 - (j : ℝ) * α - α = qA.2 - ((j + 1 : ℕ) : ℝ) * α := by
        push_cast; ring
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        rw [Function.iterate_succ_apply', h1, hst.1, Function.iterate_succ_apply', h2, hst.2,
          hsub_eq]
        exact ⟨rfl, rfl⟩
      · left
        rw [Function.iterate_succ_apply', h1, hst.2, Function.iterate_succ_apply', h2, hst.1,
          hsub_eq]
        exact ⟨rfl, rfl⟩
  have hkill (a : (revVertLTowerRegion m).squares × ℝ) (q : (revVertLTowerRegion m).squares × ℝ)
      (ha : a ∈ edgeSetA P)
      (hno : ∀ t : ℕ, 1 ≤ t →
        t < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) a →
        (origamiEdgeInv P.origami α)^[t] q ∉ edgeSetAB P)
      (hhit : (origamiEdgeInv P.origami α)^[
        firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) a] q = a)
      {s : ℕ} (hs1 : 1 ≤ s)
      (hmiss : ∀ t : ℕ, 1 ≤ t → t < s → (origamiEdgeInv P.origami α)^[t] q ∉ edgeSetAB P)
      (hmB : (origamiEdgeInv P.origami α)^[s] q ∈ edgeSetB P) : False := by
    let n := firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) a
    rcases lt_trichotomy s n with hlt | heq | hgt
    · exact hno s hs1 hlt (edgeSetB_subset_edgeSetAB P hmB)
    · rw [heq, hhit] at hmB
      exact disjoint_left.mp (disjoint_edgeSetA_edgeSetB P) ha hmB
    · have hn1 : 1 ≤ n :=
        (hfwd a (edgeSetAB_subset_Ico P (edgeSetA_subset_edgeSetAB P ha)).2).1
      exact hmiss n hn1 hgt (hhit ▸ edgeSetA_subset_edgeSetAB P ha)
  by_cases hhit_early : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k_fl ∧ qA.2 - (j : ℝ) * α ∈ Ico (1 - b) 1
  · classical
    let j₀ := Nat.find hhit_early
    obtain ⟨hj₀1, hj₀_le, hj₀_mem⟩ := Nat.find_spec hhit_early
    have hmiss_before : ∀ t : ℕ, 1 ≤ t → t < j₀ →
        (origamiEdgeInv P.origami α)^[t] qA ∉ edgeSetAB P ∧
        (origamiEdgeInv P.origami α)^[t] qB ∉ edgeSetAB P := by
      intro t ht1 ht_lt
      have hnot_bar : qA.2 - (t : ℝ) * α ∉ Ico (1 - b) 1 := fun hm ↦
        Nat.find_min hhit_early ht_lt ⟨ht1, ht_lt.le.trans hj₀_le, hm⟩
      rcases hiter_swap t (ht_lt.le.trans hj₀_le) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨fun hm ↦ hnot_bar (by have hm2 := (mem_edgeSetAB_iff.mp hm).2; rwa [h1] at hm2),
          fun hm ↦ hnot_bar (by have hm2 := (mem_edgeSetAB_iff.mp hm).2; rwa [h2] at hm2)⟩
    rcases hiter_swap j₀ hj₀_le with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hkill a₂ qB ha₂A hno₂ hhit₂ hj₀1 (fun t ht1 htl ↦ (hmiss_before t ht1 htl).2)
        (by rw [h2]; exact mem_edgeSetB_iff.mpr ⟨rfl, hj₀_mem⟩)
    · exact hkill a₁ qA ha₁A hno₁ hhit₁ hj₀1 (fun t ht1 htl ↦ (hmiss_before t ht1 htl).1)
        (by rw [h1]; exact mem_edgeSetB_iff.mpr ⟨rfl, hj₀_mem⟩)
  · push Not at hhit_early
    have hmiss_k : ∀ t : ℕ, 1 ≤ t → t ≤ k_fl →
        (origamiEdgeInv P.origami α)^[t] qA ∉ edgeSetAB P ∧
        (origamiEdgeInv P.origami α)^[t] qB ∉ edgeSetAB P := by
      intro t ht1 htle
      rcases hiter_swap t htle with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨fun hm ↦ hhit_early t ht1 htle
            (by have hm2 := (mem_edgeSetAB_iff.mp hm).2; rwa [h1] at hm2),
          fun hm ↦ hhit_early t ht1 htle
            (by have hm2 := (mem_edgeSetAB_iff.mp hm).2; rwa [h2] at hm2)⟩
    let r := qA.2 - (k_fl : ℝ) * α
    have hr_step : origamiEdgeInv P.origami α (cA, r) ∈ edgeSetB P := by
      have hfl_m1 : ⌊r - α⌋ = -1 := Int.floor_eq_iff.mpr
        ⟨by norm_num; linarith [hk_fl_bounds.1, hb1],
         by norm_num; linarith [hk_fl_bounds.2]⟩
      have hfr_r : Int.fract (r - α) = r + 1 - α := by
        rw [Int.fract, hfl_m1]; push_cast; ring
      have hinvA : P.origami.σa⁻¹ cA = cB := by
        apply P.origami.σa.injective; rw [perm_apply_inv_self, hσa_cB]
      rw [origamiEdgeInv_def, hinvA, hfl_m1, hσb_inv_cB_pow, hfr_r]
      exact mem_edgeSetB_iff.mpr ⟨rfl, by linarith [hk_fl_bounds.1, hαb],
        by linarith [hk_fl_bounds.2]⟩
    rcases hiter_swap k_fl le_rfl with ⟨h1, _⟩ | ⟨_, h2⟩
    · refine hkill a₁ qA ha₁A hno₁ hhit₁ (Nat.succ_pos k_fl)
        (fun t ht1 htl ↦ (hmiss_k t ht1 (Nat.lt_succ_iff.mp htl)).1) ?_
      rw [Function.iterate_succ_apply', h1]; exact hr_step
    · refine hkill a₂ qB ha₂A hno₂ hhit₂ (Nat.succ_pos k_fl)
        (fun t ht1 htl ↦ (hmiss_k t ht1 (Nat.lt_succ_iff.mp htl)).2) ?_
      rw [Function.iterate_succ_apply', h2]; exact hr_step

private lemma ex22_B_orbit_top (m : ℕ) {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) (hα : Irrational α) :
    let P := revVertLTowerSystem m b hb0 hb1
    ∀ {q₀ : (revVertLTowerRegion m).squares × ℝ}, q₀ ∈ edgeSetB P →
      ∀ j < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q₀,
        ((origamiEdgeMap P.origami α)^[j] q₀).1 = P.origami.σa P.barrierSquare ∨
          (((origamiEdgeMap P.origami α)^[j] q₀).1 = P.jumpTargetSquare ∧
            ((origamiEdgeMap P.origami α)^[j] q₀).2 < 1 - b) := by
  intro P q₀ hq₀ j hj
  have hne := revVertLTowerSystem_openBarrierSet_nonempty m hb0 hb1
  let cA : (revVertLTowerRegion m).squares := P.jumpTargetSquare
  let cB : (revVertLTowerRegion m).squares := P.origami.σa P.barrierSquare
  have hcB_val : cB = ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ :=
    revVertL_σa_top_zero m
  have hσa_cB : P.origami.σa cB = cA := by rw [hcB_val]; exact revVertL_σa_top_one m
  induction j with
  | zero => exact Or.inl (mem_edgeSetB_iff.mp hq₀).1
  | succ j ih =>
    obtain ⟨_, _, hfwd, _⟩ := exists_uniform_return_bound_edgeSetAB P hα0 hα hne
    have hq₀_Ico : q₀.2 ∈ Ico 0 1 := (edgeSetAB_subset_Ico P (edgeSetB_subset_edgeSetAB P hq₀)).2
    have hret := mem_returnLevelSet_iff.mp (mem_returnLevelSet_firstReturnTime
      (edgeSetB_subset_edgeSetAB P hq₀) ⟨_, (hfwd q₀ hq₀_Ico).1, (hfwd q₀ hq₀_Ico).2.2⟩)
    have hnot_AB : (origamiEdgeMap P.origami α)^[j + 1] q₀ ∉ edgeSetAB P :=
      hret.2.2.2 (j + 1) (Nat.succ_pos j) hj
    have hqj_Ico : ((origamiEdgeMap P.origami α)^[j] q₀).2 ∈ Ico 0 1 := by
      cases j with
      | zero => exact hq₀_Ico
      | succ r =>
        rw [Function.iterate_succ_apply', origamiEdgeMap_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rcases ih (by omega) with hc_B | ⟨hc_A, hy_lt⟩
    · right
      have hstep_c : ((origamiEdgeMap P.origami α)^[j + 1] q₀).1 = cA := by
        rw [Function.iterate_succ_apply', origamiEdgeMap_def, hc_B]
        change P.origami.σa (((revVertLTowerRegion m).toOrigami.σb ^ _) cB) = cA
        rw [hcB_val, revVertL_σb_top_one_pow m, ← hcB_val, hσa_cB]
      have hy_step_Ico : ((origamiEdgeMap P.origami α)^[j + 1] q₀).2 ∈ Ico 0 1 := by
        rw [Function.iterate_succ_apply', origamiEdgeMap_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      refine ⟨hstep_c, ?_⟩
      by_contra! hge
      exact hnot_AB (edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr
        ⟨hstep_c, hge, hy_step_Ico.2⟩))
    · left
      have hfl0 : ⌊((origamiEdgeMap P.origami α)^[j] q₀).2 + α⌋ = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨by linarith [hqj_Ico.1], by linarith⟩
      rw [Function.iterate_succ_apply', origamiEdgeMap_def, hc_A, hfl0, Int.toNat_zero,
        pow_zero, Equiv.Perm.one_apply]; rfl

private lemma ex22_U_bot_disj (m : ℕ) {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) (hα : Irrational α) :
    let P := revVertLTowerSystem m b hb0 hb1
    Disjoint ({ p : P.SystemDomain | (p.1.1.1.1 = 0 ∧ p.1.1.1.2 ≤ (m : ℤ)) ∨
        (p.1.1 = P.jumpTargetSquare ∧ 0 < p.1.2.1 ∧ 1 - b + α < p.1.2.2) })
      (firstReturnStrip P α (edgeSetB P)) := by
  intro P
  let cA : (revVertLTowerRegion m).squares := P.jumpTargetSquare
  let cB : (revVertLTowerRegion m).squares := P.origami.σa P.barrierSquare
  have hcA_val : cA = ⟨(0, (m + 1 : ℤ)),
      mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩ := rfl
  have hcB_val : cB = ⟨(1, (m + 1 : ℤ)), mem_revVertLTowerRegion_iff.mpr (Or.inl rfl)⟩ :=
    revVertL_σa_top_zero m
  have hσb_cB_pow : ∀ r : ℕ, (P.origami.σb ^ r) cB = cB := fun r ↦ by
    rw [hcB_val]; exact revVertL_σb_top_one_pow m r
  refine disjoint_left.mpr fun p hpU hpB ↦ ?_
  rw [mem_firstReturnStrip_iff] at hpB
  obtain ⟨q₀, ⟨hq₀B, _⟩, h, hh0, hlt, hp_eq⟩ := hpB
  have hk_lt : ⌊h⌋.toNat < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q₀ := by
    have hfl_nn : 0 ≤ ⌊h⌋ := Int.floor_nonneg.mpr hh0
    have hfl_lt : ⌊h⌋ < (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q₀ : ℤ) :=
      Int.floor_lt.mpr hlt
    omega
  have hq₀_Ico : q₀.2 ∈ Ico 0 1 := (edgeSetAB_subset_Ico P (edgeSetB_subset_edgeSetAB P hq₀B)).2
  have hflow_step : ∀ r : ℕ, ∀ x' ∈ Ico (0 : ℝ) 1,
      flowWithHoriz P.origami (fun c _ ↦ P.origami.σa c) α ((r : ℝ) + x') (q₀.1, 0, q₀.2) =
        let qr := (origamiEdgeMap P.origami α)^[r] q₀
        ((P.origami.σb ^ ⌊qr.2 + α * x'⌋.toNat) qr.1, x', Int.fract (qr.2 + α * x')) := by
    intro r x' hx'
    cases r with
    | zero =>
      rw [Nat.cast_zero, zero_add, flowWithHoriz_def, zero_add, ite_eq_left hx'.2,
        Function.iterate_zero_apply]
    | succ r =>
      have hnot : ¬ ((0 : ℝ) + (((r + 1 : ℕ) : ℝ) + x') < 1) := by push_cast; linarith [hx'.1]
      have hfl_eq : ⌊(0 : ℝ) + (((r + 1 : ℕ) : ℝ) + x')⌋.toNat = r + 1 := by
        rw [zero_add, show ((r + 1 : ℕ) : ℝ) + x' = x' + ((r + 1 : ℤ) : ℝ) by push_cast; ring,
          Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hx', zero_add]
        omega
      have hfr_eq : Int.fract ((0 : ℝ) + (((r + 1 : ℕ) : ℝ) + x')) = x' := by
        rw [zero_add, show ((r + 1 : ℕ) : ℝ) + x' = x' + ((r + 1 : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr hx']
      have hed : edgeMapWith P.origami (fun c _ ↦ P.origami.σa c) α =
          origamiEdgeMap P.origami α := by
        ext ⟨c, y⟩ <;> simp [edgeMapWith_def, origamiEdgeMap_def]
      rw [flowWithHoriz_def, ite_eq_right hnot]; dsimp only
      rw [sub_zero, mul_one, hfl_eq, Nat.add_sub_cancel, hfr_eq, hed]
      have hstart : (P.origami.σa ((P.origami.σb ^ ⌊q₀.2 + α⌋.toNat) q₀.1),
          Int.fract (q₀.2 + α)) = origamiEdgeMap P.origami α q₀ := by rw [origamiEdgeMap_def]
      rw [hstart, ← Function.iterate_succ_apply]
  have hh_split : h = (⌊h⌋.toNat : ℝ) + Int.fract h := by
    rw [show (⌊h⌋.toNat : ℝ) = (⌊h⌋ : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hh0)]
    exact (Int.floor_add_fract h).symm
  rw [hh_split, hflow_step ⌊h⌋.toNat (Int.fract h) ⟨Int.fract_nonneg h, Int.fract_lt_one h⟩]
    at hp_eq
  let qr := (origamiEdgeMap P.origami α)^[⌊h⌋.toNat] q₀
  have hqr_Ico : qr.2 ∈ Ico 0 1 := by
    cases hk : ⌊h⌋.toNat with
    | zero => dsimp only [qr]; rw [hk]; exact hq₀_Ico
    | succ s =>
      dsimp only [qr]; rw [hk, Function.iterate_succ_apply', origamiEdgeMap_def]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rcases ex22_B_orbit_top m hb0 hb1 hα0 hαb hα hq₀B ⌊h⌋.toNat hk_lt with hqr_B | ⟨hqr_A, hqr_y⟩
  · have hp_c : p.1.1 = cB := by
      have h1 := congrArg Prod.fst hp_eq
      dsimp only at h1; rw [h1, hqr_B, hσb_cB_pow]
    rcases hpU with ⟨hx0, _⟩ | ⟨hcA_p, _⟩
    · rw [hp_c, hcB_val] at hx0; dsimp at hx0; omega
    · exact P.distinctVertEdge (hcA_p.symm.trans hp_c)
  · have hsum_lt : qr.2 + α * Int.fract h < 1 - b + α := by
      nlinarith [Int.fract_nonneg h, Int.fract_lt_one h]
    have hsum_lt1 : qr.2 + α * Int.fract h < 1 := by linarith
    have hfl0 : ⌊qr.2 + α * Int.fract h⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by nlinarith [hqr_Ico.1, Int.fract_nonneg h], hsum_lt1⟩
    have hfr0 : Int.fract (qr.2 + α * Int.fract h) = qr.2 + α * Int.fract h :=
      Int.fract_eq_self.mpr ⟨by nlinarith [hqr_Ico.1, Int.fract_nonneg h], hsum_lt1⟩
    have hp_c : p.1.1 = cA := by
      have h1 := congrArg Prod.fst hp_eq
      dsimp only at h1; rwa [hfl0, Int.toNat_zero, pow_zero, Equiv.Perm.one_apply, hqr_A] at h1
    have hp_y : p.1.2.2 = qr.2 + α * Int.fract h := by
      have h1 := congrArg (fun z : P.PhaseSpace ↦ z.2.2) hp_eq
      dsimp only at h1; rwa [hfr0] at h1
    rcases hpU with ⟨_, hle_m⟩ | ⟨_, _, hy_gt⟩
    · rw [hp_c, hcA_val] at hle_m; dsimp at hle_m; omega
    · rw [hp_y] at hy_gt; linarith

private lemma ex22_U_bot_open (m : ℕ) {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) :
    let P := revVertLTowerSystem m b hb0 hb1
    IsOpen ({ p : P.SystemDomain | (p.1.1.1.1 = 0 ∧ p.1.1.1.2 ≤ (m : ℤ)) ∨
        (p.1.1 = P.jumpTargetSquare ∧ 0 < p.1.2.1 ∧ 1 - b + α < p.1.2.2) }) := by
  intro P
  let cA : (revVertLTowerRegion m).squares := P.jumpTargetSquare
  have hcA_val : cA = ⟨(0, (m + 1 : ℤ)),
      mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by positivity, le_rfl⟩)⟩ := rfl
  rw [isOpen_systemDomain_iff]; intro p hp
  rcases hp with ⟨hx0, hle_m⟩ | ⟨hcA_p, hpx_pos, hpy_gt⟩
  · refine ⟨if hx_pos : 0 < p.1.2.1 then min p.1.2.1 ((b - α) / 2) else (b - α) / 2,
      by split_ifs with hx_pos <;> positivity, fun q hq ↦ ?_⟩
    rcases hq with ⟨hqc, _⟩ | ⟨hx_pos, _, hqc, hdist⟩ | ⟨_, _, _, hqc, _⟩
    · exact Or.inl ⟨(congrArg (fun s : (revVertLTowerRegion m).squares ↦ s.1.1) hqc).trans hx0,
        hqc ▸ hle_m⟩
    · simp only [hx_pos, ↓reduceDIte] at hdist
      by_cases hy_pos : 1 ≤ p.1.1.1.2
      · left
        let c_prev : (revVertLTowerRegion m).squares :=
          ⟨(0, p.1.1.1.2 - 1), mem_revVertLTowerRegion_iff.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
        have hprev : P.origami.σb⁻¹ p.1.1 = c_prev := by
          apply P.origami.σb.injective; rw [perm_apply_inv_self]
          exact Subtype.ext ((Prod.ext hx0 (by dsimp [c_prev]; omega)).trans
            (revVertL_σb_step m c_prev rfl (by dsimp [c_prev]; omega)).symm)
        rw [hqc, hprev]; exact ⟨rfl, by dsimp [c_prev]; omega⟩
      · have hy_zero : p.1.1.1.2 = 0 := by
          rcases mem_revVertLTowerRegion_iff.mp p.1.1.2 with h1 | ⟨_, hy0, _⟩
          · have : p.1.1.1.1 = 1 := congrArg Prod.fst h1; omega
          · omega
        right
        have hprev_top : P.origami.σb⁻¹ p.1.1 = cA := by
          apply P.origami.σb.injective; rw [perm_apply_inv_self, hcA_val]
          exact (Subtype.ext (Prod.ext hx0 hy_zero)).trans (revVertL_σb_top_zero m).symm
        have hdx : |q.1.2.1 - p.1.2.1| < min p.1.2.1 ((b - α) / 2) :=
          (le_max_left _ _).trans_lt hdist
        have hdy : |q.1.2.2 - 1| < min p.1.2.1 ((b - α) / 2) := (le_max_right _ _).trans_lt hdist
        exact ⟨hqc.trans hprev_top, by linarith [(abs_lt.mp hdx).1, min_le_left p.1.2.1 ((b -
          α) / 2)],
          by linarith [(abs_lt.mp hdy).1, min_le_right p.1.2.1 ((b - α) / 2)]⟩
    · left
      have hfix : P.origami.σa⁻¹ p.1.1 = p.1.1 := by
        apply P.origami.σa.injective; rw [perm_apply_inv_self]
        exact (revVertL_σa_lower m p.1.1 hle_m).symm
      rw [hqc, hfix]; exact ⟨hx0, hle_m⟩
  · let r := min p.1.2.1 ((p.1.2.2 - (1 - b + α)) / 2)
    refine ⟨r, lt_min hpx_pos (by linarith), fun q hq ↦ ?_⟩
    rcases hq with ⟨hqc, hdist⟩ | ⟨_, hy0, _⟩ | ⟨hx0, _⟩
    · right
      have hdx : |q.1.2.1 - p.1.2.1| < r := (le_max_left _ _).trans_lt hdist
      have hdy : |q.1.2.2 - p.1.2.2| < r := (le_max_right _ _).trans_lt hdist
      exact ⟨hqc.trans hcA_p,
        by linarith [(abs_lt.mp hdx).1, min_le_left p.1.2.1 ((p.1.2.2 - (1 - b + α)) / 2)],
        by linarith [(abs_lt.mp hdy).1, min_le_right p.1.2.1 ((p.1.2.2 - (1 - b + α)) / 2)]⟩
    · exfalso; rw [hy0] at hpy_gt; linarith
    · exfalso; linarith

private lemma ex22_firstReturnStrip_edgeSetB_le_one (m : ℕ) {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) (hα : Irrational α) :
    let P := revVertLTowerSystem m b hb0 hb1
    P.phaseMeasure (firstReturnStrip P α (edgeSetB P)) ≤ 1 := by
  intro P
  have hne := revVertLTowerSystem_openBarrierSet_nonempty m hb0 hb1
  let cB : (revVertLTowerRegion m).squares := P.origami.σa P.barrierSquare
  rw [phaseMeasure_firstReturnStrip_eq_lintegral P hα0 hα hne (measurableSet_edgeSetB P)
    (edgeSetB_subset_edgeSetAB P)]
  let S₁ : Set (Unit × ℝ) := univ ×ˢ P.barrierSet
  have hS₁m : MeasurableSet S₁ := MeasurableSet.univ.prod P.barrierFiniteUnion.measurableSet
  have hS₁_pos : 0 < origamiEdgeMeasure Unit S₁ := by
    rw [origamiEdgeMeasure_def, Fintype.card_unit, Nat.cast_one, inv_one, one_smul,
      Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_unit,
      Measure.restrict_apply P.barrierFiniteUnion.measurableSet,
      inter_eq_left.mpr P.barrierFiniteUnion.subset_Ico]
    simpa using (openBarrierSet_nonempty_iff_volume_pos P).mp hne
  have hkac := lem52 (measurePreserving_origamiEdgeMap Dynamics.Origami.trivial hα0.le)
    (ergodic_origamiEdgeMap Dynamics.Origami.trivial Dynamics.Origami.isConnected_trivial hα0 hα)
    hS₁m hS₁_pos
  have hres_unit : (origamiEdgeMeasure Unit).restrict S₁ =
      (Measure.count.prod volume).restrict ({()} ×ˢ P.barrierSet) := by
    rw [origamiEdgeMeasure_def, Fintype.card_unit, Nat.cast_one, inv_one, one_smul]
    refine Measure.ext fun E hEm ↦ ?_
    rw [Measure.restrict_apply hEm, Measure.restrict_apply hEm,
      show ({()} : Set Unit) = univ from by ext ⟨⟩; simp]
    exact (count_prod_eq_restrict_Ico (hEm.inter hS₁m)
      (inter_subset_right.trans (prod_mono Subset.rfl P.barrierFiniteUnion.subset_Ico))).symm
  have hm₁ : Measurable fun x : Unit × ℝ ↦
      (firstReturnTime (origamiEdgeMap Dynamics.Origami.trivial α) S₁ x : ℝ≥0∞) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_firstReturnTime (measurable_origamiEdgeMap _ α) hS₁m)
  have hm₂ : Measurable fun q : (revVertLTowerRegion m).squares × ℝ ↦
      (firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) q : ℝ≥0∞) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_firstReturnTime (measurable_origamiEdgeMap _ α) (measurableSet_edgeSetAB P))
  have hmp {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι] (a : ι) :
      MeasurePreserving (fun y : ℝ ↦ (a, y)) (volume.restrict P.barrierSet)
        ((Measure.count.prod volume).restrict ({a} ×ˢ P.barrierSet)) :=
    ⟨measurable_const.prodMk measurable_id, Measure.ext fun E hEm ↦ by
      have hm_mk : Measurable fun y : ℝ ↦ (a, y) := measurable_const.prodMk measurable_id
      rw [Measure.map_apply hm_mk hEm, Measure.restrict_apply (hm_mk hEm),
        Measure.restrict_apply hEm, Measure.prod_apply
          (hEm.inter ((measurableSet_singleton a).prod P.barrierFiniteUnion.measurableSet)),
        lintegral_count, tsum_eq_single a (fun c' hc' ↦ by
          have hemp : Prod.mk c' ⁻¹' (E ∩ ({a} ×ˢ P.barrierSet)) = ∅ :=
            eq_empty_of_forall_notMem fun _ h ↦ hc' h.2.1
          simp [hemp])]
      congr 1; ext y; simp⟩
  have h1 : (1 : ℝ≥0∞) = ∫⁻ y in P.barrierSet,
      (firstReturnTime (origamiEdgeMap Dynamics.Origami.trivial α) S₁ ((), y) : ℝ≥0∞) ∂volume :=
    by rw [← hkac, hres_unit, ← (hmp ()).lintegral_comp hm₁]
  rw [h1, edgeSetB_def, show P.origami.σa P.barrierSquare = cB from rfl,
    ← (hmp cB).lintegral_comp hm₂]
  refine setLIntegral_mono (hm₁.comp (measurable_const.prodMk measurable_id)) fun y hy ↦ ?_
  obtain ⟨N₁, hN₁⟩ := origamiEdgeMap_uniform_hitting_time Dynamics.Origami.trivial
    Dynamics.Origami.isConnected_trivial hα0 hα () (show (1 - b : ℝ) < 1 by linarith)
    (fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩)
  obtain ⟨n_hit, hn_hit1, _, hhit_Ioo⟩ := hN₁ () y (P.barrierFiniteUnion.subset_Ico hy)
  have hret_t : 1 ≤ firstReturnTime (origamiEdgeMap Dynamics.Origami.trivial α) S₁ ((), y) ∧
      (origamiEdgeMap Dynamics.Origami.trivial α)^[
        firstReturnTime (origamiEdgeMap Dynamics.Origami.trivial α) S₁ ((), y)] ((), y) ∈ S₁ :=
    Nat.sInf_mem (⟨n_hit, hn_hit1, trivial, Ioo_subset_Ico_self hhit_Ioo.2⟩ :
      ({ k : ℕ | 1 ≤ k ∧ (origamiEdgeMap Dynamics.Origami.trivial α)^[k] ((), y) ∈ S₁ }).Nonempty)
  let nt := firstReturnTime (origamiEdgeMap Dynamics.Origami.trivial α) S₁ ((), y)
  by_contra! hgt_n
  have hlt_nat : nt < firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) (cB, y) := by
    exact_mod_cast hgt_n
  have hsnd_eq : ∀ s : ℕ, ((origamiEdgeMap P.origami α)^[s] (cB, y)).2 =
      ((origamiEdgeMap Dynamics.Origami.trivial α)^[s] ((), y)).2 := by
    intro s; induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', origamiEdgeMap_def,
        origamiEdgeMap_def, ih]
  have hy_nt_bar : ((origamiEdgeMap P.origami α)^[nt] (cB, y)).2 ∈ P.barrierSet := by
    rw [hsnd_eq nt]; exact hret_t.2.2
  have hnt_AB : (origamiEdgeMap P.origami α)^[nt] (cB, y) ∈ edgeSetAB P := by
    rcases ex22_B_orbit_top m hb0 hb1 hα0 hαb hα (mem_edgeSetB_iff.mpr ⟨rfl, hy⟩) nt hlt_nat with
      hc_B | ⟨hc_A, _⟩
    · exact edgeSetB_subset_edgeSetAB P (mem_edgeSetB_iff.mpr ⟨hc_B, hy_nt_bar⟩)
    · exact edgeSetA_subset_edgeSetAB P (mem_edgeSetA_iff.mpr ⟨hc_A, hy_nt_bar⟩)
  have hle_n : firstReturnTime (origamiEdgeMap P.origami α) (edgeSetAB P) (cB, y) ≤ nt :=
    Nat.sInf_le ⟨hret_t.1, hnt_AB⟩
  omega

/-- **Example 4.2 (`\label{ex22}`, `paper-ids-bcy.tex:1519–1548`)**: for any `0 < α < b < 1`,
`Irrational α`, and `m : ℕ`, on `revVertLTowerSystem m b hb0 hb1`:
1. every point of all `m + 1` bottom squares `(0, 0), ..., (0, m)` lies in `recurrentSet α`
   (none forms any part of `transientSet α`);
2. `phaseMeasure (transientSet α) = 1` and `phaseMeasure (recurrentSet α) = m + 2`. -/
theorem ex22_bottom_squares_subset_recurrentSet (m : ℕ) {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) (hα : Irrational α) :
    let P := revVertLTowerSystem m b hb0 hb1
    { p : P.SystemDomain | p.1.1.1.1 = 0 ∧ p.1.1.1.2 ≤ (m : ℤ) } ⊆ P.recurrentSet α ∧
    P.phaseMeasure (P.transientSet α) = 1 ∧
    P.phaseMeasure (P.recurrentSet α) = ((m + 2 : ℕ) : ℝ≥0∞) := by
  intro P
  have hne := revVertLTowerSystem_openBarrierSet_nonempty m hb0 hb1
  have hcase1 := thm4_case1 P hα0 hα hne
    (by rw [ex22_bal_empty m hb0 hb1 hα0 hαb hα, measure_empty])
  let U_bot : Set P.SystemDomain :=
    { p | (p.1.1.1.1 = 0 ∧ p.1.1.1.2 ≤ (m : ℤ)) ∨
        (p.1.1 = P.jumpTargetSquare ∧ 0 < p.1.2.1 ∧ 1 - b + α < p.1.2.2) }
  have hU_bot_rec : U_bot ⊆ P.recurrentSet α := by
    intro p hpU hpW
    have hpos : 0 < P.phaseMeasure (U_bot ∩ P.transientSet α) :=
      phaseMeasure_pos_of_isOpen_nonempty
        ((ex22_U_bot_open m hb0 hb1 hα0 hαb).inter (P.transientSet_isOpen α)) ⟨p, hpU, hpW⟩
    have heq0 : P.phaseMeasure (U_bot ∩ P.transientSet α) = 0 := by
      have hae : (U_bot ∩ P.transientSet α : Set P.SystemDomain) =ᵐ[P.phaseMeasure]
          U_bot ∩ firstReturnStrip P α (edgeSetB P) := by
        filter_upwards [hcase1.2.1] with x hx
        exact and_congr_right fun _ ↦ hx
      rw [measure_congr hae,
        disjoint_iff_inter_eq_empty.mp (ex22_U_bot_disj m hb0 hb1 hα0 hαb hα), measure_empty]
    exact hpos.ne' heq0
  have htr_meas : P.phaseMeasure (P.transientSet α) = 1 := by
    rw [measure_congr hcase1.2.1]
    exact le_antisymm (ex22_firstReturnStrip_edgeSetB_le_one m hb0 hb1 hα0 hαb hα)
      (one_le_phaseMeasure_firstReturnStrip_edgeSetB P hα0 hα hne)
  have hrec_meas : P.phaseMeasure (P.recurrentSet α) = ((m + 2 : ℕ) : ℝ≥0∞) := by
    have hsum : P.phaseMeasure (P.recurrentSet α) + P.phaseMeasure (P.transientSet α) =
        ((m + 3 : ℕ) : ℝ≥0∞) := by
      rw [DissipativeSystem.recurrentSet_def, add_comm,
        measure_add_measure_compl (measurableSet_of_isOpen_systemDomain (P.transientSet_isOpen α)),
        phaseMeasure_univ_eq_card P, Fintype.card_coe, card_revVertLTowerRegion m]
    rw [htr_meas, show ((m + 3 : ℕ) : ℝ≥0∞) = ((m + 2 : ℕ) : ℝ≥0∞) + 1 by push_cast; ring] at hsum
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hsum
  exact ⟨fun p hp ↦ hU_bot_rec (Or.inl hp), htr_meas, hrec_meas⟩

/-- **Example 4.2 asymptotic transient minority (`paper-ids-bcy.tex:1527–1530`)**: for any
`0 < α < b < 1` and `Irrational α`, the ratio of `phaseMeasure (transientSet α)` to total surface
area `m + 3` equals `1 / (m + 3)` and converges to `0` as `m → ∞`. -/
theorem ex22_transient_fraction_tendsto_zero {b α : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hα0 : 0 < α) (hαb : α < b) (hα : Irrational α) :
    Tendsto (fun m : ℕ ↦
      ((revVertLTowerSystem m b hb0 hb1).phaseMeasure
        ((revVertLTowerSystem m b hb0 hb1).transientSet α)).toReal / ((m + 3 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦
      ((revVertLTowerSystem m b hb0 hb1).phaseMeasure
        ((revVertLTowerSystem m b hb0 hb1).transientSet α)).toReal / ((m + 3 : ℕ) : ℝ)) =
      fun m : ℕ ↦ 1 / ((m : ℝ) + 3) := funext fun m ↦ by
    rw [(ex22_bottom_squares_subset_recurrentSet m hb0 hb1 hα0 hαb hα).2.1, ENNReal.toReal_one]
    push_cast; rfl
  rw [heq]
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))

end Example22

end Papers.arxiv_2404_00078
