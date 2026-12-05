module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Murali, Sithembele Nkonkobe,
   "Extended Equivalence of Fuzzy Sets", arXiv:2406.16951 (v1),
   https://arxiv.org/abs/2406.16951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import «Papers».arxiv_2406_16951.Defs

/-!
# Pinned Flags, Alpha-Cut Recovery, and Equivalence Characterizations

This module formalizes the pinned-flag representation, $\alpha$-cut recovery, image cardinality
invariance, and pinned-flag equivalence theorems for Venkat Murali and Sithembele Nkonkobe,
*Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`), proved under standard Lean axioms:

- Pointwise evaluation of a pinned flag on consecutive flag differences
  (`PinnedFlag.toFuzzySet_apply_of_mem_diff`) and exact recovery of the underlying flag via
  weak $\alpha$-cuts (`PinnedFlag.alphaCut_eq_subset`, `PinnedFlag.alphaCut_eq_subset_last`).
- Exact description and cardinality of the membership image of a strict pinned flag
  (`PinnedFlag.fuzzyImage_eq`, `PinnedFlag.ncard_fuzzyImage`), and tight pinned flags avoiding
  a spike configuration (`TightPinnedFlag`, `PinnedFlag.toTightFuzzySet`).
- Order-isomorphism and cardinality equality of images under extended equivalence
  (`extendedEquiv_image_orderIso`, `extendedEquiv_ncard_image_eq`).
- Necessary and sufficient conditions for two strict pinned flags to be preferentially equivalent
  (`preferentialEquiv_pinnedFlag_iff`, `preferentialEquiv_pinnedFlag_boundary_iff`) or extended
  equivalent (`extendedEquiv_tightPinnedFlag_iff`), illustrated by a non-degenerate witness on
  `Fin 3` with two equispaced spikes (`exists_nondegenerate_tightPinnedFlag_equiv_witness`).
-/

public section

namespace Papers.arxiv_2406_16951

open unitInterval

section PinnedFlagEvaluation

variable {X : Type*}

/-- Every element `x : X` belongs to a unique difference layer `X_{i+1} \ X_i` of any flag. -/
private lemma PinnedFlag.exists_mem_diff {m : ℕ} (P : PinnedFlag X m) (x : X) :
    ∃ i : Fin m, x ∈ P.flag.subset i.succ \ P.flag.subset i.castSucc := by
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ x ∈ P.flag.subset j)
  have hlast : Fin.last m ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [P.flag.top_eq]⟩
  have hS : S.Nonempty := ⟨Fin.last m, hlast⟩
  let j₀ : Fin (m + 1) := S.min' hS
  have hj₀_mem : x ∈ P.flag.subset j₀ := by
    have hmem : j₀ ∈ Finset.univ.filter (fun j ↦ x ∈ P.flag.subset j) := S.min'_mem hS
    exact (Finset.mem_filter.mp hmem).2
  have hj₀_ne : j₀ ≠ 0 := by
    intro h0
    rw [h0, P.flag.bot_eq] at hj₀_mem
    exact hj₀_mem
  have hex_succ : ∃ i : Fin m, j₀ = i.succ := by
    cases h0 : j₀ using Fin.cases with
    | zero => exact False.elim (hj₀_ne h0)
    | succ i => exact ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := hex_succ
  refine ⟨i, hi ▸ hj₀_mem, fun hmem ↦ ?_⟩
  have hcast_mem : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
  have hle : j₀ ≤ i.castSucc := S.min'_le i.castSucc hcast_mem
  rw [hi] at hle
  exact not_le_of_gt Fin.castSucc_lt_succ hle

/-- On the difference layer `X_{i+1} \ X_i`, the fuzzy subset associated to a pinned flag `P`
evaluates to the pin `λ_{i+1}`. -/
theorem PinnedFlag.toFuzzySet_apply_of_mem_diff {m : ℕ} (P : PinnedFlag X m) {i : Fin m} {x : X}
    (hx : x ∈ P.flag.subset i.succ \ P.flag.subset i.castSucc) :
    P.toFuzzySet x = P.keychain.pin i.succ := by
  rw [PinnedFlag.toFuzzySet_apply]
  refine le_antisymm (iSup_le fun j ↦ ?_) ?_
  · by_cases hj : j ≤ i.castSucc
    · have hnot : x ∉ P.flag.subset j := fun hmem ↦ hx.2 (P.flag.monotone hj hmem)
      rw [FuzzySet.LFuzzySet.levelSet_apply_of_notMem _ hnot]
      exact bot_le
    · have hsucc : i.succ ≤ j := Nat.succ_le_of_lt (not_le.mp hj)
      by_cases hmem : x ∈ P.flag.subset j
      · rw [FuzzySet.LFuzzySet.levelSet_apply_of_mem _ hmem]
        exact P.keychain.antitone hsucc
      · rw [FuzzySet.LFuzzySet.levelSet_apply_of_notMem _ hmem]
        exact bot_le
  · refine le_iSup_of_le i.succ ?_
    rw [FuzzySet.LFuzzySet.levelSet_apply_of_mem _ hx.1]

/-- For `λ_{i+1} < α ≤ λ_i`, the weak `α`-cut of `P.toFuzzySet` recovers the flag subset `X_i`. -/
theorem PinnedFlag.alphaCut_eq_subset {m : ℕ} (P : PinnedFlag X m) {i : Fin m} {α : unitInterval}
    (hlo : P.keychain.pin i.succ < α) (hhi : α ≤ P.keychain.pin i.castSucc) :
    alphaCut P.toFuzzySet α = P.flag.subset i.castSucc := by
  ext x
  rw [mem_alphaCut_iff, PinnedFlag.toFuzzySet_apply]
  constructor
  · intro hle
    by_contra hnot
    have hsup_le : (⨆ j : Fin (m + 1),
        FuzzySet.LFuzzySet.levelSet (P.keychain.pin j) (P.flag.subset j) x) ≤
        P.keychain.pin i.succ := by
      refine iSup_le fun j ↦ ?_
      by_cases hj : j ≤ i.castSucc
      · have hnotj : x ∉ P.flag.subset j := fun hmem ↦ hnot (P.flag.monotone hj hmem)
        rw [FuzzySet.LFuzzySet.levelSet_apply_of_notMem _ hnotj]
        exact bot_le
      · have hsucc : i.succ ≤ j := Nat.succ_le_of_lt (not_le.mp hj)
        by_cases hmem : x ∈ P.flag.subset j
        · rw [FuzzySet.LFuzzySet.levelSet_apply_of_mem _ hmem]
          exact P.keychain.antitone hsucc
        · rw [FuzzySet.LFuzzySet.levelSet_apply_of_notMem _ hmem]
          exact bot_le
    exact not_le_of_gt hlo (hle.trans hsup_le)
  · intro hmem
    refine hhi.trans (le_iSup_of_le i.castSucc ?_)
    rw [FuzzySet.LFuzzySet.levelSet_apply_of_mem _ hmem]

/-- For `α ≤ λ_m`, the weak `α`-cut of `P.toFuzzySet` recovers the top flag subset `X_m`. -/
theorem PinnedFlag.alphaCut_eq_subset_last {m : ℕ} (P : PinnedFlag X m) {α : unitInterval}
    (hα : α ≤ P.keychain.pin (Fin.last m)) :
    alphaCut P.toFuzzySet α = P.flag.subset (Fin.last m) := by
  ext x
  rw [mem_alphaCut_iff, PinnedFlag.toFuzzySet_apply]
  have htop : x ∈ P.flag.subset (Fin.last m) := by simp [P.flag.top_eq]
  refine ⟨fun _ ↦ htop, fun _ ↦ hα.trans (le_iSup_of_le (Fin.last m) ?_)⟩
  rw [FuzzySet.LFuzzySet.levelSet_apply_of_mem _ htop]

/-- For a strict flag `C`, the image of `P.toFuzzySet` is `{λ_1, …, λ_m}`. -/
theorem PinnedFlag.fuzzyImage_eq {m : ℕ} (P : PinnedFlag X m) (hC : P.flag.IsStrict) :
    fuzzyImage P.toFuzzySet = Set.range (fun i : Fin m ↦ P.keychain.pin i.succ) := by
  ext α
  rw [mem_fuzzyImage_iff, Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := P.exists_mem_diff x
    exact ⟨i, (P.toFuzzySet_apply_of_mem_diff hi).symm⟩
  · rintro ⟨i, rfl⟩
    have hdiff : (P.flag.subset i.succ \ P.flag.subset i.castSucc).Nonempty :=
      Set.sdiff_nonempty.mpr (not_le_of_gt (hC Fin.castSucc_lt_succ))
    obtain ⟨x, hx⟩ := hdiff
    exact ⟨x, P.toFuzzySet_apply_of_mem_diff hx⟩

/-- For a strict pinned flag `(C, ℓ)` of length `m`, the image of `P.toFuzzySet` has
cardinality `m`. -/
theorem PinnedFlag.ncard_fuzzyImage {m : ℕ} (P : PinnedFlag X m) (hC : P.flag.IsStrict)
    (hℓ : P.keychain.IsStrict) :
    (fuzzyImage P.toFuzzySet).ncard = m := by
  rw [P.fuzzyImage_eq hC, Set.ncard_range_of_injective]
  · simp
  · exact hℓ.injective.comp (Fin.succ_injective m)

/-- The tight fuzzy subset associated to a pinned flag whose keychain avoids all spikes of `a`. -/
@[expose] noncomputable def PinnedFlag.toTightFuzzySet {k m : ℕ} (P : PinnedFlag X m)
    (a : SpikeConfig k) (hP : P.keychain.IsTight a) : TightFuzzySet a X where
  toLFuzzySet := P.toFuzzySet
  avoid_spikes x := by
    obtain ⟨i, hi⟩ := P.exists_mem_diff x
    rw [P.toFuzzySet_apply_of_mem_diff hi]
    exact hP i.succ

/-- Definitional unfolding of `PinnedFlag.toTightFuzzySet`. -/
lemma PinnedFlag.toTightFuzzySet_def {k m : ℕ} (P : PinnedFlag X m) (a : SpikeConfig k)
    (hP : P.keychain.IsTight a) :
    (P.toTightFuzzySet a hP).toLFuzzySet = P.toFuzzySet := rfl

@[simp]
lemma PinnedFlag.toLFuzzySet_toTightFuzzySet {k m : ℕ} (P : PinnedFlag X m) (a : SpikeConfig k)
    (hP : P.keychain.IsTight a) :
    (P.toTightFuzzySet a hP).toLFuzzySet = P.toFuzzySet := rfl

/-- A tight pinned flag `(C, ℓ)` with respect to a spike configuration `a : SpikeConfig k`:
a pinned flag whose keychain `ℓ` avoids all interior spikes `a_1, …, a_k`. -/
@[ext]
structure TightPinnedFlag {k : ℕ} (a : SpikeConfig k) (X : Type*) (m : ℕ) where
  /-- The underlying pinned flag `(C, ℓ)`. -/
  toPinnedFlag : PinnedFlag X m
  /-- Every pin in the keychain avoids the spikes `a_1, …, a_k`. -/
  isTight : toPinnedFlag.keychain.IsTight a

/-- The tight fuzzy subset `TightFuzzySet a X` induced by a tight pinned flag. -/
@[expose] noncomputable def TightPinnedFlag.toTightFuzzySet {k m : ℕ} {a : SpikeConfig k}
    (P : TightPinnedFlag a X m) : TightFuzzySet a X :=
  P.toPinnedFlag.toTightFuzzySet a P.isTight

/-- Definitional unfolding of `TightPinnedFlag.toTightFuzzySet`. -/
lemma TightPinnedFlag.toTightFuzzySet_def {k m : ℕ} {a : SpikeConfig k}
    (P : TightPinnedFlag a X m) :
    P.toTightFuzzySet = P.toPinnedFlag.toTightFuzzySet a P.isTight := rfl

@[simp]
lemma TightPinnedFlag.toLFuzzySet_toTightFuzzySet {k m : ℕ} {a : SpikeConfig k}
    (P : TightPinnedFlag a X m) :
    P.toTightFuzzySet.toLFuzzySet = P.toPinnedFlag.toFuzzySet := rfl

end PinnedFlagEvaluation

section ImageOrderIsoAndCard

variable {k : ℕ} {a : SpikeConfig k} {X : Type*}

/-- Every spike-avoiding point in `[0, 1]` is `0`, `1`, or lies in a unique open interval
`(a_s, a_{s+1})`. -/
private lemma spikeAvoid_trichotomy (a : SpikeConfig k) {α : unitInterval}
    (hα : a.SpikeAvoid α) :
    α = 0 ∨ α = 1 ∨ ∃ s : Fin (k + 1), a.point s.castSucc < α ∧ α < a.point s.succ := by
  by_cases h0 : α = 0
  · exact Or.inl h0
  by_cases h1 : α = 1
  · exact Or.inr (Or.inl h1)
  right; right
  let S : Finset (Fin (k + 2)) := Finset.univ.filter (fun j ↦ α ≤ a.point j)
  have hlast : Fin.last (k + 1) ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [a.last_eq]; exact α.2.2⟩
  have hS : S.Nonempty := ⟨Fin.last (k + 1), hlast⟩
  let j₀ : Fin (k + 2) := S.min' hS
  have hj₀_le : α ≤ a.point j₀ := by
    have hmem : j₀ ∈ Finset.univ.filter (fun j ↦ α ≤ a.point j) := S.min'_mem hS
    exact (Finset.mem_filter.mp hmem).2
  have hj₀_ne : j₀ ≠ 0 := by
    intro hz
    rw [hz, a.zero_eq] at hj₀_le
    exact h0 (le_antisymm hj₀_le bot_le)
  have hex_succ : ∃ s : Fin (k + 1), j₀ = s.succ := by
    cases h0 : j₀ using Fin.cases with
    | zero => exact False.elim (hj₀_ne h0)
    | succ s => exact ⟨s, rfl⟩
  obtain ⟨s, hs⟩ := hex_succ
  have hlo : a.point s.castSucc < α := by
    by_contra hnot
    have hmem : s.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
    have hle : j₀ ≤ s.castSucc := S.min'_le s.castSucc hmem
    rw [hs] at hle
    exact not_le_of_gt Fin.castSucc_lt_succ hle
  have hne_succ : α ≠ a.point s.succ := by
    refine Fin.lastCases (fun h ↦ h1 (h.trans a.last_eq)) (fun t h ↦ hα t h) s
  exact ⟨s, hlo, lt_of_le_of_ne (hs ▸ hj₀_le) hne_succ⟩

/-- Extended equivalence implies preferential equivalence for tight fuzzy subsets. -/
theorem extendedEquiv_preferentialEquiv {μ ν : TightFuzzySet a X}
    (h : extendedEquiv a μ.toLFuzzySet ν.toLFuzzySet) :
    preferentialEquiv μ.toLFuzzySet ν.toLFuzzySet := by
  obtain ⟨h1, hmid, h0⟩ := h
  have htop : ∀ x : X, μ.toLFuzzySet x = 1 ↔ ν.toLFuzzySet x = 1 := by
    intro x
    simpa [a.last_eq] using h1 x
  have hbot : ∀ x : X, μ.toLFuzzySet x = 0 ↔ ν.toLFuzzySet x = 0 := by
    intro x
    simpa [a.zero_eq] using h0 x
  have hint : ∀ (s : Fin (k + 1)) (x : X),
      (a.point s.castSucc < μ.toLFuzzySet x ∧ μ.toLFuzzySet x < a.point s.succ) ↔
      (a.point s.castSucc < ν.toLFuzzySet x ∧ ν.toLFuzzySet x < a.point s.succ) := by
    intro s x
    simpa [and_comm, and_left_comm, and_assoc] using hmid s x x
  refine ⟨htop, fun x y ↦ ?_, hbot⟩
  suffices hle : ∀ u v : X, μ.toLFuzzySet u ≤ μ.toLFuzzySet v ↔ ν.toLFuzzySet u ≤ ν.toLFuzzySet v
    from hle y x
  intro u v
  rcases spikeAvoid_trichotomy a (μ.avoid_spikes u) with hu0 | hu1 | ⟨su, hsu_lo, hsu_hi⟩
  · have hvu0 : ν.toLFuzzySet u = 0 := (hbot u).mp hu0
    simp [hu0, hvu0]
  · have hvu1 : ν.toLFuzzySet u = 1 := (htop u).mp hu1
    have h1_eq : ∀ α : unitInterval, (1 : unitInterval) ≤ α ↔ α = 1 := fun α ↦ top_le_iff
    simp [hu1, hvu1, h1_eq, htop v]
  · have hvsu : a.point su.castSucc < ν.toLFuzzySet u ∧ ν.toLFuzzySet u < a.point su.succ :=
      (hint su u).mp ⟨hsu_lo, hsu_hi⟩
    rcases spikeAvoid_trichotomy a (μ.avoid_spikes v) with hv0 | hv1 | ⟨sv, hsv_lo, hsv_hi⟩
    · have hvv0 : ν.toLFuzzySet v = 0 := (hbot v).mp hv0
      have hpos_μ : (0 : unitInterval) < μ.toLFuzzySet u :=
        lt_of_le_of_lt bot_le hsu_lo
      have hpos_ν : (0 : unitInterval) < ν.toLFuzzySet u :=
        lt_of_le_of_lt bot_le hvsu.1
      simp [hv0, hvv0, not_le_of_gt hpos_μ, not_le_of_gt hpos_ν]
    · have hvv1 : ν.toLFuzzySet v = 1 := (htop v).mp hv1
      have hle1 : ∀ α : unitInterval, α ≤ 1 := fun _ ↦ le_top
      simp [hv1, hvv1, hle1]
    · have hvsv : a.point sv.castSucc < ν.toLFuzzySet v ∧ ν.toLFuzzySet v < a.point sv.succ :=
        (hint sv v).mp ⟨hsv_lo, hsv_hi⟩
      rcases lt_trichotomy su sv with hlt | rfl | hgt
      · have hle_idx : su.succ ≤ sv.castSucc := Nat.succ_le_of_lt hlt
        have hlt_μ : μ.toLFuzzySet u < μ.toLFuzzySet v :=
          hsu_hi.trans_le ((a.strictMono.monotone hle_idx).trans hsv_lo.le)
        have hlt_ν : ν.toLFuzzySet u < ν.toLFuzzySet v :=
          hvsu.2.trans_le ((a.strictMono.monotone hle_idx).trans hvsv.1.le)
        simp [hlt_μ.le, hlt_ν.le]
      · constructor
        · intro huv
          exact (hmid su v u).mp ⟨hsv_hi, huv, hsu_lo⟩ |>.2.1
        · intro huv
          exact (hmid su v u).mpr ⟨hvsv.2, huv, hvsu.1⟩ |>.2.1
      · have hle_idx : sv.succ ≤ su.castSucc := Nat.succ_le_of_lt hgt
        have hlt_μ : μ.toLFuzzySet v < μ.toLFuzzySet u :=
          hsv_hi.trans_le ((a.strictMono.monotone hle_idx).trans hsu_lo.le)
        have hlt_ν : ν.toLFuzzySet v < ν.toLFuzzySet u :=
          hvsv.2.trans_le ((a.strictMono.monotone hle_idx).trans hvsu.1.le)
        simp [not_le_of_gt hlt_μ, not_le_of_gt hlt_ν]

/-- If two tight fuzzy subsets `μ, ν : TightFuzzySet a X` are extended equivalent, their
membership images `fuzzyImage μ.toLFuzzySet` and `fuzzyImage ν.toLFuzzySet` are order-isomorphic. -/
noncomputable def extendedEquiv_image_orderIso {μ ν : TightFuzzySet a X}
    (h : extendedEquiv a μ.toLFuzzySet ν.toLFuzzySet) :
    fuzzyImage μ.toLFuzzySet ≃o fuzzyImage ν.toLFuzzySet := by
  have hle : ∀ x y : X, μ.toLFuzzySet x ≤ μ.toLFuzzySet y ↔ ν.toLFuzzySet x ≤ ν.toLFuzzySet y := by
    have hpref := extendedEquiv_preferentialEquiv h
    exact fun x y ↦ hpref.2.1 y x
  have heq : ∀ x y : X, μ.toLFuzzySet x = μ.toLFuzzySet y ↔ ν.toLFuzzySet x = ν.toLFuzzySet y := by
    intro x y
    simp only [le_antisymm_iff, hle]
  refine
    { toFun := fun α ↦ ⟨ν.toLFuzzySet α.2.choose, ⟨α.2.choose, rfl⟩⟩
      invFun := fun β ↦ ⟨μ.toLFuzzySet β.2.choose, ⟨β.2.choose, rfl⟩⟩
      left_inv := fun α ↦
        Subtype.ext (((heq _ _).mpr
          (Exists.choose_spec (⟨α.2.choose, rfl⟩ : ν.toLFuzzySet α.2.choose ∈
            fuzzyImage ν.toLFuzzySet))).trans α.2.choose_spec)
      right_inv := fun β ↦
        Subtype.ext (((heq _ _).mp
          (Exists.choose_spec (⟨β.2.choose, rfl⟩ : μ.toLFuzzySet β.2.choose ∈
            fuzzyImage μ.toLFuzzySet))).trans β.2.choose_spec)
      map_rel_iff' := @fun α₁ α₂ ↦ ?_ }
  change ν.toLFuzzySet α₁.2.choose ≤ ν.toLFuzzySet α₂.2.choose ↔ (α₁ : unitInterval) ≤ α₂
  rw [← hle, α₁.2.choose_spec, α₂.2.choose_spec]

/-- On points `x : X`, the image order-isomorphism maps `μ x` to `ν x`. -/
@[simp]
lemma extendedEquiv_image_orderIso_apply {μ ν : TightFuzzySet a X}
    (h : extendedEquiv a μ.toLFuzzySet ν.toLFuzzySet) (x : X) :
    extendedEquiv_image_orderIso h ⟨μ.toLFuzzySet x, ⟨x, rfl⟩⟩ =
      ⟨ν.toLFuzzySet x, ⟨x, rfl⟩⟩ := by
  have hle : ∀ u v : X, μ.toLFuzzySet u ≤ μ.toLFuzzySet v ↔ ν.toLFuzzySet u ≤ ν.toLFuzzySet v :=
    fun u v ↦ (extendedEquiv_preferentialEquiv h).2.1 v u
  have heq : ∀ u v : X, μ.toLFuzzySet u = μ.toLFuzzySet v ↔ ν.toLFuzzySet u = ν.toLFuzzySet v :=
    fun u v ↦ by simp only [le_antisymm_iff, hle]
  apply Subtype.ext
  exact (heq _ x).mp (Exists.choose_spec (⟨x, rfl⟩ : μ.toLFuzzySet x ∈ fuzzyImage μ.toLFuzzySet))

/-- If `μ, ν : TightFuzzySet a X` are extended equivalent, then their images have equal
cardinality `|Im(μ)| = |Im(ν)|`. -/
theorem extendedEquiv_ncard_image_eq {μ ν : TightFuzzySet a X}
    (h : extendedEquiv a μ.toLFuzzySet ν.toLFuzzySet) :
    (fuzzyImage μ.toLFuzzySet).ncard = (fuzzyImage ν.toLFuzzySet).ncard := by
  refine Set.ncard_congr (fun α hα ↦ (extendedEquiv_image_orderIso h ⟨α, hα⟩).1)
    (fun α hα ↦ (extendedEquiv_image_orderIso h ⟨α, hα⟩).2) ?_ ?_
  · intro α₁ α₂ hα₁ hα₂ heq
    have hsub : extendedEquiv_image_orderIso h ⟨α₁, hα₁⟩ =
        extendedEquiv_image_orderIso h ⟨α₂, hα₂⟩ := Subtype.ext heq
    exact congrArg Subtype.val ((extendedEquiv_image_orderIso h).injective hsub)
  · intro β hβ
    refine ⟨((extendedEquiv_image_orderIso h).symm ⟨β, hβ⟩).1,
      ((extendedEquiv_image_orderIso h).symm ⟨β, hβ⟩).2, ?_⟩
    exact congrArg Subtype.val ((extendedEquiv_image_orderIso h).apply_symm_apply ⟨β, hβ⟩)

end ImageOrderIsoAndCard

section PinnedFlagEquivalence

variable {X : Type*}

/-- Two strictly antitone maps `Fin n → α` into a linear order with the same range are equal. -/
private lemma strictAnti_eq_of_range_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {f g : Fin n → α} (hf : StrictAnti f) (hg : StrictAnti g)
    (hrange : Set.range f = Set.range g) : f = g := by
  ext ⟨t, ht⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hmem : f ⟨t, ht⟩ ∈ Set.range g := hrange ▸ Set.mem_range_self (⟨t, ht⟩ : Fin n)
    obtain ⟨s, hs⟩ := hmem
    have hts : t ≤ s.1 := by
      by_contra hnot
      have hst : s.1 < t := not_le.mp hnot
      have heq_ih : f s = g s := ih s.1 hst s.2
      rw [hs] at heq_ih
      exact ne_of_gt (hf (Fin.mk_lt_mk.mpr hst)) heq_ih
    have hle₁ : f ⟨t, ht⟩ ≤ g ⟨t, ht⟩ := hs ▸ hg.antitone (Fin.mk_le_mk.mpr hts)
    have hmem' : g ⟨t, ht⟩ ∈ Set.range f := hrange.symm ▸ Set.mem_range_self (⟨t, ht⟩ : Fin n)
    obtain ⟨s', hs'⟩ := hmem'
    have hts' : t ≤ s'.1 := by
      by_contra hnot
      have hst' : s'.1 < t := not_le.mp hnot
      have heq_ih : f s' = g s' := ih s'.1 hst' s'.2
      rw [hs'] at heq_ih
      exact ne_of_lt (hg (Fin.mk_lt_mk.mpr hst')) heq_ih
    have hle₂ : g ⟨t, ht⟩ ≤ f ⟨t, ht⟩ := hs' ▸ hf.antitone (Fin.mk_le_mk.mpr hts')
    exact le_antisymm hle₁ hle₂

/-- Characterization of preferential equivalence (`Equivalence Relation 1`) on strict
pinned flags `(C_μ, ℓ_μ)` and `(C_ν, ℓ_ν)`. -/
theorem preferentialEquiv_pinnedFlag_iff {n r : ℕ}
    {P : PinnedFlag X n} (hCP : P.flag.IsStrict) (hℓP : P.keychain.IsStrict)
    {Q : PinnedFlag X r} (hCQ : Q.flag.IsStrict) (hℓQ : Q.keychain.IsStrict) :
    preferentialEquiv P.toFuzzySet Q.toFuzzySet ↔
      ∃ hnr : n = r,
        (∀ i : Fin (n + 1), P.flag.subset i = Q.flag.subset (i.cast (congrArg (· + 1) hnr))) ∧
        (∀ i j : Fin (n + 1),
          P.keychain.pin i > P.keychain.pin j ↔
            Q.keychain.pin (i.cast (congrArg (· + 1) hnr)) >
              Q.keychain.pin (j.cast (congrArg (· + 1) hnr))) ∧
        (∀ i : Fin (n + 1),
          P.keychain.pin i = 0 ↔ Q.keychain.pin (i.cast (congrArg (· + 1) hnr)) = 0) := by
  constructor
  · intro hpref
    obtain ⟨h1, hge, h0⟩ := hpref
    have hle_xy : ∀ x y : X,
        P.toFuzzySet x ≤ P.toFuzzySet y ↔ Q.toFuzzySet x ≤ Q.toFuzzySet y :=
      fun x y ↦ hge y x
    have heq_xy : ∀ x y : X,
        P.toFuzzySet x = P.toFuzzySet y ↔ Q.toFuzzySet x = Q.toFuzzySet y :=
      fun x y ↦ by simp only [le_antisymm_iff, hle_xy]
    -- Choose a representative element `x_i ∈ X_{i+1} \ X_i` for each `i : Fin n`.
    have hex_P : ∀ i : Fin n, ∃ x : X, x ∈ P.flag.subset i.succ \ P.flag.subset i.castSucc :=
      fun i ↦ Set.sdiff_nonempty.mpr (not_le_of_gt (hCP Fin.castSucc_lt_succ))
    let xRep : Fin n → X := fun i ↦ (hex_P i).choose
    have hxRep : ∀ i : Fin n, xRep i ∈ P.flag.subset i.succ \ P.flag.subset i.castSucc :=
      fun i ↦ (hex_P i).choose_spec
    have hPxRep : ∀ i : Fin n, P.toFuzzySet (xRep i) = P.keychain.pin i.succ :=
      fun i ↦ P.toFuzzySet_apply_of_mem_diff (hxRep i)
    -- Construct the order-isomorphism between `fuzzyImage P.toFuzzySet` and
    -- `fuzzyImage Q.toFuzzySet`.
    let e : fuzzyImage P.toFuzzySet ≃o fuzzyImage Q.toFuzzySet :=
      { toFun := fun α ↦ ⟨Q.toFuzzySet α.2.choose, ⟨α.2.choose, rfl⟩⟩
        invFun := fun β ↦ ⟨P.toFuzzySet β.2.choose, ⟨β.2.choose, rfl⟩⟩
        left_inv := fun α ↦
          Subtype.ext (((heq_xy _ _).mpr
            (Exists.choose_spec (⟨α.2.choose, rfl⟩ : Q.toFuzzySet α.2.choose ∈
              fuzzyImage Q.toFuzzySet))).trans α.2.choose_spec)
        right_inv := fun β ↦
          Subtype.ext (((heq_xy _ _).mp
            (Exists.choose_spec (⟨β.2.choose, rfl⟩ : P.toFuzzySet β.2.choose ∈
              fuzzyImage P.toFuzzySet))).trans β.2.choose_spec)
        map_rel_iff' := @fun α₁ α₂ ↦ by
          change Q.toFuzzySet α₁.2.choose ≤ Q.toFuzzySet α₂.2.choose ↔
            (α₁ : unitInterval) ≤ α₂
          rw [← hle_xy, α₁.2.choose_spec, α₂.2.choose_spec] }
    have hcard_eq : (fuzzyImage P.toFuzzySet).ncard = (fuzzyImage Q.toFuzzySet).ncard := by
      refine Set.ncard_congr (fun α hα ↦ (e ⟨α, hα⟩).1) (fun α hα ↦ (e ⟨α, hα⟩).2) ?_ ?_
      · intro α₁ α₂ hα₁ hα₂ heq
        exact congrArg Subtype.val (e.injective (Subtype.ext heq))
      · intro β hβ
        exact ⟨(e.symm ⟨β, hβ⟩).1, (e.symm ⟨β, hβ⟩).2,
          congrArg Subtype.val (e.apply_symm_apply ⟨β, hβ⟩)⟩
    have hnr : n = r := by
      rw [P.ncard_fuzzyImage hCP hℓP, Q.ncard_fuzzyImage hCQ hℓQ] at hcard_eq
      exact hcard_eq
    subst hnr
    have hrange_eq :
        Set.range (fun i : Fin n ↦ Q.toFuzzySet (xRep i)) =
          Set.range (fun i : Fin n ↦ Q.keychain.pin i.succ) := by
      rw [← Q.fuzzyImage_eq hCQ]
      ext β
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨xRep i, rfl⟩
      · intro hβ
        obtain ⟨α, hα_eq⟩ := e.surjective ⟨β, hβ⟩
        have hα_range : α.1 ∈ Set.range (fun i : Fin n ↦ P.keychain.pin i.succ) := by
          rw [← P.fuzzyImage_eq hCP]
          exact α.2
        obtain ⟨i, hi⟩ := hα_range
        refine ⟨i, ?_⟩
        have hsub_α : α = ⟨P.toFuzzySet (xRep i), ⟨xRep i, rfl⟩⟩ :=
          Subtype.ext (hi.symm.trans (hPxRep i).symm)
        rw [hsub_α] at hα_eq
        have hval : Q.toFuzzySet (⟨xRep i, rfl⟩ : P.toFuzzySet (xRep i) ∈
            fuzzyImage P.toFuzzySet).choose = β := congrArg Subtype.val hα_eq
        have hch : Q.toFuzzySet (⟨xRep i, rfl⟩ : P.toFuzzySet (xRep i) ∈
            fuzzyImage P.toFuzzySet).choose = Q.toFuzzySet (xRep i) :=
          (heq_xy _ (xRep i)).mp
            (Exists.choose_spec (⟨xRep i, rfl⟩ : P.toFuzzySet (xRep i) ∈ fuzzyImage P.toFuzzySet))
        exact hch.symm.trans hval
    have hQxRep : ∀ i : Fin n, Q.toFuzzySet (xRep i) = Q.keychain.pin i.succ := by
      have hanti₁ : StrictAnti (fun i : Fin n ↦ Q.toFuzzySet (xRep i)) := by
        intro i j hij
        change Q.toFuzzySet (xRep j) < Q.toFuzzySet (xRep i)
        rw [← not_le, ← hle_xy, not_le, hPxRep, hPxRep]
        exact hℓP (Fin.succ_lt_succ_iff.mpr hij)
      have hanti₂ : StrictAnti (fun i : Fin n ↦ Q.keychain.pin i.succ) :=
        fun i j hij ↦ hℓQ (Fin.succ_lt_succ_iff.mpr hij)
      exact congrFun (strictAnti_eq_of_range_eq hanti₁ hanti₂ hrange_eq)
    refine ⟨rfl, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [Fin.cast_refl, id_eq]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [P.flag.bot_eq, Q.flag.bot_eq]
      · by_cases hlast : j.succ = Fin.last n
        · simp [hlast, P.flag.top_eq, Q.flag.top_eq]
        · have hj1 : j.1 + 1 < n := by
            have hle := Nat.lt_succ_iff.mp j.succ.isLt
            have hne : j.1 + 1 ≠ n := fun h ↦ hlast (Fin.ext h)
            exact lt_of_le_of_ne hle hne
          let r : Fin n := ⟨j.1 + 1, hj1⟩
          have hrcast : r.castSucc = j.succ := Fin.ext rfl
          have hmP : P.keychain.pin r.succ < P.keychain.pin r.castSucc :=
            hℓP Fin.castSucc_lt_succ
          have hmQ : Q.keychain.pin r.succ < Q.keychain.pin r.castSucc :=
            hℓQ Fin.castSucc_lt_succ
          rw [← hrcast, ← P.alphaCut_eq_subset hmP le_rfl, ← Q.alphaCut_eq_subset hmQ le_rfl]
          ext y
          simp only [mem_alphaCut_iff, hrcast]
          rw [← hPxRep j, ← hQxRep j]
          exact hle_xy (xRep j) y
    · simp only [Fin.cast_refl, id_eq, gt_iff_lt, hℓP.lt_iff_gt, hℓQ.lt_iff_gt]
    · simp only [Fin.cast_refl, id_eq]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have hP0 : P.keychain.pin 0 ≠ 0 := by rw [P.keychain.zero_eq]; exact one_ne_zero
        have hQ0 : Q.keychain.pin 0 ≠ 0 := by rw [Q.keychain.zero_eq]; exact one_ne_zero
        simp [hP0, hQ0]
      · simp only [← hPxRep j, ← hQxRep j]
        exact h0 (xRep j)
  · rintro ⟨hnr, hflag, horder, hzero⟩
    subst hnr
    simp only [Fin.cast_refl, id_eq] at hflag horder hzero
    have hone_iff : ∀ α : unitInterval, α = 1 ↔ 1 ≤ α :=
      fun α ↦ ⟨fun h ↦ h ▸ le_rfl, fun h ↦ le_antisymm le_top h⟩
    refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨i, hi⟩ := P.exists_mem_diff x
      have hiQ : x ∈ Q.flag.subset i.succ \ Q.flag.subset i.castSucc := by
        simpa [hflag] using hi
      rw [P.toFuzzySet_apply_of_mem_diff hi, Q.toFuzzySet_apply_of_mem_diff hiQ]
      have hP1 : P.keychain.pin i.succ = 1 ↔ ¬ (P.keychain.pin 0 > P.keychain.pin i.succ) := by
        rw [P.keychain.zero_eq, gt_iff_lt, not_lt, hone_iff]
      have hQ1 : Q.keychain.pin i.succ = 1 ↔ ¬ (Q.keychain.pin 0 > Q.keychain.pin i.succ) := by
        rw [Q.keychain.zero_eq, gt_iff_lt, not_lt, hone_iff]
      rw [hP1, hQ1, horder 0 i.succ]
    · obtain ⟨i, hi⟩ := P.exists_mem_diff x
      obtain ⟨j, hj⟩ := P.exists_mem_diff y
      have hiQ : x ∈ Q.flag.subset i.succ \ Q.flag.subset i.castSucc := by
        simpa [hflag] using hi
      have hjQ : y ∈ Q.flag.subset j.succ \ Q.flag.subset j.castSucc := by
        simpa [hflag] using hj
      rw [P.toFuzzySet_apply_of_mem_diff hi, P.toFuzzySet_apply_of_mem_diff hj,
        Q.toFuzzySet_apply_of_mem_diff hiQ, Q.toFuzzySet_apply_of_mem_diff hjQ]
      simp only [ge_iff_le, ← not_lt]
      exact not_congr (horder j.succ i.succ)
    · obtain ⟨i, hi⟩ := P.exists_mem_diff x
      have hiQ : x ∈ Q.flag.subset i.succ \ Q.flag.subset i.castSucc := by
        simpa [hflag] using hi
      rw [P.toFuzzySet_apply_of_mem_diff hi, Q.toFuzzySet_apply_of_mem_diff hiQ]
      exact hzero i.succ

/-- Boundary corollary for preferentially equivalent strict pinned flags: `n = r`,
`λ_1 = 1 ↔ γ_1 = 1`, and `λ_n = 0 ↔ γ_r = 0`. -/
theorem preferentialEquiv_pinnedFlag_boundary_iff {n r : ℕ}
    {P : PinnedFlag X n} (hCP : P.flag.IsStrict) (hℓP : P.keychain.IsStrict)
    {Q : PinnedFlag X r} (hCQ : Q.flag.IsStrict) (hℓQ : Q.keychain.IsStrict)
    (h : preferentialEquiv P.toFuzzySet Q.toFuzzySet) :
    n = r ∧
      (P.keychain.pin 1 = 1 ↔ Q.keychain.pin 1 = 1) ∧
      (P.keychain.pin (Fin.last n) = 0 ↔ Q.keychain.pin (Fin.last r) = 0) := by
  obtain ⟨hnr, _, horder, hzero⟩ :=
    (preferentialEquiv_pinnedFlag_iff hCP hℓP hCQ hℓQ).mp h
  subst hnr
  simp only [Fin.cast_refl, id_eq] at horder hzero
  have hone_iff : ∀ α : unitInterval, α = 1 ↔ 1 ≤ α :=
    fun α ↦ ⟨fun h ↦ h ▸ le_rfl, fun h ↦ le_antisymm le_top h⟩
  refine ⟨rfl, ?_, hzero (Fin.last n)⟩
  have hP1 : P.keychain.pin 1 = 1 ↔ ¬ (P.keychain.pin 0 > P.keychain.pin 1) := by
    rw [P.keychain.zero_eq, gt_iff_lt, not_lt, hone_iff]
  have hQ1 : Q.keychain.pin 1 = 1 ↔ ¬ (Q.keychain.pin 0 > Q.keychain.pin 1) := by
    rw [Q.keychain.zero_eq, gt_iff_lt, not_lt, hone_iff]
  rw [hP1, hQ1, horder 0 1]

/-- Characterization of extended equivalence (`Equivalence Relation 2`) on strict tight
pinned flags `(C_μ, ℓ_μ)` and `(C_ν, ℓ_ν)` with respect to a spike configuration `a`. -/
theorem extendedEquiv_tightPinnedFlag_iff {k n r : ℕ} {a : SpikeConfig k}
    {P : PinnedFlag X n} (hCP : P.flag.IsStrict) (hℓP : P.keychain.IsStrict)
    (htP : P.keychain.IsTight a)
    {Q : PinnedFlag X r} (hCQ : Q.flag.IsStrict) (hℓQ : Q.keychain.IsStrict)
    (htQ : Q.keychain.IsTight a) :
    extendedEquiv a P.toFuzzySet Q.toFuzzySet ↔
      ∃ hnr : n = r,
        (∀ i : Fin (n + 1), P.flag.subset i = Q.flag.subset (i.cast (congrArg (· + 1) hnr))) ∧
        (∀ i : Fin (n + 1),
          P.keychain.pin i = 1 ↔ Q.keychain.pin (i.cast (congrArg (· + 1) hnr)) = 1) ∧
        (∀ i : Fin (n + 1),
          P.keychain.pin i = 0 ↔ Q.keychain.pin (i.cast (congrArg (· + 1) hnr)) = 0) ∧
        (∀ s : Fin (k + 1), ∀ i : Fin (n + 1),
          (a.point s.succ > P.keychain.pin i ∧ P.keychain.pin i > a.point s.castSucc) ↔
            (a.point s.succ > Q.keychain.pin (i.cast (congrArg (· + 1) hnr)) ∧
              Q.keychain.pin (i.cast (congrArg (· + 1) hnr)) > a.point s.castSucc)) := by
  constructor
  · intro hext
    have hpref : preferentialEquiv P.toFuzzySet Q.toFuzzySet :=
      extendedEquiv_preferentialEquiv (μ := P.toTightFuzzySet a htP) (ν := Q.toTightFuzzySet a htQ)
        hext
    obtain ⟨hnr, hflag, _, hzero⟩ :=
      (preferentialEquiv_pinnedFlag_iff hCP hℓP hCQ hℓQ).mp hpref
    subst hnr
    simp only [Fin.cast_refl, id_eq] at hflag hzero
    obtain ⟨h1, hmid, _⟩ := hext
    refine ⟨rfl, ?_, fun i ↦ ?_, ?_, fun s i ↦ ?_⟩
    · simpa [Fin.cast_refl, id_eq] using hflag
    · simp only [Fin.cast_refl, id_eq]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [P.keychain.zero_eq, Q.keychain.zero_eq]
      · obtain ⟨x, hx⟩ := Set.sdiff_nonempty.mpr (not_le_of_gt (hCP Fin.castSucc_lt_succ))
        have hxQ : x ∈ Q.flag.subset j.succ \ Q.flag.subset j.castSucc := by
          simpa [hflag] using hx
        rw [← P.toFuzzySet_apply_of_mem_diff hx, ← Q.toFuzzySet_apply_of_mem_diff hxQ]
        simpa [a.last_eq] using h1 x
    · simpa [Fin.cast_refl, id_eq] using hzero
    · simp only [Fin.cast_refl, id_eq]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [P.keychain.zero_eq, Q.keychain.zero_eq]
      · obtain ⟨x, hx⟩ := Set.sdiff_nonempty.mpr (not_le_of_gt (hCP Fin.castSucc_lt_succ))
        have hxQ : x ∈ Q.flag.subset j.succ \ Q.flag.subset j.castSucc := by
          simpa [hflag] using hx
        rw [← P.toFuzzySet_apply_of_mem_diff hx, ← Q.toFuzzySet_apply_of_mem_diff hxQ]
        simpa [and_comm, and_left_comm, and_assoc] using hmid s x x
  · rintro ⟨hnr, hflag, hone, hzero, hint⟩
    subst hnr
    simp only [Fin.cast_refl, id_eq] at hflag hone hzero hint
    refine ⟨fun x ↦ ?_, fun s x y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨i, hi⟩ := P.exists_mem_diff x
      have hiQ : x ∈ Q.flag.subset i.succ \ Q.flag.subset i.castSucc := by
        simpa [hflag] using hi
      rw [P.toFuzzySet_apply_of_mem_diff hi, Q.toFuzzySet_apply_of_mem_diff hiQ, a.last_eq]
      exact hone i.succ
    · obtain ⟨i, hi⟩ := P.exists_mem_diff x
      obtain ⟨j, hj⟩ := P.exists_mem_diff y
      have hiQ : x ∈ Q.flag.subset i.succ \ Q.flag.subset i.castSucc := by
        simpa [hflag] using hi
      have hjQ : y ∈ Q.flag.subset j.succ \ Q.flag.subset j.castSucc := by
        simpa [hflag] using hj
      rw [P.toFuzzySet_apply_of_mem_diff hi, P.toFuzzySet_apply_of_mem_diff hj,
        Q.toFuzzySet_apply_of_mem_diff hiQ, Q.toFuzzySet_apply_of_mem_diff hjQ]
      have hge_ij :
          P.keychain.pin i.succ ≥ P.keychain.pin j.succ ↔
            Q.keychain.pin i.succ ≥ Q.keychain.pin j.succ := by
        simp only [ge_iff_le, hℓP.le_iff_ge, hℓQ.le_iff_ge]
      constructor
      · rintro ⟨hhi, hge, hlo⟩
        have hhi_j : a.point s.succ > P.keychain.pin j.succ := hge.trans_lt hhi
        have hlo_i : P.keychain.pin i.succ > a.point s.castSucc := hlo.trans_le hge
        exact ⟨((hint s i.succ).mp ⟨hhi, hlo_i⟩).1,
          hge_ij.mp hge,
          ((hint s j.succ).mp ⟨hhi_j, hlo⟩).2⟩
      · rintro ⟨hhi, hge, hlo⟩
        have hhi_j : a.point s.succ > Q.keychain.pin j.succ := hge.trans_lt hhi
        have hlo_i : Q.keychain.pin i.succ > a.point s.castSucc := hlo.trans_le hge
        exact ⟨((hint s i.succ).mpr ⟨hhi, hlo_i⟩).1,
          hge_ij.mpr hge,
          ((hint s j.succ).mpr ⟨hhi_j, hlo⟩).2⟩
    · obtain ⟨i, hi⟩ := P.exists_mem_diff x
      have hiQ : x ∈ Q.flag.subset i.succ \ Q.flag.subset i.castSucc := by
        simpa [hflag] using hi
      rw [P.toFuzzySet_apply_of_mem_diff hi, Q.toFuzzySet_apply_of_mem_diff hiQ, a.zero_eq]
      exact hzero i.succ

/-- Concrete non-degenerate witness on `X = Fin 3` with `k = 2` spikes
(`a_1 = 1/3`, `a_2 = 2/3`): two distinct strict tight pinned flags `P₁ ≠ P₂` of length `3`
with distinct interior pins (`5/6 > 1/2 > 1/6` vs `3/4 > 2/5 > 1/12`) whose associated
tight fuzzy sets are extended equivalent. -/
theorem exists_nondegenerate_tightPinnedFlag_equiv_witness :
    ∃ (a : SpikeConfig 2) (P₁ P₂ : TightPinnedFlag a (Fin 3) 3),
      P₁.toPinnedFlag.flag.IsStrict ∧
      P₁.toPinnedFlag.keychain.IsStrict ∧
      P₂.toPinnedFlag.flag.IsStrict ∧
      P₂.toPinnedFlag.keychain.IsStrict ∧
      P₁ ≠ P₂ ∧
      (∀ i : Fin 3, P₁.toPinnedFlag.keychain.pin i.succ ≠ P₂.toPinnedFlag.keychain.pin i.succ) ∧
      extendedEquiv a P₁.toTightFuzzySet.toLFuzzySet P₂.toTightFuzzySet.toLFuzzySet := by
  let pt : Fin 4 → unitInterval
    | 0 => 0
    | 1 => ⟨1 / 3, by norm_num⟩
    | 2 => ⟨2 / 3, by norm_num⟩
    | 3 => 1
  let a : SpikeConfig 2 :=
    { point := pt
      zero_eq := rfl
      last_eq := rfl
      strictMono := by
        intro i j hij
        rw [← Subtype.coe_lt_coe]
        fin_cases i <;> fin_cases j <;> simp at hij <;> simp [pt] <;> norm_num }
  let sub : Fin 4 → Set (Fin 3) := fun i ↦ {x : Fin 3 | x.1 < i.1}
  let C : Flag (Fin 3) 3 :=
    { subset := sub
      bot_eq := by ext x; simp [sub]
      top_eq := by ext x; simp [sub]
      monotone := fun i j hij x hx ↦ lt_of_lt_of_le (show x.1 < i.1 from hx) hij }
  have hC : C.IsStrict := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨C.monotone Fin.castSucc_lt_succ.le, fun heq ↦ ?_⟩
    have hmem : (⟨i.1, i.isLt⟩ : Fin 3) ∈ C.subset i.succ := Nat.lt_succ_self _
    rw [← heq] at hmem
    exact Nat.lt_irrefl _ hmem
  let pin₁ : Fin 4 → unitInterval
    | 0 => 1
    | 1 => ⟨5 / 6, by norm_num⟩
    | 2 => ⟨1 / 2, by norm_num⟩
    | 3 => ⟨1 / 6, by norm_num⟩
  let pin₂ : Fin 4 → unitInterval
    | 0 => 1
    | 1 => ⟨3 / 4, by norm_num⟩
    | 2 => ⟨2 / 5, by norm_num⟩
    | 3 => ⟨1 / 12, by norm_num⟩
  have hanti₁ : StrictAnti pin₁ := by
    intro i j hij
    rw [← Subtype.coe_lt_coe]
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [pin₁] <;> norm_num
  have hanti₂ : StrictAnti pin₂ := by
    intro i j hij
    rw [← Subtype.coe_lt_coe]
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [pin₂] <;> norm_num
  let ℓ₁ : Keychain 3 :=
    { pin := pin₁
      zero_eq := rfl
      antitone := hanti₁.antitone }
  let ℓ₂ : Keychain 3 :=
    { pin := pin₂
      zero_eq := rfl
      antitone := hanti₂.antitone }
  have hℓ₁ : ℓ₁.IsStrict := hanti₁
  have hℓ₂ : ℓ₂.IsStrict := hanti₂
  have ht₁ : ℓ₁.IsTight a := by
    intro i s h
    have hval := congrArg Subtype.val h
    fin_cases i <;> fin_cases s <;> simp [a, ℓ₁, pin₁, pt] at hval <;> norm_num at hval
  have ht₂ : ℓ₂.IsTight a := by
    intro i s h
    have hval := congrArg Subtype.val h
    fin_cases i <;> fin_cases s <;> simp [a, ℓ₂, pin₂, pt] at hval <;> norm_num at hval
  let P₁ : TightPinnedFlag a (Fin 3) 3 := ⟨⟨C, ℓ₁⟩, ht₁⟩
  let P₂ : TightPinnedFlag a (Fin 3) 3 := ⟨⟨C, ℓ₂⟩, ht₂⟩
  have hpins_ne :
      ∀ i : Fin 3, P₁.toPinnedFlag.keychain.pin i.succ ≠ P₂.toPinnedFlag.keychain.pin i.succ := by
    intro i h
    have hval := congrArg Subtype.val h
    fin_cases i <;> simp [P₁, P₂, ℓ₁, ℓ₂, pin₁, pin₂] at hval <;> norm_num at hval
  have hne : P₁ ≠ P₂ := fun h ↦ hpins_ne 0 (by rw [h])
  have hext : extendedEquiv a P₁.toTightFuzzySet.toLFuzzySet P₂.toTightFuzzySet.toLFuzzySet := by
    simp only [TightPinnedFlag.toLFuzzySet_toTightFuzzySet]
    rw [extendedEquiv_tightPinnedFlag_iff hC hℓ₁ ht₁ hC hℓ₂ ht₂]
    refine ⟨rfl, fun _ ↦ rfl, fun i ↦ ?_, fun i ↦ ?_, fun s i ↦ ?_⟩
    · fin_cases i <;> simp [P₁, P₂, ℓ₁, ℓ₂, pin₁, pin₂, Subtype.ext_iff] <;> norm_num
    · fin_cases i <;> simp [P₁, P₂, ℓ₁, ℓ₂, pin₁, pin₂, Subtype.ext_iff]
    · fin_cases s <;> fin_cases i <;>
        simp [P₁, P₂, ℓ₁, ℓ₂, pin₁, pin₂, a, pt, ← Subtype.coe_lt_coe] <;> norm_num
  exact ⟨a, P₁, P₂, hC, hℓ₁, hC, hℓ₂, hne, hpins_ne, hext⟩

end PinnedFlagEquivalence

end Papers.arxiv_2406_16951
