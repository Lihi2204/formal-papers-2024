module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dektiarev, Nikolay Vereshchagin,
   "Half-duplex communication complexity with adversary can be less than the classical
   communication complexity", arXiv:2405.16881, https://arxiv.org/abs/2405.16881, DOI:
   https://doi.org/10.4213/sm10159e. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16881.HorizontalFooling
public import Papers.arxiv_2405_16881.VerticalFooling

/-!
# Vertical Expansion, 30-Rectangle Partition of `S`, and Main Malicious Separation

Formalization of the remaining proof ingredients and main theorems of Dektiarev and Vereshchagin
(`arXiv:2405.16881`):

1. **Preliminaries 1-round half-duplex protocol (`sampleOneRoundProtocol`)**: verification of the
   1-round half-duplex protocol properties on `{0, 1, 2} × {0, 1, 2} → {0, 1}` (simultaneous send
   on `(0, 0)` and `(1, 1)`, send/receive on `(1, 2)`, and silent-round undefined output on
   `(2, 2)`).
2. **Unaugmented vertical-split `15 + 10` obstacle**: explicit bipartitions of Bob's inputs for
   `maliciousM` (`Fin 15`) and `maliciousU` (`MaliciousBob`) meeting `15` and `10` (`≤ 16`) of the
   `25` horizontal fooling rectangles, motivating the `29`-rectangle vertical augmentation.
3. **Component expansion, complement duality, and `13`-to-`17` vertical neighborhood bound**:
   closed-neighborhood expansion bounds `Γ'(n)` and `Γ(n)` on `vertCompGraph` (including complement
   duality, full Table 1 exact values, `13`-to-`17` closed-neighborhood expansion on
   `vertModelGraph`, `vertAdjGraphU`, and `vertAdjGraphM`, sharpness witnesses attaining `17`, and
   vertical-partition cross-fooling lower bounds for `maliciousU` and `maliciousM`).
4. **30-rectangle monochromatic partition and 30-element cross-fooling set of `maliciousS`**:
   explicit partition of `Fin 15 × Fin 13` into `30` pairwise disjoint monochromatic combinatorial
   rectangles (`6` for value `0` and `2` for each of the `12` attained nonzero values), together
   with a `30`-element cross-fooling transversal proving that no monochromatic rectangle cover of
   `maliciousS` uses fewer than `30` rectangles.
5. **Main total-function separation (`maliciousU` and `maliciousM`)**: proof that both total
   functions `maliciousU` (`144 × 17`) and `maliciousM` (`29 × 15`) have exact classical
   communication complexity `6` and malicious-adversary half-duplex communication complexity at most
   `5`.

## Main declarations

- `Papers.arxiv_2405_16881.figPi5_protocol_properties`: 1-round half-duplex example verification.
- `Papers.arxiv_2405_16881.unaug_horizRect_vertical_split_fifteen_ten_M`,
  `Papers.arxiv_2405_16881.unaug_horizRect_vertical_split_fifteen_ten_U`: `15 + 10` vertical
  bipartition obstacle on the `25` unaugmented horizontal fooling rectangles.
- `Papers.arxiv_2405_16881.vertGamma'`, `Papers.arxiv_2405_16881.vertGammaCount`,
  `Papers.arxiv_2405_16881.vertComp_complement_duality`,
  `Papers.arxiv_2405_16881.card_vertGamma'_ge_four_of_card_eq_one`,
  `Papers.arxiv_2405_16881.card_vertGamma'_ge_seven_of_card_eq_four`,
  `Papers.arxiv_2405_16881.card_vertGamma'_ge_nine_of_card_eq_six`,
  `Papers.arxiv_2405_16881.card_vertGamma'_ge_ten_of_card_eq_seven`,
  `Papers.arxiv_2405_16881.vertGammaCount_ge_thirteen_of_card_eq_nine`,
  `Papers.arxiv_2405_16881.table1_vertComp_expansion`: component expansion bounds and Table 1.
- `Papers.arxiv_2405_16881.card_closedNeighbor_vertModelGraph_ge_seventeen`,
  `Papers.arxiv_2405_16881.card_closedNeighbor_leftComp_insert_r15_eq_seventeen`,
  `Papers.arxiv_2405_16881.card_closedNeighbor_clique4_union_nine_left_eq_seventeen`,
  `Papers.arxiv_2405_16881.vertical_partition_crossFooling_maliciousU`,
  `Papers.arxiv_2405_16881.vertical_partition_crossFooling_maliciousM`: `13`-to-`17` vertical
  expansion, sharpness witnesses, and vertical bipartition cross-fooling bounds.
- `Papers.arxiv_2405_16881.maliciousSMonoRect`,
  `Papers.arxiv_2405_16881.maliciousS_partition_thirty_monochromatic`,
  `Papers.arxiv_2405_16881.maliciousSFoolingFinset`,
  `Papers.arxiv_2405_16881.isCrossFoolingSet_maliciousSFoolingFinset`,
  `Papers.arxiv_2405_16881.thirty_le_monochromatic_cover_maliciousS`: `30`-rectangle
  monochromatic partition and matching `30`-element cross-fooling lower bound for `maliciousS`.
- `Papers.arxiv_2405_16881.six_le_classicalComplexity_maliciousU`,
  `Papers.arxiv_2405_16881.six_le_classicalComplexity_maliciousM`,
  `Papers.arxiv_2405_16881.classicalComplexity_maliciousU`,
  `Papers.arxiv_2405_16881.classicalComplexity_maliciousM`,
  `Papers.arxiv_2405_16881.maliciousU_separation`,
  `Papers.arxiv_2405_16881.maliciousM_separation`,
  `Papers.arxiv_2405_16881.exists_total_classical_six_halfDuplex_le_five`: classical lower bound
  `≥ 6` and exact `6` vs `≤ 5` total-function separation against malicious adversaries.

## Source correspondence

- `main-eng.tex` (`arXiv:2405.16881`):
  - Section 2, Figure `\label{pi-5}` (`mp/pi-5.pdf`, `mp/pi-6.pdf`, lines 485–503): 1-round
    half-duplex protocol on `{0, 1, 2} × {0, 1, 2} → {0, 1}`.
  - Section 5, Theorem `\label{th-main}` (lines 1112–1116) and Section 5.2, Theorem `\label{th3}`
    (lines 1728–1730): main total-function separation (`classical = 6`, `half-duplex ≤ 5`).
  - Section 5.2, Figures `\label{pic4}` and `\label{pic5}` (lines 1732–1815): `30`-rectangle
    monochromatic partition of `S` and `30`-element fooling-set optimality.
  - Section 5.2.2 (lines 2048–2066, `Fig. \ref{pic2a}`): `15 + 10` vertical-partition obstacle on
    the `25` horizontal fooling rectangles.
  - Section 5.2.2, Lemma `\label{l5}` (lines 2184–2192) and Appendix (lines 2551–2727): sharpness
    examples (lines 2555–2557), Table `\label{t1}` (lines 2568–2604), Lemma `\label{l7}` (lines
    2606–2613), proof of Lemma `\label{l5}` (lines 2615–2659), and proof of Lemma `\label{l7}`
    (lines 2661–2727; line 2725 writes `\Gamma'(n) = \Gamma(n) + 1` with `\Gamma'` and `\Gamma`
    transposed, repaired in `vertGammaCount_eq_card_vertGamma'_add_one`).

## Formalization Notes

- **Appendix, Proof of Lemma 11(e) (`\label{l7}`, `main-eng.tex:2606, 2725`)**: Line 2725 writes
  `\Gamma'(n) = \Gamma(n) + 1` for `n ≥ 7`, transposing `\Gamma'` and `\Gamma` relative to the
  definition (`main-eng.tex:2562–2565`) and Table `\ref{t1}` (`main-eng.tex:2588–2598`), where
  `\Gamma(A)` counts `S_0` and `\Gamma'(A)` omits `S_0`. Formalized with the exact identity
  `vertGammaCount B = (vertGamma' B).card + 1` for `7 ≤ B.card`
  (`vertGammaCount_eq_card_vertGamma'_add_one`) and negated literal transpose witness
  (`errata_l7e_gamma_transpose_discrepancy`).
-/

public section

namespace Papers.arxiv_2405_16881

open CommunicationComplexity

/-! ### Section 2: Figure `pi-5` One-Round Half-Duplex Protocol Properties -/

/-- Verification of the 1-round half-duplex protocol `sampleOneRoundProtocol` computing
`sampleOneRoundPartialFun` on `Fin 3 × Fin 3 → Option Bool`: depth `1`, malicious correctness, exact
malicious half-duplex complexity `1`, simultaneous-send outputs `false` on `(0, 0)` and `true` on
`(1, 1)`, send/receive output `true` on `(1, 2)`, and undefined output on the silent pair `(2, 2)`
under silent bits `(false, false)`. -/
theorem figPi5_protocol_properties :
    sampleOneRoundProtocol.depth = 1 ∧
      sampleOneRoundProtocol.ComputesMalicious sampleOneRoundPartialFun ∧
      halfDuplexComplexity sampleOneRoundPartialFun = 1 ∧
      (∀ adv : ℕ → Bool × Bool,
        sampleOneRoundProtocol.runGlobal adv 0 0 = some false ∧
        sampleOneRoundProtocol.runGlobal adv 1 1 = some true ∧
        sampleOneRoundProtocol.runGlobal adv 1 2 = some true) ∧
      sampleOneRoundProtocol.runGlobal (fun _ ↦ (false, false)) 2 2 = none :=
  ⟨sampleOneRoundProtocol_depth, sampleOneRoundProtocol_computesMalicious,
    halfDuplexComplexity_sampleOneRoundPartialFun,
    fun adv ↦ ⟨sampleOneRoundProtocol_computesMalicious 0 0 false
        (by rw [sampleOneRoundPartialFun_def]; rfl) adv,
      sampleOneRoundProtocol_computesMalicious 1 1 true
        (by rw [sampleOneRoundPartialFun_def]; rfl) adv,
      sampleOneRoundProtocol_computesMalicious 1 2 true
        (by rw [sampleOneRoundPartialFun_def]; rfl) adv⟩,
    sampleOneRoundProtocol_silent_none⟩

/-! ### Section 5.2.2: Unaugmented `15 + 10` Vertical-Split Obstruction -/

/-- Left Bob column block `{0, 1, 2, 3, 4, 8, 9, 10}` of `M`, joining the `\mathtt{r}` column `0`
(`{S_1, S_4, S_{11}, S_{14}}`) with the `\phi(\Lambda) = 0` columns `{1, 2, 3, 4, 8, 9, 10}`. -/
@[expose] def unaugVertLeftColsM : Finset (Fin 15) := {0, 1, 2, 3, 4, 8, 9, 10}

/-- Right Bob column block `{5, 6, 7, 11, 12, 13, 14}` of `M`, consisting of the `\phi(\Lambda) = 1`
columns. -/
@[expose] def unaugVertRightColsM : Finset (Fin 15) := {5, 6, 7, 11, 12, 13, 14}

/-- Boolean indicator of the left Bob input block of `U` (`.recv` or `φ.lam = false`). -/
@[expose] def unaugVertLeftBobCheck : MaliciousBob → Bool
  | .recv => true
  | .send _ φ => !φ.lam

/-- Left Bob input set of `U` joining `.recv` with `.send i φ` where `φ.lam = false`. -/
def unaugVertLeftBobU : Set MaliciousBob :=
  {y | unaugVertLeftBobCheck y = true}

/-- Right Bob input set of `U` consisting of `.send i φ` where `φ.lam = true`. -/
def unaugVertRightBobU : Set MaliciousBob :=
  {y | unaugVertLeftBobCheck y = false}

private def hitsLeftColsM (k : HorizRectIdx) : Bool :=
  decide (∃ j ∈ unaugVertLeftColsM, horizBobCheck k (maliciousMBob j) = true)

private def hitsRightColsM (k : HorizRectIdx) : Bool :=
  decide (∃ j ∈ unaugVertRightColsM, horizBobCheck k (maliciousMBob j) = true)

/-- **Unaugmented Vertical-Split Obstruction on `M`**: `unaugVertLeftColsM` and
`unaugVertRightColsM` partition `Fin 15`, and among the `25` horizontal fooling rectangles
`horizRectM`, exactly `15` (`≤ 2 ^ 4`) intersect the left sub-matrix and `10` (`≤ 2 ^ 4`) intersect
the right sub-matrix. -/
theorem unaug_horizRect_vertical_split_fifteen_ten_M :
    unaugVertLeftColsM ∪ unaugVertRightColsM = Finset.univ ∧
      Disjoint unaugVertLeftColsM unaugVertRightColsM ∧
      (Finset.univ.filter fun k : HorizRectIdx ↦
        ∃ j ∈ unaugVertLeftColsM, j ∈ horizBobSetM k).card = 15 ∧
      (Finset.univ.filter fun k : HorizRectIdx ↦
        ∃ j ∈ unaugVertRightColsM, j ∈ horizBobSetM k).card = 10 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have heq : (Finset.univ.filter fun k : HorizRectIdx ↦
        ∃ j ∈ unaugVertLeftColsM, j ∈ horizBobSetM k) =
        Finset.univ.filter fun k ↦ hitsLeftColsM k = true := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_horizBobSetM,
        ← horizBobCheck_eq_true_iff, hitsLeftColsM, decide_eq_true_eq]
    rw [heq]; decide
  · have heq : (Finset.univ.filter fun k : HorizRectIdx ↦
        ∃ j ∈ unaugVertRightColsM, j ∈ horizBobSetM k) =
        Finset.univ.filter fun k ↦ hitsRightColsM k = true := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_horizBobSetM,
        ← horizBobCheck_eq_true_iff, hitsRightColsM, decide_eq_true_eq]
    rw [heq]; decide

/-- Decidable membership in `unaugVertLeftBobU`. -/
instance instDecidableMemUnaugVertLeftBobU (y : MaliciousBob) :
    Decidable (y ∈ unaugVertLeftBobU) :=
  inferInstanceAs (Decidable (unaugVertLeftBobCheck y = true))

/-- Decidable membership in `unaugVertRightBobU`. -/
instance instDecidableMemUnaugVertRightBobU (y : MaliciousBob) :
    Decidable (y ∈ unaugVertRightBobU) :=
  inferInstanceAs (Decidable (unaugVertLeftBobCheck y = false))

private lemma exists_bob_left_iff_colsM (k : HorizRectIdx) :
    (∃ y : MaliciousBob, y ∈ unaugVertLeftBobU ∧ y ∈ horizBobSetU k) ↔
      ∃ j ∈ unaugVertLeftColsM, j ∈ horizBobSetM k := by
  have hin : ∀ j ∈ unaugVertLeftColsM, unaugVertLeftBobCheck (maliciousMBob j) = true := by decide
  have hmem : ∀ (u : HorizRectIdx) (i b0 b1 : Bool),
      horizBobCheck u (.send i ⟨false, b0, b1⟩) = true → hitsLeftColsM u = true := by decide
  refine ⟨fun ⟨y, hyL, hyk⟩ ↦ ?_, fun ⟨j, hjL, hjk⟩ ↦ ⟨maliciousMBob j, hin j hjL, hjk⟩⟩
  cases y with
  | recv => exact ⟨0, by decide, hyk⟩
  | send i φ =>
    rcases φ with ⟨lam, b0, b1⟩
    change (!lam) = true at hyL
    rw [← horizBobCheck_eq_true_iff] at hyk
    have hk := hmem k i b0 b1 ((Bool.not_eq_true' lam).mp hyL ▸ hyk)
    obtain ⟨j, hjL, hjk⟩ := of_decide_eq_true hk
    exact ⟨j, hjL, (horizBobCheck_eq_true_iff k _).mp hjk⟩

private lemma exists_bob_right_iff_colsM (k : HorizRectIdx) :
    (∃ y : MaliciousBob, y ∈ unaugVertRightBobU ∧ y ∈ horizBobSetU k) ↔
      ∃ j ∈ unaugVertRightColsM, j ∈ horizBobSetM k := by
  have hin : ∀ j ∈ unaugVertRightColsM, unaugVertLeftBobCheck (maliciousMBob j) = false := by decide
  have hmem : ∀ (u : HorizRectIdx) (i b0 b1 : Bool),
      horizBobCheck u (.send i ⟨true, b0, b1⟩) = true → hitsRightColsM u = true := by decide
  refine ⟨fun ⟨y, hyR, hyk⟩ ↦ ?_, fun ⟨j, hjR, hjk⟩ ↦ ⟨maliciousMBob j, hin j hjR, hjk⟩⟩
  cases y with
  | recv => exact Bool.noConfusion (hyR : true = false)
  | send i φ =>
    rcases φ with ⟨lam, b0, b1⟩
    change (!lam) = false at hyR
    rw [← horizBobCheck_eq_true_iff] at hyk
    have hlam : lam = true := by cases lam <;> [cases hyR; rfl]
    have hk := hmem k i b0 b1 (hlam ▸ hyk)
    obtain ⟨j, hjR, hjk⟩ := of_decide_eq_true hk
    exact ⟨j, hjR, (horizBobCheck_eq_true_iff k _).mp hjk⟩

/-- **Unaugmented Vertical-Split Obstruction on `U`**: `unaugVertLeftBobU` and `unaugVertRightBobU`
form a disjoint cover of `MaliciousBob` whose left and right parts meet `15` and `10` of the `25`
horizontal fooling rectangles `horizRectU`, respectively. -/
theorem unaug_horizRect_vertical_split_fifteen_ten_U :
    unaugVertLeftBobU ∪ unaugVertRightBobU = Set.univ ∧
      Disjoint unaugVertLeftBobU unaugVertRightBobU ∧
      (Finset.univ.filter fun k : HorizRectIdx ↦
        ∃ y : MaliciousBob, y ∈ unaugVertLeftBobU ∧ y ∈ horizBobSetU k).card = 15 ∧
      (Finset.univ.filter fun k : HorizRectIdx ↦
        ∃ y : MaliciousBob, y ∈ unaugVertRightBobU ∧ y ∈ horizBobSetU k).card = 10 := by
  obtain ⟨_, _, h15, h10⟩ := unaug_horizRect_vertical_split_fifteen_ten_M
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y; simp only [Set.mem_union, Set.mem_univ, iff_true, unaugVertLeftBobU,
      unaugVertRightBobU, Set.mem_ofPred]
    cases unaugVertLeftBobCheck y <;> simp
  · rw [Set.disjoint_left]
    intro y hL hR
    exact Bool.false_ne_true (hR.symm.trans hL)
  · rw [← h15]
    exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ exists_bob_left_iff_colsM k)
  · rw [← h10]
    exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ exists_bob_right_iff_colsM k)

/-! ### Component Closed-Neighborhood Expansion (`Γ'` and `Γ`) and Complement Duality -/

/-- Closed neighborhood `Γ'(B)` of `B` inside the `12`-vertex component graph `vertCompGraph`. -/
noncomputable def vertGamma' (B : Finset VertCompNode) : Finset VertCompNode :=
  vertCompGraph.finsetClosedNeighborFinset B

lemma vertGamma'_def (B : Finset VertCompNode) :
    vertGamma' B = vertCompGraph.finsetClosedNeighborFinset B := by rfl

@[simp] lemma mem_vertGamma' {B : Finset VertCompNode} {u : VertCompNode} :
    u ∈ vertGamma' B ↔ u ∈ B ∨ ∃ v ∈ B, vertCompGraph.Adj v u := by
  rw [vertGamma'_def, SimpleGraph.mem_finsetClosedNeighborFinset]

/-- Total vertical neighborhood count `Γ(B)` of a subset `B` of one `12`-vertex component, counting
`s0` when `B` meets `vertCompS0Neighbors`. -/
noncomputable def vertGammaCount (B : Finset VertCompNode) : ℕ :=
  (vertGamma' B).card + if (B ∩ vertCompS0Neighbors).Nonempty then 1 else 0

lemma vertGammaCount_def (B : Finset VertCompNode) :
    vertGammaCount B =
      (vertGamma' B).card + if (B ∩ vertCompS0Neighbors).Nonempty then 1 else 0 := by rfl

private def compClosedNhd (v : VertCompNode) : Finset VertCompNode :=
  Finset.univ.filter fun w ↦ w = v ∨ vertCompAdjBool v w = true

private lemma closedNeighborFinset_vertCompGraph_eq (v : VertCompNode) :
    vertCompGraph.closedNeighborFinset v = compClosedNhd v := by
  ext w; simp [compClosedNhd]

private lemma vertGamma'_eq_biUnion (B : Finset VertCompNode) :
    vertGamma' B = B.biUnion compClosedNhd := by
  rw [vertGamma'_def, vertCompGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  exact Finset.biUnion_congr rfl fun v _ ↦ closedNeighborFinset_vertCompGraph_eq v

/-- Closed neighborhoods `vertGamma'` are monotone with respect to subset inclusion. -/
lemma vertGamma'_mono {B₁ B₂ : Finset VertCompNode} (h : B₁ ⊆ B₂) :
    vertGamma' B₁ ⊆ vertGamma' B₂ := by
  intro u hu
  rcases mem_vertGamma'.mp hu with hu1 | ⟨v, hv1, hadj⟩
  · exact mem_vertGamma'.mpr (Or.inl (h hu1))
  · exact mem_vertGamma'.mpr (Or.inr ⟨v, h hv1, hadj⟩)

private lemma card_vertGamma'_ge_of_forall_eq {m n : ℕ}
    (hmn : ∀ B : Finset VertCompNode, B.card = m → n ≤ (vertGamma' B).card)
    {B : Finset VertCompNode} (hB : m ≤ B.card) :
    n ≤ (vertGamma' B).card := by
  obtain ⟨B₀, hsub, hcard⟩ := Finset.exists_subset_card_eq hB
  exact (hmn B₀ hcard).trans (Finset.card_le_card (vertGamma'_mono hsub))

/-- **Complement Duality on `vertCompGraph`**: if every `m`-element subset of `VertCompNode`
(`m ≤ 12`) has closed neighborhood of size at least `n` (`1 ≤ n ≤ 13`), then every
`(13 - n)`-element subset of `VertCompNode` has closed neighborhood of size at least `13 - m`. -/
theorem vertComp_complement_duality {m n : ℕ} (hm : m ≤ 12) (hn₁ : 1 ≤ n) (hn₂ : n ≤ 13)
    (hmn : ∀ B : Finset VertCompNode, B.card = m → n ≤ (vertGamma' B).card)
    (A : Finset VertCompNode) (hA : A.card = 13 - n) :
    13 - m ≤ (vertGamma' A).card := by
  by_contra hlt
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have h0 : n ≤ (vertGamma' ∅).card := hmn ∅ (by simp [hm_zero])
    rw [vertGamma'_def, SimpleGraph.finsetClosedNeighborFinset_empty, Finset.card_empty] at h0
    omega
  have hle : (vertGamma' A).card ≤ 12 - m := by omega
  let C : Finset VertCompNode := Finset.univ \ vertGamma' A
  have hC_card : m ≤ C.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertCompNode]
    omega
  obtain ⟨B, hBC, hB_card⟩ := Finset.exists_subset_card_eq hC_card
  have hB_sub : vertGamma' B ⊆ Finset.univ \ A := by
    intro u hu
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ u, fun huA ↦ ?_⟩
    rcases mem_vertGamma'.mp hu with huB | ⟨v, hvB, hadj⟩
    · exact (Finset.mem_sdiff.mp (hBC huB)).2 (mem_vertGamma'.mpr (Or.inl huA))
    · exact (Finset.mem_sdiff.mp (hBC hvB)).2
        (mem_vertGamma'.mpr (Or.inr ⟨u, huA, hadj.symm⟩))
  have hB_upper : (vertGamma' B).card ≤ n - 1 := by
    have hc := Finset.card_le_card hB_sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertCompNode,
      hA] at hc
    omega
  have hB_lower := hmn B hB_card
  omega

/-- Every singleton (`1`-element subset) in `VertCompNode` has at least `4` closed neighbors. -/
theorem card_vertGamma'_ge_four_of_card_eq_one (B : Finset VertCompNode) (hB : B.card = 1) :
    4 ≤ (vertGamma' B).card := by
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hB
  rw [vertGamma'_eq_biUnion, Finset.singleton_biUnion]
  revert u; decide

private def vertOvalsFinset : Finset VertCompNode :=
  {.r2, .r3, .s2, .s3, .r6, .r7, .s6, .s7}

private def vertNonOvalsFinset : Finset VertCompNode :=
  {.r0, .r1, .r4, .r5}

private lemma subset_vertNonOvalsFinset_of_disjoint {B : Finset VertCompNode}
    (hd : Disjoint B vertOvalsFinset) : B ⊆ vertNonOvalsFinset := by
  intro x hx
  have hxnot : x ∉ vertOvalsFinset := Finset.disjoint_left.mp hd hx
  revert hxnot; cases x <;> decide

private def twinPartner : VertCompNode → VertCompNode
  | .r2 => .r3 | .r3 => .r2 | .s2 => .s3 | .s3 => .s2
  | .r6 => .r7 | .r7 => .r6 | .s6 => .s7 | .s7 => .s6
  | x => x

private lemma twinPartner_ne {v : VertCompNode} (hv : v ∈ vertOvalsFinset) :
    twinPartner v ≠ v := by revert v hv; decide

private lemma compClosedNhd_twinPartner {v : VertCompNode} (hv : v ∈ vertOvalsFinset) :
    compClosedNhd v = compClosedNhd (twinPartner v) := by revert v hv; decide

private lemma exists_twin_subset_le_card_vertGamma' {x y : VertCompNode}
    (htwin : compClosedNhd x = compClosedNhd y) {B : Finset VertCompNode}
    (hx : x ∈ B) (hcard : 2 ≤ B.card) :
    ∃ B' : Finset VertCompNode, B'.card = B.card ∧ x ∈ B' ∧ y ∈ B' ∧
      (vertGamma' B').card ≤ (vertGamma' B).card := by
  by_cases hy : y ∈ B
  · exact ⟨B, rfl, hx, hy, le_rfl⟩
  · have hpos : 0 < (B.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
    have hzB : z ∈ B := (Finset.mem_erase.mp hz).2
    let B' : Finset VertCompNode := insert y (B.erase z)
    have hy_not_ez : y ∉ B.erase z := fun hm ↦ hy (Finset.mem_of_mem_erase hm)
    have hx_ez : x ∈ B.erase z := Finset.mem_erase.mpr ⟨hzx.symm, hx⟩
    refine ⟨B', ?_, Finset.mem_insert_of_mem hx_ez, Finset.mem_insert_self y _, ?_⟩
    · rw [Finset.card_insert_of_notMem hy_not_ez, Finset.card_erase_of_mem hzB]; omega
    · rw [vertGamma'_eq_biUnion, vertGamma'_eq_biUnion]
      refine Finset.card_le_card (Finset.biUnion_subset.mpr fun w hw ↦ ?_)
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · rw [← htwin]; exact Finset.subset_biUnion_of_mem compClosedNhd hx
      · exact Finset.subset_biUnion_of_mem compClosedNhd (Finset.mem_of_mem_erase hw')

private lemma oval3_card_ge_six {v u : VertCompNode} (hv : v ∈ vertOvalsFinset)
    (huv : u ≠ v) (hut : u ≠ twinPartner v) :
    6 ≤ (({v, twinPartner v, u} : Finset VertCompNode).biUnion compClosedNhd).card := by
  revert v u hv huv hut; decide

private lemma oval4_card_ge_seven {v u w : VertCompNode} (hv : v ∈ vertOvalsFinset)
    (huv : u ≠ v) (hut : u ≠ twinPartner v) (hwv : w ≠ v) (hwt : w ≠ twinPartner v)
    (huw : u ≠ w) :
    7 ≤ (({v, twinPartner v, u, w} : Finset VertCompNode).biUnion compClosedNhd).card := by
  fin_cases v <;> first
    | exact absurd hv (by decide)
    | (fin_cases u <;> revert w hv huv hut hwv hwt huw <;> decide)

/-- Every `3`-element subset in `VertCompNode` has at least `6` closed neighbors. -/
theorem card_vertGamma'_ge_six_of_card_eq_three (B : Finset VertCompNode) (hB : B.card = 3) :
    6 ≤ (vertGamma' B).card := by
  by_cases hd : Disjoint B vertOvalsFinset
  · have hsub := subset_vertNonOvalsFinset_of_disjoint hd
    have hdiff_card : (vertNonOvalsFinset \ B).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hB]; rfl
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff_card
    have hw_mem : w ∈ vertNonOvalsFinset :=
      (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
    have hBeq : vertNonOvalsFinset.erase w ⊆ B := fun z hz ↦ by
      rcases Finset.mem_erase.mp hz with ⟨hzw, hzN⟩
      by_contra hzB
      exact hzw (Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨hzN, hzB⟩))
    have hcheck : ∀ u ∈ vertNonOvalsFinset,
        6 ≤ ((vertNonOvalsFinset.erase u).biUnion compClosedNhd).card := by decide
    have h6 := hcheck w hw_mem; rw [← vertGamma'_eq_biUnion] at h6
    exact h6.trans (Finset.card_le_card (vertGamma'_mono hBeq))
  · obtain ⟨v, hvB, hvO⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨B', hc, hx, hy, hle⟩ :=
      exists_twin_subset_le_card_vertGamma' (compClosedNhd_twinPartner hvO) hvB (by omega)
    have hy_ex : twinPartner v ∈ B'.erase v := Finset.mem_erase.mpr ⟨twinPartner_ne hvO, hy⟩
    have hR_card : ((B'.erase v).erase (twinPartner v)).card = 1 := by
      rw [Finset.card_erase_of_mem hy_ex, Finset.card_erase_of_mem hx, hc, hB]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hR_card
    have hu_mem : u ∈ (B'.erase v).erase (twinPartner v) := hu_eq ▸ Finset.mem_singleton_self u
    have huy : u ≠ twinPartner v := (Finset.mem_erase.mp hu_mem).1
    have hux : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_mem).2).1
    have huB' : u ∈ B' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu_mem)
    have hsub3 : ({v, twinPartner v, u} : Finset VertCompNode) ⊆ B' := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy
        · exact Finset.mem_singleton.mp hz ▸ huB'
    have h6 := oval3_card_ge_six hvO hux huy; rw [← vertGamma'_eq_biUnion] at h6
    exact (h6.trans (Finset.card_le_card (vertGamma'_mono hsub3))).trans hle

/-- Every `4`-element subset in `VertCompNode` has at least `7` closed neighbors. -/
theorem card_vertGamma'_ge_seven_of_card_eq_four (B : Finset VertCompNode) (hB : B.card = 4) :
    7 ≤ (vertGamma' B).card := by
  by_cases hd : Disjoint B vertOvalsFinset
  · have hsub := subset_vertNonOvalsFinset_of_disjoint hd
    have hBeq : B = vertNonOvalsFinset :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hB]; decide)
    rw [hBeq, vertGamma'_eq_biUnion]; decide
  · obtain ⟨v, hvB, hvO⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨B', hc, hx, hy, hle⟩ :=
      exists_twin_subset_le_card_vertGamma' (compClosedNhd_twinPartner hvO) hvB (by omega)
    have hy_ex : twinPartner v ∈ B'.erase v := Finset.mem_erase.mpr ⟨twinPartner_ne hvO, hy⟩
    have hR_card : ((B'.erase v).erase (twinPartner v)).card = 2 := by
      rw [Finset.card_erase_of_mem hy_ex, Finset.card_erase_of_mem hx, hc, hB]
    obtain ⟨u, w, huw, huw_eq⟩ := Finset.card_eq_two.mp hR_card
    have hu_mem : u ∈ (B'.erase v).erase (twinPartner v) := huw_eq ▸ Finset.mem_insert_self u {w}
    have hw_mem : w ∈ (B'.erase v).erase (twinPartner v) :=
      huw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    have huy : u ≠ twinPartner v := (Finset.mem_erase.mp hu_mem).1
    have hux : u ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_mem).2).1
    have huB' : u ∈ B' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu_mem)
    have hwy : w ≠ twinPartner v := (Finset.mem_erase.mp hw_mem).1
    have hwx : w ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
    have hwB' : w ∈ B' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
    have hsub4 : ({v, twinPartner v, u, w} : Finset VertCompNode) ⊆ B' := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact huB'
          · exact Finset.mem_singleton.mp hz ▸ hwB'
    have h7 := oval4_card_ge_seven hvO hux huy hwx hwy huw; rw [← vertGamma'_eq_biUnion] at h7
    exact (h7.trans (Finset.card_le_card (vertGamma'_mono hsub4))).trans hle

/-- Every `6`-element subset in `VertCompNode` has at least `9` closed neighbors (by complement
duality from `Γ'(4) ≥ 7`). -/
theorem card_vertGamma'_ge_nine_of_card_eq_six (B : Finset VertCompNode) (hB : B.card = 6) :
    9 ≤ (vertGamma' B).card :=
  vertComp_complement_duality (m := 4) (n := 7) (by omega) (by omega) (by omega)
    card_vertGamma'_ge_seven_of_card_eq_four B hB

/-- Every `7`-element subset in `VertCompNode` has at least `10` closed neighbors (by complement
duality from `Γ'(3) ≥ 6`). -/
theorem card_vertGamma'_ge_ten_of_card_eq_seven (B : Finset VertCompNode) (hB : B.card = 7) :
    10 ≤ (vertGamma' B).card :=
  vertComp_complement_duality (m := 3) (n := 6) (by omega) (by omega) (by omega)
    card_vertGamma'_ge_six_of_card_eq_three B hB

/-- Every subset `B` of `VertCompNode` of cardinality at least `7` intersects
`vertCompS0Neighbors` (`6` vertices, so its complement has size `6 < 7`). -/
theorem inter_vertCompS0Neighbors_nonempty_of_seven_le (B : Finset VertCompNode)
    (hB : 7 ≤ B.card) : (B ∩ vertCompS0Neighbors).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
  have hsub : B ⊆ Finset.univ \ vertCompS0Neighbors := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hemp hx⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertCompNode,
    card_vertCompS0Neighbors] at hle
  omega

/-- For every subset `B` of `VertCompNode` with `7 ≤ B.card`, `B` meets `vertCompS0Neighbors` and
hence `vertGammaCount B = (vertGamma' B).card + 1`. -/
theorem vertGammaCount_eq_card_vertGamma'_add_one (B : Finset VertCompNode) (hB : 7 ≤ B.card) :
    vertGammaCount B = (vertGamma' B).card + 1 := by
  have hs0 := inter_vertCompS0Neighbors_nonempty_of_seven_le B hB
  rw [vertGammaCount_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hs0 hnot]

/-- Witness that no `B : Finset VertCompNode` with `7 ≤ B.card` satisfies
`(vertGamma' B).card = vertGammaCount B + 1`, whereas `Finset.univ` (`card = 12`) attains
`(vertGamma' Finset.univ).card = 12` and `vertGammaCount Finset.univ = 13`. -/
theorem errata_l7e_gamma_transpose_discrepancy :
    (∀ B : Finset VertCompNode, 7 ≤ B.card → (vertGamma' B).card ≠ vertGammaCount B + 1) ∧
      (Finset.univ : Finset VertCompNode).card = 12 ∧
      (vertGamma' Finset.univ).card = 12 ∧
      vertGammaCount Finset.univ = 13 := by
  have hcard : (Finset.univ : Finset VertCompNode).card = 12 :=
    Finset.card_univ.trans card_vertCompNode
  have huniv : vertGamma' Finset.univ = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _) fun u _ ↦
      mem_vertGamma'.mpr (Or.inl (Finset.mem_univ u))
  refine ⟨fun B hB ↦ by rw [vertGammaCount_eq_card_vertGamma'_add_one B hB]; omega,
    hcard, huniv.symm ▸ hcard, ?_⟩
  rw [vertGammaCount_eq_card_vertGamma'_add_one Finset.univ (by omega), huniv, hcard]

/-- Every `9`-element subset in `VertCompNode` dominates all `12` component vertices (by complement
duality from `Γ'(1) ≥ 4`) and intersects `vertCompS0Neighbors`. -/
theorem card_vertGamma'_eq_twelve_and_s0_of_card_eq_nine (B : Finset VertCompNode)
    (hB : B.card = 9) :
    12 ≤ (vertGamma' B).card ∧ (B ∩ vertCompS0Neighbors).Nonempty :=
  ⟨vertComp_complement_duality (m := 1) (n := 4) (by omega) (by omega) (by omega)
      card_vertGamma'_ge_four_of_card_eq_one B hB,
    inter_vertCompS0Neighbors_nonempty_of_seven_le B (by omega)⟩

/-- Every `9`-element subset `B` of `VertCompNode` satisfies `13 ≤ vertGammaCount B`. -/
theorem vertGammaCount_ge_thirteen_of_card_eq_nine (B : Finset VertCompNode) (hB : B.card = 9) :
    13 ≤ vertGammaCount B := by
  obtain ⟨h12, _⟩ := card_vertGamma'_eq_twelve_and_s0_of_card_eq_nine B hB
  rw [vertGammaCount_eq_card_vertGamma'_add_one B (by omega)]; omega

private lemma vertGammaCount_mono {B₁ B₂ : Finset VertCompNode} (h : B₁ ⊆ B₂) :
    vertGammaCount B₁ ≤ vertGammaCount B₂ := by
  rw [vertGammaCount_def, vertGammaCount_def]
  have hc := Finset.card_le_card (vertGamma'_mono h)
  by_cases h1 : (B₁ ∩ vertCompS0Neighbors).Nonempty
  · have h2 : (B₂ ∩ vertCompS0Neighbors).Nonempty :=
      h1.mono (Finset.inter_subset_inter h Finset.Subset.rfl)
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]; omega
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1]; omega

private lemma card_vertGamma'_ge_five_and_six_of_card_eq_two (B : Finset VertCompNode)
    (hB : B.card = 2) : 5 ≤ (vertGamma' B).card ∧ 6 ≤ vertGammaCount B := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hB
  have hcheck : ∀ x y : VertCompNode, x ≠ y →
      5 ≤ (({x, y} : Finset VertCompNode).biUnion compClosedNhd).card ∧
      6 ≤ (({x, y} : Finset VertCompNode).biUnion compClosedNhd).card +
        if (({x, y} : Finset VertCompNode) ∩ vertCompS0Neighbors).Nonempty then 1 else 0 := by
    intro x y hxy; fin_cases x <;> revert y hxy <;> decide
  rw [vertGammaCount_def, vertGamma'_eq_biUnion]
  exact hcheck u v huv

private lemma card_vertGamma'_ge_eleven_of_card_eq_eight (B : Finset VertCompNode)
    (hB : B.card = 8) : 11 ≤ (vertGamma' B).card :=
  vertComp_complement_duality (m := 2) (n := 5) (by omega) (by omega) (by omega)
    (fun A hA ↦ (card_vertGamma'_ge_five_and_six_of_card_eq_two A hA).1) B hB

private lemma vertGammaCount_ge_eight_of_card_eq_four (B : Finset VertCompNode)
    (hB : B.card = 4) : 8 ≤ vertGammaCount B := by
  have h7 := card_vertGamma'_ge_seven_of_card_eq_four B hB
  by_cases hs0 : (B ∩ vertCompS0Neighbors).Nonempty
  · rw [vertGammaCount_def, ite_eq_left_iff.mpr fun hn ↦ absurd hs0 hn]; omega
  · have hsub : B ⊆ ({.r0, .r5, .s2, .s3, .s6, .s7} : Finset VertCompNode) := by
      intro x hx
      have hxnot : x ∉ vertCompS0Neighbors := fun hm ↦ hs0 ⟨x, Finset.mem_inter.mpr ⟨hx, hm⟩⟩
      revert hxnot; cases x <;> decide
    by_cases h2 : (B ∩ ({.s2, .s3} : Finset VertCompNode)).Nonempty
    · by_cases h6 : (B ∩ ({.s6, .s7} : Finset VertCompNode)).Nonempty
      · obtain ⟨u, hu⟩ := h2; obtain ⟨v, hv⟩ := h6
        rcases Finset.mem_inter.mp hu with ⟨huB, hu2⟩
        rcases Finset.mem_inter.mp hv with ⟨hvB, hv6⟩
        have hdom : ∀ a ∈ ({.s2, .s3} : Finset VertCompNode),
            ∀ b ∈ ({.s6, .s7} : Finset VertCompNode),
            12 ≤ (({a, b} : Finset VertCompNode).biUnion compClosedNhd).card := by decide
        have hpair : ({u, v} : Finset VertCompNode) ⊆ B := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact huB
          · exact Finset.mem_singleton.mp hz ▸ hvB
        have h12 := hdom u hu2 v hv6; rw [← vertGamma'_eq_biUnion] at h12
        have hle := h12.trans (Finset.card_le_card (vertGamma'_mono hpair))
        rw [vertGammaCount_def]; omega
      · have hsub4 : B ⊆ ({.r0, .r5, .s2, .s3} : Finset VertCompNode) := fun x hx ↦ by
          have hxn : x ∉ ({.s6, .s7} : Finset VertCompNode) :=
            fun hm ↦ h6 ⟨x, Finset.mem_inter.mpr ⟨hx, hm⟩⟩
          have hxs := hsub hx; revert hxs hxn; cases x <;> decide
        have hBeq : B = {.r0, .r5, .s2, .s3} :=
          Finset.eq_of_subset_of_card_le hsub4 (by rw [hB]; decide)
        have h8 : 8 ≤ (({.r0, .r5, .s2, .s3} : Finset VertCompNode).biUnion
            compClosedNhd).card := by decide
        rw [← vertGamma'_eq_biUnion, ← hBeq] at h8
        rw [vertGammaCount_def]; omega
    · have hsub4 : B ⊆ ({.r0, .r5, .s6, .s7} : Finset VertCompNode) := fun x hx ↦ by
        have hxn : x ∉ ({.s2, .s3} : Finset VertCompNode) :=
          fun hm ↦ h2 ⟨x, Finset.mem_inter.mpr ⟨hx, hm⟩⟩
        have hxs := hsub hx; revert hxs hxn; cases x <;> decide
      have hBeq : B = {.r0, .r5, .s6, .s7} :=
        Finset.eq_of_subset_of_card_le hsub4 (by rw [hB]; decide)
      have h8 : 8 ≤ (({.r0, .r5, .s6, .s7} : Finset VertCompNode).biUnion
          compClosedNhd).card := by decide
      rw [← vertGamma'_eq_biUnion, ← hBeq] at h8
      rw [vertGammaCount_def]; omega

private lemma vertGammaCount_ge_ten_of_card_eq_six (B : Finset VertCompNode)
    (hB : B.card = 6) : 10 ≤ vertGammaCount B := by
  have h9 := card_vertGamma'_ge_nine_of_card_eq_six B hB
  by_cases hs0 : (B ∩ vertCompS0Neighbors).Nonempty
  · rw [vertGammaCount_def, ite_eq_left_iff.mpr fun hn ↦ absurd hs0 hn]; omega
  · have hsub : B ⊆ ({.r0, .r5, .s2, .s3, .s6, .s7} : Finset VertCompNode) := by
      intro x hx
      have hxnot : x ∉ vertCompS0Neighbors := fun hm ↦ hs0 ⟨x, Finset.mem_inter.mpr ⟨hx, hm⟩⟩
      revert hxnot; cases x <;> decide
    have hBeq : B = {.r0, .r5, .s2, .s3, .s6, .s7} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hB]; decide)
    have hpair : ({.s2, .s6} : Finset VertCompNode) ⊆ B := by rw [hBeq]; decide
    have h12 : 12 ≤ (({.s2, .s6} : Finset VertCompNode).biUnion compClosedNhd).card := by decide
    rw [← vertGamma'_eq_biUnion] at h12
    have hle := h12.trans (Finset.card_le_card (vertGamma'_mono hpair))
    rw [vertGammaCount_def]; omega

/-- Exact minimum closed-neighborhood sizes `(Γ'(n), Γ(n))` (`1 ≤ n ≤ 12`) for the `12`-vertex
vertical component. -/
@[expose] def vertCompTable1 : ℕ → ℕ × ℕ
  | 1 => (4, 4) | 2 => (5, 6) | 3 => (6, 6) | 4 => (7, 8) | 5 => (7, 8) | 6 => (9, 10)
  | 7 => (10, 11) | 8 => (11, 12) | 9 => (12, 13) | 10 => (12, 13) | 11 => (12, 13)
  | 12 => (12, 13) | _ => (0, 0)

private def table1Witness : Fin 12 → Finset VertCompNode
  | 0 => {.r0}
  | 1 => {.r2, .r3}
  | 2 => {.s2, .s3, .r5}
  | 3 => {.s2, .s3, .r5, .r6}
  | 4 => {.s2, .s3, .r5, .r6, .r7}
  | 5 => {.s2, .s3, .r4, .r5, .r6, .r7}
  | 6 => {.r0, .r1, .s2, .s3, .r5, .r6, .r7}
  | 7 => {.r2, .r3, .s2, .s3, .r4, .r5, .r6, .r7}
  | 8 => {.r0, .r1, .r2, .r3, .s2, .s3, .r4, .r5, .r6}
  | 9 => {.r0, .r1, .r2, .r3, .s2, .s3, .r4, .r5, .r6, .r7}
  | 10 => {.r0, .r1, .r2, .r3, .s2, .s3, .r4, .r5, .r6, .r7, .s6}
  | 11 => {.r0, .r1, .r2, .r3, .s2, .s3, .r4, .r5, .r6, .r7, .s6, .s7}

private lemma vertGamma'_eq_filter (B : Finset VertCompNode) :
    vertGamma' B =
      Finset.univ.filter fun u ↦ decide (u ∈ B ∨ ∃ v ∈ B, vertCompAdjBool v u = true) = true := by
  ext u
  simp [mem_vertGamma']

/-- Exact expansion bounds on the `12`-vertex vertical component (`1 ≤ n ≤ 12`): for each subset
size `n`, `(vertCompTable1 n).1` is the exact minimum of `(vertGamma' B).card` and
`(vertCompTable1 n).2` is the exact minimum of `vertGammaCount B` over all `n`-element subsets `B`
of `VertCompNode`. -/
theorem table1_vertComp_expansion (n : ℕ) (hn₁ : 1 ≤ n) (hn₂ : n ≤ 12) :
    (∀ B : Finset VertCompNode, B.card = n →
      (vertCompTable1 n).1 ≤ (vertGamma' B).card ∧ (vertCompTable1 n).2 ≤ vertGammaCount B) ∧
    (∃ B₁ : Finset VertCompNode, B₁.card = n ∧ (vertGamma' B₁).card = (vertCompTable1 n).1) ∧
    (∃ B₂ : Finset VertCompNode, B₂.card = n ∧ vertGammaCount B₂ = (vertCompTable1 n).2) := by
  have hwit : ∀ k : Fin 12,
      (table1Witness k).card = k.val + 1 ∧
      (Finset.univ.filter fun u ↦ decide (u ∈ table1Witness k ∨
        ∃ v ∈ table1Witness k, vertCompAdjBool v u = true) = true).card =
          (vertCompTable1 (k.val + 1)).1 ∧
      (Finset.univ.filter fun u ↦ decide (u ∈ table1Witness k ∨
        ∃ v ∈ table1Witness k, vertCompAdjBool v u = true) = true).card +
          (if (table1Witness k ∩ vertCompS0Neighbors).Nonempty then 1 else 0) =
          (vertCompTable1 (k.val + 1)).2 := by
    intro k; fin_cases k <;> decide
  have hlow : ∀ B : Finset VertCompNode, B.card = n →
      (vertCompTable1 n).1 ≤ (vertGamma' B).card ∧ (vertCompTable1 n).2 ≤ vertGammaCount B := by
    intro B hB
    interval_cases n
    · change 4 ≤ _ ∧ 4 ≤ _
      have h := card_vertGamma'_ge_four_of_card_eq_one B hB
      rw [vertGammaCount_def]; exact ⟨h, by omega⟩
    · exact card_vertGamma'_ge_five_and_six_of_card_eq_two B hB
    · change 6 ≤ _ ∧ 6 ≤ _
      have h := card_vertGamma'_ge_six_of_card_eq_three B hB
      rw [vertGammaCount_def]; exact ⟨h, by omega⟩
    · exact ⟨card_vertGamma'_ge_seven_of_card_eq_four B hB,
        vertGammaCount_ge_eight_of_card_eq_four B hB⟩
    · obtain ⟨B₀, hsub, hc4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ B.card)
      exact ⟨(card_vertGamma'_ge_seven_of_card_eq_four B₀ hc4).trans
          (Finset.card_le_card (vertGamma'_mono hsub)),
        (vertGammaCount_ge_eight_of_card_eq_four B₀ hc4).trans (vertGammaCount_mono hsub)⟩
    · exact ⟨card_vertGamma'_ge_nine_of_card_eq_six B hB,
        vertGammaCount_ge_ten_of_card_eq_six B hB⟩
    · change 10 ≤ _ ∧ 11 ≤ _
      have h := card_vertGamma'_ge_ten_of_card_eq_seven B hB
      rw [vertGammaCount_eq_card_vertGamma'_add_one B (by omega)]; exact ⟨h, by omega⟩
    · change 11 ≤ _ ∧ 12 ≤ _
      have h := card_vertGamma'_ge_eleven_of_card_eq_eight B hB
      rw [vertGammaCount_eq_card_vertGamma'_add_one B (by omega)]; exact ⟨h, by omega⟩
    · change 12 ≤ _ ∧ 13 ≤ _
      obtain ⟨h, _⟩ := card_vertGamma'_eq_twelve_and_s0_of_card_eq_nine B hB
      rw [vertGammaCount_eq_card_vertGamma'_add_one B (by omega)]; exact ⟨h, by omega⟩
    · change 12 ≤ _ ∧ 13 ≤ _
      obtain ⟨B₀, hsub, hc9⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ B.card)
      have h := (card_vertGamma'_eq_twelve_and_s0_of_card_eq_nine B₀ hc9).1.trans
        (Finset.card_le_card (vertGamma'_mono hsub))
      rw [vertGammaCount_eq_card_vertGamma'_add_one B (by omega)]; exact ⟨h, by omega⟩
    · change 12 ≤ _ ∧ 13 ≤ _
      obtain ⟨B₀, hsub, hc9⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ B.card)
      have h := (card_vertGamma'_eq_twelve_and_s0_of_card_eq_nine B₀ hc9).1.trans
        (Finset.card_le_card (vertGamma'_mono hsub))
      rw [vertGammaCount_eq_card_vertGamma'_add_one B (by omega)]; exact ⟨h, by omega⟩
    · change 12 ≤ _ ∧ 13 ≤ _
      obtain ⟨B₀, hsub, hc9⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ B.card)
      have h := (card_vertGamma'_eq_twelve_and_s0_of_card_eq_nine B₀ hc9).1.trans
        (Finset.card_le_card (vertGamma'_mono hsub))
      rw [vertGammaCount_eq_card_vertGamma'_add_one B (by omega)]; exact ⟨h, by omega⟩
  let idx : Fin 12 := ⟨n - 1, by omega⟩
  have hnk : idx.val + 1 = n := by dsimp [idx]; omega
  obtain ⟨hwc, hw1, hw2⟩ := hwit idx
  rw [hnk] at hwc hw1 hw2
  refine ⟨hlow, ⟨table1Witness idx, hwc, ?_⟩, ⟨table1Witness idx, hwc, ?_⟩⟩
  · rw [vertGamma'_eq_filter]; exact hw1
  · rw [vertGammaCount_def, vertGamma'_eq_filter]; exact hw2

/-! ### 13-to-17 Closed-Neighborhood Expansion and Sharpness on `vertModelGraph` -/

private def vertClique4Finset : Finset VertRectIdx := {.s1, .s4, .s11, .s14}
private def vertLeftFinset : Finset VertRectIdx := Finset.univ.image vertCompLeft
private def vertRightFinset : Finset VertRectIdx := Finset.univ.image vertCompRight

private lemma card_vertPart_decomp (S : Finset VertRectIdx) :
    S.card = (S ∩ vertClique4Finset).card + (S ∩ {.s0}).card +
      (Finset.univ.filter fun x ↦ vertCompLeft x ∈ S).card +
      (Finset.univ.filter fun x ↦ vertCompRight x ∈ S).card := by
  have hcover : (vertClique4Finset ∪ {.s0}) ∪ (vertLeftFinset ∪ vertRightFinset) =
      Finset.univ := by decide
  have hunion : S = ((S ∩ vertClique4Finset) ∪ (S ∩ {.s0})) ∪
      ((S ∩ vertLeftFinset) ∪ (S ∩ vertRightFinset)) := by
    rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
      ← Finset.inter_union_distrib_left, hcover, Finset.inter_univ]
  have hd1 : Disjoint vertClique4Finset ({.s0} : Finset VertRectIdx) := by decide
  have hd2 : Disjoint vertLeftFinset vertRightFinset := by decide
  have hd3 : Disjoint (vertClique4Finset ∪ {.s0}) (vertLeftFinset ∪ vertRightFinset) := by decide
  have h1 : Disjoint (S ∩ vertClique4Finset) (S ∩ {.s0}) :=
    hd1.mono Finset.inter_subset_right Finset.inter_subset_right
  have h2 : Disjoint (S ∩ vertLeftFinset) (S ∩ vertRightFinset) :=
    hd2.mono Finset.inter_subset_right Finset.inter_subset_right
  have h3 : Disjoint ((S ∩ vertClique4Finset) ∪ (S ∩ {.s0}))
      ((S ∩ vertLeftFinset) ∪ (S ∩ vertRightFinset)) := by
    rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left]
    exact hd3.mono Finset.inter_subset_right Finset.inter_subset_right
  have hL : (S ∩ vertLeftFinset).card = (Finset.univ.filter fun x ↦ vertCompLeft x ∈ S).card := by
    have heq : S ∩ vertLeftFinset =
        (Finset.univ.filter fun x ↦ vertCompLeft x ∈ S).image vertCompLeft := by
      ext u; simp only [Finset.mem_inter, vertLeftFinset, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_filter]
      exact ⟨fun ⟨hu, x, hx⟩ ↦ ⟨x, hx ▸ hu, hx⟩, fun ⟨x, hxS, hxu⟩ ↦ ⟨hxu ▸ hxS, x, hxu⟩⟩
    rw [heq, Finset.card_image_of_injective _ vertCompLeft_injective]
  have hR : (S ∩ vertRightFinset).card =
      (Finset.univ.filter fun x ↦ vertCompRight x ∈ S).card := by
    have heq : S ∩ vertRightFinset =
        (Finset.univ.filter fun x ↦ vertCompRight x ∈ S).image vertCompRight := by
      ext u; simp only [Finset.mem_inter, vertRightFinset, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_filter]
      exact ⟨fun ⟨hu, x, hx⟩ ↦ ⟨x, hx ▸ hu, hx⟩, fun ⟨x, hxS, hxu⟩ ↦ ⟨hxu ▸ hxS, x, hxu⟩⟩
    rw [heq, Finset.card_image_of_injective _ vertCompRight_injective]
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h1,
    Finset.card_union_of_disjoint h2, hL, hR]
  omega

private lemma clique4_adj {u w : VertRectIdx} (hu : u ∈ vertClique4Finset)
    (hw : w ∈ vertClique4Finset) (hne : w ≠ u) : vertModelAdjBool u w = true := by
  fin_cases u <;> revert w hu hw hne <;> decide

private lemma vertCompLeft_adj {x y : VertCompNode} (h : vertCompAdjBool y x = true) :
    vertModelAdjBool (vertCompLeft y) (vertCompLeft x) = true := by revert x y h; decide

private lemma vertCompRight_adj {x y : VertCompNode} (h : vertCompAdjBool y x = true) :
    vertModelAdjBool (vertCompRight y) (vertCompRight x) = true := by revert x y h; decide

private lemma s0_adj_vertCompLeft {x : VertCompNode} (h : x ∈ vertCompS0Neighbors) :
    vertModelAdjBool .s0 (vertCompLeft x) = true := by revert x h; decide

private lemma s0_adj_vertCompRight {x : VertCompNode} (h : x ∈ vertCompS0Neighbors) :
    vertModelAdjBool .s0 (vertCompRight x) = true := by revert x h; decide

private lemma clique4_subset_closedNeighbor_of_nonempty {A : Finset VertRectIdx}
    (h : (A ∩ vertClique4Finset).Nonempty) :
    vertClique4Finset ⊆ vertModelGraph.finsetClosedNeighborFinset A := by
  obtain ⟨u, hu⟩ := h; rcases Finset.mem_inter.mp hu with ⟨huA, huC⟩; intro w hwC
  rw [SimpleGraph.mem_finsetClosedNeighborFinset]
  by_cases hwu : w = u
  · exact Or.inl (hwu ▸ huA)
  · exact Or.inr ⟨u, huA, vertModelGraph_adj.mpr (clique4_adj huC hwC hwu)⟩

private lemma vertGamma'_subset_left_closedNeighbor (A : Finset VertRectIdx) :
    vertGamma' (Finset.univ.filter fun x ↦ vertCompLeft x ∈ A) ⊆
      Finset.univ.filter fun x ↦ vertCompLeft x ∈ vertModelGraph.finsetClosedNeighborFinset A := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_finsetClosedNeighborFinset]
  rcases mem_vertGamma'.mp hx with hxA | ⟨y, hyA, hadj⟩
  · exact Or.inl (Finset.mem_filter.mp hxA).2
  · exact Or.inr ⟨vertCompLeft y, (Finset.mem_filter.mp hyA).2,
      vertModelGraph_adj.mpr (vertCompLeft_adj (vertCompGraph_adj.mp hadj))⟩

private lemma vertGamma'_subset_right_closedNeighbor (A : Finset VertRectIdx) :
    vertGamma' (Finset.univ.filter fun x ↦ vertCompRight x ∈ A) ⊆
      Finset.univ.filter fun x ↦ vertCompRight x ∈ vertModelGraph.finsetClosedNeighborFinset A := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_finsetClosedNeighborFinset]
  rcases mem_vertGamma'.mp hx with hxA | ⟨y, hyA, hadj⟩
  · exact Or.inl (Finset.mem_filter.mp hxA).2
  · exact Or.inr ⟨vertCompRight y, (Finset.mem_filter.mp hyA).2,
      vertModelGraph_adj.mpr (vertCompRight_adj (vertCompGraph_adj.mp hadj))⟩

private lemma s0Neighbors_subset_left_closedNeighbor {A : Finset VertRectIdx} (hs0 : .s0 ∈ A) :
    vertCompS0Neighbors ⊆
      Finset.univ.filter fun x ↦ vertCompLeft x ∈ vertModelGraph.finsetClosedNeighborFinset A := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_finsetClosedNeighborFinset]
  exact Or.inr ⟨.s0, hs0, vertModelGraph_adj.mpr (s0_adj_vertCompLeft hx)⟩

private lemma s0Neighbors_subset_right_closedNeighbor {A : Finset VertRectIdx} (hs0 : .s0 ∈ A) :
    vertCompS0Neighbors ⊆
      Finset.univ.filter fun x ↦ vertCompRight x ∈ vertModelGraph.finsetClosedNeighborFinset A := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_finsetClosedNeighborFinset]
  exact Or.inr ⟨.s0, hs0, vertModelGraph_adj.mpr (s0_adj_vertCompRight hx)⟩

private lemma s0_mem_closedNeighbor_of_left_inter {A : Finset VertRectIdx}
    (h : ((Finset.univ.filter fun x ↦ vertCompLeft x ∈ A) ∩ vertCompS0Neighbors).Nonempty) :
    .s0 ∈ vertModelGraph.finsetClosedNeighborFinset A := by
  obtain ⟨x, hx⟩ := h; rcases Finset.mem_inter.mp hx with ⟨hxA, hxS0⟩
  rw [SimpleGraph.mem_finsetClosedNeighborFinset]
  have hadj : vertModelGraph.Adj .s0 (vertCompLeft x) :=
    vertModelGraph_adj.mpr (s0_adj_vertCompLeft hxS0)
  exact Or.inr ⟨vertCompLeft x, (Finset.mem_filter.mp hxA).2, hadj.symm⟩

private lemma s0_mem_closedNeighbor_of_right_inter {A : Finset VertRectIdx}
    (h : ((Finset.univ.filter fun x ↦ vertCompRight x ∈ A) ∩ vertCompS0Neighbors).Nonempty) :
    .s0 ∈ vertModelGraph.finsetClosedNeighborFinset A := by
  obtain ⟨x, hx⟩ := h; rcases Finset.mem_inter.mp hx with ⟨hxA, hxS0⟩
  rw [SimpleGraph.mem_finsetClosedNeighborFinset]
  have hadj : vertModelGraph.Adj .s0 (vertCompRight x) :=
    vertModelGraph_adj.mpr (s0_adj_vertCompRight hxS0)
  exact Or.inr ⟨vertCompRight x, (Finset.mem_filter.mp hxA).2, hadj.symm⟩

/-- Every `13`-element subset `A` of `VertRectIdx` has at least `17` closed neighbors in
`vertModelGraph`. -/
theorem card_closedNeighbor_vertModelGraph_ge_seventeen (A : Finset VertRectIdx)
    (hA : A.card = 13) :
    17 ≤ (vertModelGraph.finsetClosedNeighborFinset A).card := by
  set N := vertModelGraph.finsetClosedNeighborFinset A
  set Ac := A ∩ vertClique4Finset
  set AL := Finset.univ.filter fun x ↦ vertCompLeft x ∈ A
  set AR := Finset.univ.filter fun x ↦ vertCompRight x ∈ A
  set NL := Finset.univ.filter fun x ↦ vertCompLeft x ∈ N
  set NR := Finset.univ.filter fun x ↦ vertCompRight x ∈ N
  have hA_decomp : A.card = Ac.card + (A ∩ {.s0}).card + AL.card + AR.card :=
    card_vertPart_decomp A
  have hN_decomp : N.card = (N ∩ vertClique4Finset).card + (N ∩ {.s0}).card + NL.card + NR.card :=
    card_vertPart_decomp N
  have hAc_le : Ac.card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (by decide)
  have hAL_le : AL.card ≤ 12 := AL.card_le_univ.trans_eq card_vertCompNode
  have hAR_le : AR.card ≤ 12 := AR.card_le_univ.trans_eq card_vertCompNode
  have hNL_gamma : (vertGamma' AL).card ≤ NL.card :=
    Finset.card_le_card (vertGamma'_subset_left_closedNeighbor A)
  have hNR_gamma : (vertGamma' AR).card ≤ NR.card :=
    Finset.card_le_card (vertGamma'_subset_right_closedNeighbor A)
  have h1_L : 1 ≤ AL.card → 4 ≤ NL.card := fun h ↦
    (card_vertGamma'_ge_of_forall_eq card_vertGamma'_ge_four_of_card_eq_one h).trans hNL_gamma
  have h1_R : 1 ≤ AR.card → 4 ≤ NR.card := fun h ↦
    (card_vertGamma'_ge_of_forall_eq card_vertGamma'_ge_four_of_card_eq_one h).trans hNR_gamma
  have h4_L : 4 ≤ AL.card → 7 ≤ NL.card := fun h ↦
    (card_vertGamma'_ge_of_forall_eq card_vertGamma'_ge_seven_of_card_eq_four h).trans hNL_gamma
  have h4_R : 4 ≤ AR.card → 7 ≤ NR.card := fun h ↦
    (card_vertGamma'_ge_of_forall_eq card_vertGamma'_ge_seven_of_card_eq_four h).trans hNR_gamma
  have h6_L : 6 ≤ AL.card → 9 ≤ NL.card := fun h ↦
    (card_vertGamma'_ge_of_forall_eq card_vertGamma'_ge_nine_of_card_eq_six h).trans hNL_gamma
  have h6_R : 6 ≤ AR.card → 9 ≤ NR.card := fun h ↦
    (card_vertGamma'_ge_of_forall_eq card_vertGamma'_ge_nine_of_card_eq_six h).trans hNR_gamma
  have h7_L : 7 ≤ AL.card → 10 ≤ NL.card := fun h ↦
    (card_vertGamma'_ge_of_forall_eq card_vertGamma'_ge_ten_of_card_eq_seven h).trans hNL_gamma
  have h7_R : 7 ≤ AR.card → 10 ≤ NR.card := fun h ↦
    (card_vertGamma'_ge_of_forall_eq card_vertGamma'_ge_ten_of_card_eq_seven h).trans hNR_gamma
  have h9_L : 9 ≤ AL.card → 12 ≤ NL.card ∧ 1 ≤ (N ∩ {.s0}).card := fun h9 ↦ by
    obtain ⟨B₀, hsub, hc9⟩ := Finset.exists_subset_card_eq h9
    obtain ⟨h12, hs0B₀⟩ := card_vertGamma'_eq_twelve_and_s0_of_card_eq_nine B₀ hc9
    have hs0N : .s0 ∈ N := s0_mem_closedNeighbor_of_left_inter
      (hs0B₀.mono (Finset.inter_subset_inter hsub Finset.Subset.rfl))
    exact ⟨(h12.trans (Finset.card_le_card (vertGamma'_mono hsub))).trans hNL_gamma,
      Finset.card_pos.mpr ⟨.s0, Finset.mem_inter.mpr ⟨hs0N,
        Finset.mem_singleton_self VertRectIdx.s0⟩⟩⟩
  have h9_R : 9 ≤ AR.card → 12 ≤ NR.card ∧ 1 ≤ (N ∩ {.s0}).card := fun h9 ↦ by
    obtain ⟨B₀, hsub, hc9⟩ := Finset.exists_subset_card_eq h9
    obtain ⟨h12, hs0B₀⟩ := card_vertGamma'_eq_twelve_and_s0_of_card_eq_nine B₀ hc9
    have hs0N : .s0 ∈ N := s0_mem_closedNeighbor_of_right_inter
      (hs0B₀.mono (Finset.inter_subset_inter hsub Finset.Subset.rfl))
    exact ⟨(h12.trans (Finset.card_le_card (vertGamma'_mono hsub))).trans hNR_gamma,
      Finset.card_pos.mpr ⟨.s0, Finset.mem_inter.mpr ⟨hs0N,
        Finset.mem_singleton_self VertRectIdx.s0⟩⟩⟩
  by_cases hs0 : .s0 ∈ A
  · have hAs0 : (A ∩ {.s0}).card = 1 := by
      rw [Finset.inter_singleton_of_mem hs0, Finset.card_singleton]
    have hNs0 : (N ∩ {.s0}).card = 1 := by
      have hs0N : .s0 ∈ N :=
        (SimpleGraph.mem_finsetClosedNeighborFinset vertModelGraph A .s0).mpr (Or.inl hs0)
      rw [Finset.inter_singleton_of_mem hs0N, Finset.card_singleton]
    have hNL_6 : 6 ≤ NL.card :=
      card_vertCompS0Neighbors ▸ Finset.card_le_card (s0Neighbors_subset_left_closedNeighbor hs0)
    have hNR_6 : 6 ≤ NR.card :=
      card_vertCompS0Neighbors ▸ Finset.card_le_card (s0Neighbors_subset_right_closedNeighbor hs0)
    by_cases hAc : Ac.Nonempty
    · have hNc4 : 4 ≤ (N ∩ vertClique4Finset).card := by
        rw [Finset.inter_eq_right.mpr (clique4_subset_closedNeighbor_of_nonempty hAc)]; decide
      by_cases hL4 : 4 ≤ AL.card
      · have := h4_L hL4; omega
      · have := h4_R (by omega); omega
    · have hAc0 : Ac.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAc)
      by_cases hL7 : 7 ≤ AL.card
      · have := h7_L hL7; omega
      · by_cases hR7 : 7 ≤ AR.card
        · have := h7_R hR7; omega
        · have := h6_L (by omega); have := h6_R (by omega); omega
  · have hAs0 : (A ∩ {.s0}).card = 0 := by
      rw [Finset.inter_singleton_of_notMem hs0, Finset.card_empty]
    by_cases hAc : Ac.Nonempty
    · have hNc4 : 4 ≤ (N ∩ vertClique4Finset).card := by
        rw [Finset.inter_eq_right.mpr (clique4_subset_closedNeighbor_of_nonempty hAc)]; decide
      by_cases hR0 : AR.card = 0
      · obtain ⟨h12, hs1⟩ := h9_L (by omega); omega
      · by_cases hL0 : AL.card = 0
        · obtain ⟨h12, hs1⟩ := h9_R (by omega); omega
        · by_cases hL6 : 6 ≤ AL.card
          · have := h6_L hL6; have := h1_R (by omega); omega
          · by_cases hR6 : 6 ≤ AR.card
            · have := h1_L (by omega); have := h6_R hR6; omega
            · have := h4_L (by omega); have := h4_R (by omega); omega
    · have hAc0 : Ac.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAc)
      by_cases hL9 : 9 ≤ AL.card
      · obtain ⟨h12, hs1⟩ := h9_L hL9; have := h1_R (by omega); omega
      · by_cases hR9 : 9 ≤ AR.card
        · obtain ⟨h12, hs1⟩ := h9_R hR9; have := h1_L (by omega); omega
        · by_cases hL7 : 7 ≤ AL.card
          · have := h7_L hL7; have := h4_R (by omega); omega
          · have := h4_L (by omega); have := h7_R (by omega); omega

/-- First sharpness witness: all `12` vertices of the `a = false` left component together with
`R_{15}` (`vertCompRight .r0`, the `0 ↔ 1` twin of the right component's `R_0`) form a `13`-element
subset whose closed neighborhood in `vertModelGraph` has cardinality exactly `17`. -/
theorem card_closedNeighbor_leftComp_insert_r15_eq_seventeen :
    (insert VertRectIdx.r15 (Finset.univ.image vertCompLeft)).card = 13 ∧
      (vertModelGraph.finsetClosedNeighborFinset
        (insert VertRectIdx.r15 (Finset.univ.image vertCompLeft))).card = 17 := by
  set A := insert VertRectIdx.r15 (Finset.univ.image vertCompLeft)
  have hnotL : VertRectIdx.r15 ∉ Finset.univ.image vertCompLeft := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
    cases x <;> cases hx
  have hA13 : A.card = 13 := by
    rw [Finset.card_insert_of_notMem hnotL,
      Finset.card_image_of_injective _ vertCompLeft_injective,
      Finset.card_univ, card_vertCompNode]
  refine ⟨hA13, le_antisymm ?_ (card_closedNeighbor_vertModelGraph_ge_seventeen A hA13)⟩
  set N := vertModelGraph.finsetClosedNeighborFinset A
  have hsub : N ⊆ ({.s0, .r15, .r14, .s9, .s8} : Finset VertRectIdx) ∪ vertLeftFinset := by
    intro w hw
    rw [Finset.mem_union]
    rcases (SimpleGraph.mem_finsetClosedNeighborFinset vertModelGraph A w).mp hw with
      hwA | ⟨u, huA, hadj⟩
    · rcases Finset.mem_insert.mp hwA with rfl | hwL
      · left; decide
      · exact Or.inr hwL
    · have hb : vertModelAdjBool u w = true := vertModelGraph_adj.mp hadj
      rcases Finset.mem_insert.mp huA with rfl | huL
      · left; revert hb; cases w <;> decide
      · rcases Finset.mem_image.mp huL with ⟨x, _, rfl⟩
        by_cases hws0 : w = .s0
        · left; rw [hws0]; decide
        · right
          have hwpart : ∃ y : VertCompNode, vertCompLeft y = w := by
            revert hb hws0; cases x <;> cases w <;> decide
          obtain ⟨y, rfl⟩ := hwpart
          exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
  have hd : Disjoint ({.s0, .r15, .r14, .s9, .s8} : Finset VertRectIdx) vertLeftFinset := by
    rw [Finset.disjoint_left]
    intro u hu5 huL
    rcases Finset.mem_image.mp huL with ⟨x, _, rfl⟩
    revert hu5; cases x <;> decide
  have hc5 : ({.s0, .r15, .r14, .s9, .s8} : Finset VertRectIdx).card = 5 := by decide
  have hcL : vertLeftFinset.card = 12 := by
    rw [vertLeftFinset, Finset.card_image_of_injective _ vertCompLeft_injective,
      Finset.card_univ, card_vertCompNode]
  calc N.card ≤ (({.s0, .r15, .r14, .s9, .s8} : Finset VertRectIdx) ∪ vertLeftFinset).card :=
        Finset.card_le_card hsub
    _ = 17 := by rw [Finset.card_union_of_disjoint hd, hc5, hcL]

/-- Second sharpness family: for every `9`-element subset `B` of the left component,
`(B.image vertCompLeft) ∪ {.s1, .s4, .s11, .s14}` has cardinality `13` and closed neighborhood of
cardinality exactly `17` in `vertModelGraph`. -/
theorem card_closedNeighbor_clique4_union_nine_left_eq_seventeen (B : Finset VertCompNode)
    (hB : B.card = 9) :
    (B.image vertCompLeft ∪ {.s1, .s4, .s11, .s14}).card = 13 ∧
      (vertModelGraph.finsetClosedNeighborFinset
        (B.image vertCompLeft ∪ {.s1, .s4, .s11, .s14})).card = 17 := by
  set A := B.image vertCompLeft ∪ vertClique4Finset
  have hdA : Disjoint (B.image vertCompLeft) vertClique4Finset := by
    rw [Finset.disjoint_left]
    intro u huL huC
    rcases Finset.mem_image.mp huL with ⟨x, _, rfl⟩
    revert huC; cases x <;> decide
  have hA13 : A.card = 13 := by
    rw [Finset.card_union_of_disjoint hdA,
      Finset.card_image_of_injective _ vertCompLeft_injective, hB]
    have hc4 : vertClique4Finset.card = 4 := by decide
    omega
  refine ⟨hA13, le_antisymm ?_ (card_closedNeighbor_vertModelGraph_ge_seventeen A hA13)⟩
  set N := vertModelGraph.finsetClosedNeighborFinset A
  have hNR0 : (Finset.univ.filter fun x ↦ vertCompRight x ∈ N) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases (SimpleGraph.mem_finsetClosedNeighborFinset vertModelGraph A (vertCompRight x)).mp
      (Finset.mem_filter.mp hx).2 with hxA | ⟨u, huA, hadj⟩
    · rcases Finset.mem_union.mp hxA with hxL | hxC
      · rcases Finset.mem_image.mp hxL with ⟨y, _, hy⟩
        revert hy; cases x <;> cases y <;> decide
      · revert hxC; cases x <;> decide
    · have hb : vertModelAdjBool u (vertCompRight x) = true := vertModelGraph_adj.mp hadj
      rcases Finset.mem_union.mp huA with huL | huC
      · rcases Finset.mem_image.mp huL with ⟨y, _, rfl⟩
        revert hb; cases y <;> cases x <;> decide
      · revert huC hb; cases u <;> cases x <;> decide
  have hN_decomp := card_vertPart_decomp N
  rw [hNR0, Finset.card_empty] at hN_decomp
  have h1 : (N ∩ vertClique4Finset).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (by decide)
  have h2 : (N ∩ {.s0}).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton _)
  have h3 : (Finset.univ.filter fun x ↦ vertCompLeft x ∈ N).card ≤ 12 :=
    (Finset.card_le_univ _).trans_eq card_vertCompNode
  change N.card ≤ 17; omega

/-- Every subset `A` of `VertRectIdx` of cardinality `13 ≤ A.card` has at least `17` closed
neighbors in `vertModelGraph`. -/
theorem card_closedNeighbor_vertModelGraph_ge_seventeen_of_le (A : Finset VertRectIdx)
    (hA : 13 ≤ A.card) :
    17 ≤ (vertModelGraph.finsetClosedNeighborFinset A).card := by
  obtain ⟨A₀, hsub, hc⟩ := Finset.exists_subset_card_eq hA
  refine (card_closedNeighbor_vertModelGraph_ge_seventeen A₀ hc).trans (Finset.card_le_card ?_)
  intro u hu
  rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hu ⊢
  rcases hu with hu0 | ⟨v, hv0, hadj⟩
  · exact Or.inl (hsub hu0)
  · exact Or.inr ⟨v, hsub hv0, hadj⟩

/-- Every subset `A` of `VertRectIdx` of cardinality `13 ≤ A.card` has at least `17` closed
neighbors in `vertAdjGraphU`. -/
theorem card_closedNeighbor_vertAdjGraphU_ge_seventeen (A : Finset VertRectIdx)
    (hA : 13 ≤ A.card) :
    17 ≤ (vertAdjGraphU.finsetClosedNeighborFinset A).card := by
  rw [vertAdjGraphU_eq_vertModelGraph]
  exact card_closedNeighbor_vertModelGraph_ge_seventeen_of_le A hA

/-- Every subset `A` of `VertRectIdx` of cardinality `13 ≤ A.card` has at least `17` closed
neighbors in `vertAdjGraphM`. -/
theorem card_closedNeighbor_vertAdjGraphM_ge_seventeen (A : Finset VertRectIdx)
    (hA : 13 ≤ A.card) :
    17 ≤ (vertAdjGraphM.finsetClosedNeighborFinset A).card := by
  rw [vertAdjGraphM_eq_vertModelGraph]
  exact card_closedNeighbor_vertModelGraph_ge_seventeen_of_le A hA

/-! ### Vertical Partition Cross-Fooling Lower Bounds for `maliciousU` and `maliciousM` -/

private lemma vertical_partition_crossFooling_of_adj {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X × Y → Fin 16) (alice : VertRectIdx → Set X) (bob : VertRectIdx → Set Y)
    (hA_ne : ∀ k, (alice k).Nonempty) (hB_ne : ∀ k, (bob k).Nonempty)
    (hcf_img : ∀ (S : Finset VertRectIdx) (g : VertRectIdx → X × Y),
      (∀ k ∈ S, g k ∈ alice k ×ˢ bob k) →
      IsCrossFoolingSet f ((S.image g : Finset (X × Y)) : Set (X × Y)) ∧
        (S.image g).card = S.card)
    (hadj : ∀ u v, vertModelGraph.Adj u v → (bob u ∩ bob v).Nonempty)
    (B₀ B₁ : Set Y) (hU : B₀ ∪ B₁ = Set.univ) :
    (∃ F : Finset (X × Y), (F : Set (X × Y)) ⊆ Set.univ ×ˢ B₀ ∧
      IsCrossFoolingSet f (F : Set (X × Y)) ∧ 2 ^ 4 < F.card) ∨
    (∃ F : Finset (X × Y), (F : Set (X × Y)) ⊆ Set.univ ×ˢ B₁ ∧
      IsCrossFoolingSet f (F : Set (X × Y)) ∧ 2 ^ 4 < F.card) := by
  classical
  have mk_set : ∀ (B : Set Y) (S : Finset VertRectIdx), 17 ≤ S.card →
      (∀ k ∈ S, (bob k ∩ B).Nonempty) →
      ∃ F : Finset (X × Y), (F : Set (X × Y)) ⊆ Set.univ ×ˢ B ∧
        IsCrossFoolingSet f (F : Set (X × Y)) ∧ 2 ^ 4 < F.card := by
    intro B S hS hhit
    have htot : ∀ k : VertRectIdx, ∃ p : X × Y, k ∈ S → p ∈ alice k ×ˢ bob k ∧ p.2 ∈ B := by
      intro k
      by_cases hk : k ∈ S
      · obtain ⟨x, hx⟩ := hA_ne k
        obtain ⟨y, hyk, hyB⟩ := hhit k hk
        exact ⟨(x, y), fun _ ↦ ⟨⟨hx, hyk⟩, hyB⟩⟩
      · obtain ⟨x₀, _⟩ := hA_ne .r0
        obtain ⟨y₀, _⟩ := hB_ne .r0
        exact ⟨(x₀, y₀), fun h ↦ absurd h hk⟩
    choose pick hpick using htot
    obtain ⟨hcf, hcard⟩ := hcf_img S pick fun k hk ↦ (hpick k hk).1
    refine ⟨S.image pick, ?_, hcf, by omega⟩
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    exact ⟨trivial, (hpick k hk).2⟩
  let R₀ : Finset VertRectIdx := Finset.univ.filter fun k ↦ (bob k ∩ B₀).Nonempty
  by_cases hR₀ : 17 ≤ R₀.card
  · exact Or.inl (mk_set B₀ R₀ hR₀ fun k hk ↦ (Finset.mem_filter.mp hk).2)
  · right
    let A : Finset VertRectIdx := Finset.univ \ R₀
    have hA_card : 13 ≤ A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_vertRectIdx]
      omega
    have hN17 := card_closedNeighbor_vertModelGraph_ge_seventeen_of_le A hA_card
    refine mk_set B₁ (vertModelGraph.finsetClosedNeighborFinset A) hN17 fun k hk ↦ ?_
    have mem_B₁ : ∀ k₀ ∈ A, ∀ y ∈ bob k₀, y ∈ B₁ := fun k₀ hk₀ y hy ↦ by
      rcases (hU.symm ▸ Set.mem_univ y : y ∈ B₀ ∪ B₁) with hy₀ | hy₁
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, y, hy, hy₀⟩)
          (Finset.mem_sdiff.mp hk₀).2
      · exact hy₁
    rcases (SimpleGraph.mem_finsetClosedNeighborFinset vertModelGraph A k).mp hk with
      hkA | ⟨k₀, hk₀A, hadjk⟩
    · obtain ⟨y, hy⟩ := hB_ne k
      exact ⟨y, hy, mem_B₁ k hkA y hy⟩
    · obtain ⟨y, hy₀, hyk⟩ := hadj k₀ k hadjk
      exact ⟨y, hyk, mem_B₁ k₀ hk₀A y hy₀⟩

/-- **Vertical Partition Cross-Fooling for `maliciousU`**: for every vertical bipartition
`B₀ ∪ B₁ = Set.univ`, `Disjoint B₀ B₁` of `MaliciousBob`, either `Set.univ ×ˢ B₀` or
`Set.univ ×ˢ B₁` contains a finite cross-fooling set for `maliciousU` of size strictly greater than
`2 ^ 4`. -/
theorem vertical_partition_crossFooling_maliciousU :
    ∀ B₀ B₁ : Set MaliciousBob, B₀ ∪ B₁ = Set.univ → Disjoint B₀ B₁ →
      (∃ F : Finset (MaliciousAlice × MaliciousBob),
        (F : Set (MaliciousAlice × MaliciousBob)) ⊆ Set.univ ×ˢ B₀ ∧
        IsCrossFoolingSet maliciousU (F : Set (MaliciousAlice × MaliciousBob)) ∧
        2 ^ 4 < F.card) ∨
      (∃ F : Finset (MaliciousAlice × MaliciousBob),
        (F : Set (MaliciousAlice × MaliciousBob)) ⊆ Set.univ ×ˢ B₁ ∧
        IsCrossFoolingSet maliciousU (F : Set (MaliciousAlice × MaliciousBob)) ∧
        2 ^ 4 < F.card) :=
  fun B₀ B₁ hU _ ↦ vertical_partition_crossFooling_of_adj maliciousU vertAliceSetU vertBobSetU
    vertAliceSetU_nonempty vertBobSetU_nonempty isCrossFoolingSet_image_of_mem_vertRectU
    (fun _ _ h ↦ (vertAdjGraphU_adj.mp (vertAdjGraphU_eq_vertModelGraph ▸ h)).2) B₀ B₁ hU

/-- **Vertical Partition Cross-Fooling for `maliciousM`**: for every vertical bipartition
`B₀ ∪ B₁ = Set.univ`, `Disjoint B₀ B₁` of `Fin 15`, either `Set.univ ×ˢ B₀` or `Set.univ ×ˢ B₁`
contains a finite cross-fooling set for `maliciousM` of size strictly greater than `2 ^ 4`. -/
theorem vertical_partition_crossFooling_maliciousM :
    ∀ B₀ B₁ : Set (Fin 15), B₀ ∪ B₁ = Set.univ → Disjoint B₀ B₁ →
      (∃ F : Finset (Fin 29 × Fin 15),
        (F : Set (Fin 29 × Fin 15)) ⊆ Set.univ ×ˢ B₀ ∧
        IsCrossFoolingSet maliciousM (F : Set (Fin 29 × Fin 15)) ∧
        2 ^ 4 < F.card) ∨
      (∃ F : Finset (Fin 29 × Fin 15),
        (F : Set (Fin 29 × Fin 15)) ⊆ Set.univ ×ˢ B₁ ∧
        IsCrossFoolingSet maliciousM (F : Set (Fin 29 × Fin 15)) ∧
        2 ^ 4 < F.card) :=
  fun B₀ B₁ hU _ ↦ vertical_partition_crossFooling_of_adj maliciousM vertAliceSetM vertBobSetM
    vertAliceSetM_nonempty vertBobSetM_nonempty isCrossFoolingSet_image_of_mem_vertRectM
    (fun _ _ h ↦ (vertAdjGraphM_adj.mp (vertAdjGraphM_eq_vertModelGraph ▸ h)).2) B₀ B₁ hU

/-! ### 30-Rectangle Monochromatic Partition and 30-Element Fooling Set of `maliciousS` -/

/-- Row finset, column finset, and monochromatic target value of each of the `30` rectangles
partitioning `maliciousS` (`6` zero rectangles followed by `2` rectangles for each of the `12`
attained nonzero values `{1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14}`). -/
def maliciousSMonoData (k : Fin 30) : Finset (Fin 15) × Finset (Fin 13) × Fin 16 :=
  match k.val with
  | 0 => ({0, 1, 2, 3, 4, 8, 9, 13, 14}, {0}, 0)
  | 1 => ({0, 1, 2}, {1, 2, 5, 6, 7, 12}, 0)
  | 2 => ({3, 4, 9, 10}, {1, 7}, 0)
  | 3 => ({3, 9}, {6, 12}, 0)
  | 4 => ({8, 14}, {1, 2, 7, 8}, 0)
  | 5 => ({7, 8, 13, 14}, {5, 6, 11, 12}, 0)
  | 6 => ({7}, {0}, 1)
  | 7 => ({7, 13}, {1, 2, 7, 8}, 1)
  | 8 => ({0, 2}, {3}, 2)
  | 9 => ({8, 14}, {3, 9}, 2)
  | 10 => ({1}, {3}, 3)
  | 11 => ({7, 13}, {3, 9}, 3)
  | 12 => ({5, 6}, {0}, 4)
  | 13 => ({5, 6, 11, 12}, {1, 7}, 4)
  | 14 => ({2}, {8, 9}, 6)
  | 15 => ({4, 5, 6, 10, 11, 12}, {2, 3, 8, 9}, 6)
  | 16 => ({0, 1}, {8, 9}, 7)
  | 17 => ({3, 9}, {2, 3, 8, 9}, 7)
  | 18 => ({1, 2}, {4}, 8)
  | 19 => ({8, 14}, {4, 10}, 8)
  | 20 => ({0}, {4}, 9)
  | 21 => ({6, 7, 12, 13}, {4, 10}, 9)
  | 22 => ({12}, {0}, 11)
  | 23 => ({6, 12}, {5, 6, 11, 12}, 11)
  | 24 => ({0}, {10, 11}, 12)
  | 25 => ({4, 5, 10, 11}, {4, 5, 10, 11}, 12)
  | 26 => ({1, 2}, {10, 11}, 13)
  | 27 => ({3, 9}, {4, 5, 10, 11}, 13)
  | 28 => ({10, 11}, {0}, 14)
  | _ => ({4, 5, 10, 11}, {6, 12}, 14)

/-- The `k`-th combinatorial rectangle in `Fin 15 × Fin 13` of the `30`-rectangle monochromatic
partition of `maliciousS`. -/
def maliciousSMonoRect (k : Fin 30) : Set (Fin 15 × Fin 13) :=
  ((maliciousSMonoData k).1 : Set (Fin 15)) ×ˢ ((maliciousSMonoData k).2.1 : Set (Fin 13))

lemma maliciousSMonoRect_def (k : Fin 30) :
    maliciousSMonoRect k =
      ((maliciousSMonoData k).1 : Set (Fin 15)) ×ˢ ((maliciousSMonoData k).2.1 : Set (Fin 13)) :=
  by rfl

@[simp] lemma mem_maliciousSMonoRect {k : Fin 30} {p : Fin 15 × Fin 13} :
    p ∈ maliciousSMonoRect k ↔
      p.1 ∈ (maliciousSMonoData k).1 ∧ p.2 ∈ (maliciousSMonoData k).2.1 := by
  rw [maliciousSMonoRect_def, Set.mem_prod, Finset.mem_coe, Finset.mem_coe]

/-- The `30` combinatorial rectangles `maliciousSMonoRect` are nonempty, monochromatic for
`maliciousS`, pairwise disjoint, and partition `Fin 15 × Fin 13` (`30 ≤ 2 ^ 5`, explaining why
monochromatic rectangle count alone cannot prove a depth-`6` lower bound). -/
theorem maliciousS_partition_thirty_monochromatic :
    (∀ k : Fin 30, IsCombRectangle (maliciousSMonoRect k) ∧
      (maliciousSMonoRect k).Nonempty ∧
      IsMonochromatic maliciousS (maliciousSMonoRect k)) ∧
    Pairwise (fun k₁ k₂ : Fin 30 ↦ Disjoint (maliciousSMonoRect k₁) (maliciousSMonoRect k₂)) ∧
    (⋃ k : Fin 30, maliciousSMonoRect k) = Set.univ := by
  have hne : ∀ k : Fin 30,
      (maliciousSMonoData k).1.Nonempty ∧ (maliciousSMonoData k).2.1.Nonempty := by decide
  have hval : ∀ k : Fin 30, ∀ i ∈ (maliciousSMonoData k).1, ∀ j ∈ (maliciousSMonoData k).2.1,
      maliciousSMatrix i j = (maliciousSMonoData k).2.2 := by decide
  have huniq : ∀ i : Fin 15, ∀ j : Fin 13,
      (Finset.univ.filter fun k : Fin 30 ↦
        i ∈ (maliciousSMonoData k).1 ∧ j ∈ (maliciousSMonoData k).2.1).card = 1 := by decide
  refine ⟨fun k ↦ ⟨isCombRectangle_prod _ _, ?_, ?_⟩, fun k₁ k₂ hne_k ↦ ?_, ?_⟩
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hne k
    exact ⟨(i, j), mem_maliciousSMonoRect.mpr ⟨hi, hj⟩⟩
  · rw [isMonochromatic_iff]
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h₁ h₂
    rcases mem_maliciousSMonoRect.mp h₁ with ⟨hi₁, hj₁⟩
    rcases mem_maliciousSMonoRect.mp h₂ with ⟨hi₂, hj₂⟩
    rw [maliciousS_eq_matrix, maliciousS_eq_matrix, hval k i₁ hi₁ j₁ hj₁, hval k i₂ hi₂ j₂ hj₂]
  · dsimp only
    rw [Set.disjoint_left]
    rintro ⟨i, j⟩ h₁ h₂
    have hc := huniq i j
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
    have hm₁ : k₁ ∈ ({u} : Finset (Fin 30)) :=
      hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, mem_maliciousSMonoRect.mp h₁⟩
    have hm₂ : k₂ ∈ ({u} : Finset (Fin 30)) :=
      hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, mem_maliciousSMonoRect.mp h₂⟩
    exact hne_k ((Finset.mem_singleton.mp hm₁).trans (Finset.mem_singleton.mp hm₂).symm)
  · ext ⟨i, j⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [huniq i j]; omega)
    exact ⟨k, mem_maliciousSMonoRect.mpr (Finset.mem_filter.mp hk).2⟩

private def maliciousSFoolingVec (k : Fin 30) : Fin 15 × Fin 13 :=
  match k.val with
  | 0 => (4, 0) | 1 => (0, 2) | 2 => (10, 1) | 3 => (3, 6) | 4 => (8, 8)
  | 5 => (7, 5) | 6 => (7, 0) | 7 => (13, 1) | 8 => (0, 3) | 9 => (8, 9)
  | 10 => (1, 3) | 11 => (7, 9) | 12 => (5, 0) | 13 => (11, 1) | 14 => (2, 8)
  | 15 => (4, 2) | 16 => (0, 8) | 17 => (3, 2) | 18 => (1, 4) | 19 => (8, 10)
  | 20 => (0, 4) | 21 => (6, 10) | 22 => (12, 0) | 23 => (6, 5) | 24 => (0, 10)
  | 25 => (4, 4) | 26 => (1, 10) | 27 => (3, 4) | 28 => (10, 0) | _ => (4, 6)

private lemma maliciousSFoolingVec_mem (k : Fin 30) :
    maliciousSFoolingVec k ∈ maliciousSMonoRect k := by
  rw [mem_maliciousSMonoRect]
  revert k; decide

private lemma maliciousSFoolingVec_injective : Function.Injective maliciousSFoolingVec := by
  intro k₁ k₂ heq
  by_contra hne
  exact Set.disjoint_left.mp (maliciousS_partition_thirty_monochromatic.2.1 hne)
    (maliciousSFoolingVec_mem k₁) (heq ▸ maliciousSFoolingVec_mem k₂)

/-- Explicit `30`-element cross-fooling finset in `Fin 15 × Fin 13` for `maliciousS`, choosing one
witness cell from each of the `30` rectangles of `maliciousSMonoRect`. -/
def maliciousSFoolingFinset : Finset (Fin 15 × Fin 13) :=
  Finset.univ.image maliciousSFoolingVec

/-- `maliciousSFoolingFinset` has cardinality `30`. -/
@[simp] theorem card_maliciousSFoolingFinset : maliciousSFoolingFinset.card = 30 := by
  rw [maliciousSFoolingFinset, Finset.card_image_of_injective _ maliciousSFoolingVec_injective,
    Finset.card_univ, Fintype.card_fin]

private def checkCrossPairS (p₁ p₂ : Fin 15 × Fin 13) : Bool :=
  (p₁ == p₂) ||
    !(maliciousSMatrix p₁.1 p₁.2 == maliciousSMatrix p₂.1 p₂.2 &&
      maliciousSMatrix p₁.1 p₂.2 == maliciousSMatrix p₁.1 p₁.2 &&
      maliciousSMatrix p₂.1 p₁.2 == maliciousSMatrix p₁.1 p₁.2)

/-- `maliciousSFoolingFinset` is a cross-fooling set for `maliciousS`. -/
theorem isCrossFoolingSet_maliciousSFoolingFinset :
    IsCrossFoolingSet maliciousS (maliciousSFoolingFinset : Set (Fin 15 × Fin 13)) := by
  have hall : ∀ a b : Fin 30,
      checkCrossPairS (maliciousSFoolingVec a) (maliciousSFoolingVec b) = true := by
    intro a b; fin_cases a <;> revert b <;> decide
  rw [isCrossFoolingSet_iff]
  rintro p₁ p₂ hp₁ hp₂ hne ⟨heq, h12, h21⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨b, _, rfl⟩
  have hchk := hall a b
  rw [maliciousS_eq_matrix, maliciousS_eq_matrix] at heq h12 h21
  simp only [checkCrossPairS, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hchk
  rcases hchk with hpeq | ((h1 | h2) | h3)
  · exact hne hpeq
  · exact h1 heq
  · exact h2 h12
  · exact h3 h21

/-- Every cover of `Fin 15 × Fin 13` by `maliciousS`-monochromatic combinatorial rectangles indexed
by a finite type `ι` has at least `30` rectangles. -/
theorem thirty_le_monochromatic_cover_maliciousS {ι : Type*} [Fintype ι]
    (R : ι → Set (Fin 15 × Fin 13)) (hrect : ∀ i, IsCombRectangle (R i))
    (hmono : ∀ i, IsMonochromatic maliciousS (R i))
    (hcover : (⋃ i, R i) = Set.univ) :
    30 ≤ Fintype.card ι := by
  classical
  have hex : ∀ p : Fin 15 × Fin 13, ∃ i : ι, p ∈ R i := fun p ↦
    Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ p)
  choose idx hidx using hex
  have hinj : Set.InjOn idx (maliciousSFoolingFinset : Set (Fin 15 × Fin 13)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    exact isCrossFoolingSet_iff_forall_rect.mp isCrossFoolingSet_maliciousSFoolingFinset
      (R (idx p₁)) (hrect (idx p₁)) (hmono (idx p₁)) ⟨hidx p₁, hp₁⟩ ⟨heq ▸ hidx p₂, hp₂⟩
  rw [← card_maliciousSFoolingFinset, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_univ _

/-! ### Section 5.2 & Main Theorems: Classical Lower Bound `6` and Separation -/

/-- No depth-`5` classical communication tree computes `maliciousU`. -/
theorem not_hasClassicalComplexity_five_maliciousU :
    ¬ HasClassicalComplexity (some ∘ maliciousU) 5 :=
  not_hasClassicalComplexity_succ_of_partition_fooling (d := 4)
    horizontal_partition_crossFooling_maliciousU
    vertical_partition_crossFooling_maliciousU

/-- No depth-`5` classical communication tree computes `maliciousM`. -/
theorem not_hasClassicalComplexity_five_maliciousM :
    ¬ HasClassicalComplexity (some ∘ maliciousM) 5 :=
  not_hasClassicalComplexity_succ_of_partition_fooling (d := 4)
    horizontal_partition_crossFooling_maliciousM
    vertical_partition_crossFooling_maliciousM

/-- **Classical Lower Bound for `U`**: the classical communication complexity of `maliciousU` is
at least `6`. -/
theorem six_le_classicalComplexity_maliciousU :
    6 ≤ classicalComplexity (some ∘ maliciousU) :=
  le_classicalComplexity_of_forall_not hasClassicalComplexity_maliciousU fun d hd h ↦
    not_hasClassicalComplexity_five_maliciousU (h.mono (by omega))

/-- **Classical Lower Bound for `M`**: the classical communication complexity of `maliciousM` is
at least `6`. -/
theorem six_le_classicalComplexity_maliciousM :
    6 ≤ classicalComplexity (some ∘ maliciousM) :=
  le_classicalComplexity_of_forall_not hasClassicalComplexity_maliciousM fun d hd h ↦
    not_hasClassicalComplexity_five_maliciousM (h.mono (by omega))

/-- Exact classical communication complexity `classicalComplexity (some ∘ maliciousU) = 6`. -/
@[simp] theorem classicalComplexity_maliciousU :
    classicalComplexity (some ∘ maliciousU) = 6 :=
  le_antisymm classicalComplexity_maliciousU_le six_le_classicalComplexity_maliciousU

/-- Exact classical communication complexity `classicalComplexity (some ∘ maliciousM) = 6`. -/
@[simp] theorem classicalComplexity_maliciousM :
    classicalComplexity (some ∘ maliciousM) = 6 :=
  le_antisymm classicalComplexity_maliciousM_le six_le_classicalComplexity_maliciousM

/-- **Main Separation on `U`**: the `144 × 17` total function `maliciousU` has classical
communication complexity `6` and malicious-adversary half-duplex complexity at most `5`. -/
theorem maliciousU_separation :
    classicalComplexity (some ∘ maliciousU) = 6 ∧
      halfDuplexComplexity (some ∘ maliciousU) ≤ 5 :=
  ⟨classicalComplexity_maliciousU, halfDuplexComplexity_maliciousU_le⟩

/-- **Main Separation on `M`**: the `29 × 15` total function `maliciousM` has classical
communication complexity `6` and malicious-adversary half-duplex complexity at most `5`. -/
theorem maliciousM_separation :
    classicalComplexity (some ∘ maliciousM) = 6 ∧
      halfDuplexComplexity (some ∘ maliciousM) ≤ 5 :=
  ⟨classicalComplexity_maliciousM, halfDuplexComplexity_maliciousM_le⟩

/-- Strict separation `halfDuplexComplexity < classicalComplexity` for the total function
`maliciousU`. -/
theorem halfDuplexComplexity_lt_classicalComplexity_maliciousU :
    halfDuplexComplexity (some ∘ maliciousU) < classicalComplexity (some ∘ maliciousU) := by
  rw [classicalComplexity_maliciousU]
  exact Nat.lt_of_le_of_lt halfDuplexComplexity_maliciousU_le (by decide)

/-- Strict separation `halfDuplexComplexity < classicalComplexity` for the total function
`maliciousM`. -/
theorem halfDuplexComplexity_lt_classicalComplexity_maliciousM :
    halfDuplexComplexity (some ∘ maliciousM) < classicalComplexity (some ∘ maliciousM) := by
  rw [classicalComplexity_maliciousM]
  exact Nat.lt_of_le_of_lt halfDuplexComplexity_maliciousM_le (by decide)

/-- There exists a total function on finite input sets whose classical communication complexity is
`6` and whose half-duplex communication complexity against a malicious adversary is at most `5`.
-/
theorem exists_total_classical_six_halfDuplex_le_five :
    ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z) (f : X × Y → Z),
      classicalComplexity (some ∘ f) = 6 ∧ halfDuplexComplexity (some ∘ f) ≤ 5 :=
  ⟨Fin 29, Fin 15, Fin 16, inferInstance, inferInstance, inferInstance, maliciousM,
    maliciousM_separation⟩

end Papers.arxiv_2405_16881
