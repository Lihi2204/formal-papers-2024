module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.LowerCount

/-!
# Union-Bound Reformulation, Constant Upper Bound, and Small-Dimension Base Case

Formalizes Section 3 and the opening estimates of Section 5 of Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`) under
standard Lean axioms:

1. `admissibleQuadsFinset` (repaired `i + d ≤ ℓ`) and
   `admissibleQuadsLiteralFinset` (`i + d < ℓ`).
2. `lem_perc_unionbound_reformulation_proj`, `lem_perc_unionbound_reformulation`,
   and Case-1 counterexample `lem_perc_unionbound_reformulation_literal_false`.
3. `lem_upperboundcubeintspanconst` and
   `lem_upperboundcubeintspanconst_le` (`cSeq n k m ≤ 1000` for `225 ≤ n`, `1 ≤ m ≤ tCrit n`).
4. `lem_probintspanupperbound_small` (`\label{lem:probintspanupperbound}`, `m ≤ 14`).
-/

public section

open Finset Filter Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Topology

namespace Papers.arxiv_2406_13341

section AdmissibleFinsets

/-- Constructive decidability instance for `admissibleIndicesLiteral`. -/
instance instDecidableAdmissibleIndicesLiteral (m t l i j d : ℕ) :
    Decidable (admissibleIndicesLiteral m t l i j d) :=
  decidable_of_iff _ admissibleIndicesLiteral_iff.symm

/-- Finset of repaired admissible quadruples `(ℓ, i, j, d)` for ambient dimension `m` and
threshold `t`. -/
def admissibleQuadsFinset (m t : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc t m) ×ˢ (Finset.range t) ×ˢ (Finset.range t) ×ˢ ({0, 1, 2} : Finset ℕ)).filter
    fun q ↦ admissibleIndices m t q.1 q.2.1 q.2.2.1 q.2.2.2

theorem admissibleQuadsFinset_def (m t : ℕ) :
    admissibleQuadsFinset m t = ((Finset.Icc t m) ×ˢ (Finset.range t) ×ˢ
      (Finset.range t) ×ˢ ({0, 1, 2} : Finset ℕ)).filter
      fun q ↦ admissibleIndices m t q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold admissibleQuadsFinset; rfl

@[simp]
theorem mem_admissibleQuadsFinset {m t : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ admissibleQuadsFinset m t ↔ admissibleIndices m t q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  simp only [admissibleQuadsFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range, admissibleIndices_iff]
  exact ⟨fun h ↦ h.2, fun ⟨htl, hlm, hji, hit, hid, hd⟩ ↦ ⟨⟨⟨htl, hlm.trans (min_le_right _ _)⟩,
    hit, hji.trans_lt hit, hd⟩, ⟨htl, hlm, hji, hit, hid, hd⟩⟩⟩

/-- Finset of literal admissible quadruples `(ℓ, i, j, d)` (`i + d < ℓ`), retained solely to
state the `Q_2` Case-1 counterexample. -/
def admissibleQuadsLiteralFinset (m t : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.Icc t m) ×ˢ (Finset.range t) ×ˢ (Finset.range t) ×ˢ ({0, 1, 2} : Finset ℕ)).filter
    fun q ↦ admissibleIndicesLiteral m t q.1 q.2.1 q.2.2.1 q.2.2.2

theorem admissibleQuadsLiteralFinset_def (m t : ℕ) :
    admissibleQuadsLiteralFinset m t = ((Finset.Icc t m) ×ˢ (Finset.range t) ×ˢ
      (Finset.range t) ×ˢ ({0, 1, 2} : Finset ℕ)).filter
      fun q ↦ admissibleIndicesLiteral m t q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold admissibleQuadsLiteralFinset; rfl

@[simp]
theorem mem_admissibleQuadsLiteralFinset {m t : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ admissibleQuadsLiteralFinset m t ↔
      admissibleIndicesLiteral m t q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  simp only [admissibleQuadsLiteralFinset_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_range, admissibleIndicesLiteral_iff]
  exact ⟨fun h ↦ h.2, fun ⟨htl, hlm, hji, hit, hid, hd⟩ ↦ ⟨⟨⟨htl, hlm.trans (min_le_right _ _)⟩,
    hit, hji.trans_lt hit, hd⟩, ⟨htl, hlm, hji, hit, hid, hd⟩⟩⟩

end AdmissibleFinsets

section UnionBoundReformulation

private theorem projDim_univ {n k : ℕ} (hk : 2 ≤ k) :
    projDim (Finset.univ : Finset (Fin n → Fin k)) = n := by
  have hfree : projFreeCoords (Finset.univ : Finset (Fin n → Fin k)) = Finset.univ := by
    ext i; simp only [mem_projFreeCoords, Finset.mem_univ, true_and, iff_true]
    refine ⟨fun _ ↦ ⟨0, by omega⟩, Function.update (fun _ ↦ ⟨0, by omega⟩) i ⟨1, by omega⟩,
      fun h ↦ by rw [Function.update_self] at h; exact Nat.zero_ne_one (congrArg Fin.val h)⟩
  rw [projDim_def, hfree, Finset.card_univ, Fintype.card_fin]

private lemma pair_eq_cases {α : Type*} [DecidableEq α] {a b c d : α} (hne : a ≠ b)
    (h : ({a, b} : Finset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

private lemma areDisjointlyInternallySpanned_symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A U W : Finset V}
    (h : AreDisjointlyInternallySpanned G r A U W) :
    AreDisjointlyInternallySpanned G r A W U := by
  rw [areDisjointlyInternallySpanned_iff] at h ⊢
  obtain ⟨AU, AW, hAU, hAW, hdisj, hU, hW⟩ := h; exact ⟨AW, AU, hAW, hAU, hdisj.symm, hW, hU⟩

/-- **Union-bound reformulation on a projection**:
for `2 ≤ k`, any `m`-dimensional projection `H`, and `1 ≤ t ≤ m`, `phiProb k p m` is bounded by
the sum over `admissibleQuadsFinset m t` of `U_count * phiProb i * phiProb j`. -/
theorem lem_perc_unionbound_reformulation_proj {n k m : ℕ} (hk : 2 ≤ k) (p : unitInterval)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = m)
    {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    phiProb k p m ≤ ∑ q ∈ admissibleQuadsFinset m t,
      (U_count n k H t q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
        phiProb k p q.2.1 * phiProb k p q.2.2.1 := by
  classical
  let V := Fin n → Fin k; let G := uniformHammingGraph n k; let μ := bernoulliHomMeasure V p
  let pairEvent (q : Finset V × Finset (Finset V) × ℕ) : Set (V → Bool) :=
    {ω | ∃ Hi Hj, q.2.1 = {Hi, Hj} ∧ AreDisjointlyInternallySpanned G 2 (infectedSet ω) Hi Hj}
  have hcover : internallySpannedEvent G 2 H ⊆ ⋃ q ∈ candQuads n k H t, pairEvent q := by
    intro ω hω; rw [mem_internallySpannedEvent] at hω
    obtain ⟨_, _, _, _, Hl, Hi, Hj, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hdisj, hmem⟩ := lem_wittnessingquad hk hH hω ht1 (hdim ▸ htm)
    exact Set.mem_iUnion₂.mpr ⟨(Hl, {Hi, Hj}, _), hmem, Hi, Hj, rfl, hdisj⟩
  let idx : Finset V × Finset (Finset V) × ℕ → ℕ × ℕ × ℕ × ℕ := fun q ↦
    (projDim q.1, q.2.1.sup projDim, (∑ X ∈ q.2.1, projDim X) - q.2.1.sup projDim, q.2.2)
  have hq_idx : ∀ q ∈ candQuads n k H t, ∃ Hi Hj : Finset V,
      IsProjection n k Hi ∧ IsProjection n k Hj ∧ q.2.1 = {Hi, Hj} ∧ Hi ≠ Hj ∧
      projDim Hj ≤ projDim Hi ∧ idx q = (projDim q.1, projDim Hi, projDim Hj, q.2.2) := by
    rintro ⟨Hl, pair, d⟩ hq
    obtain ⟨_, _, ⟨Hi, Hj, hHi, _, hHj, _, rfl, hne, _, hji, _, _, _⟩, _⟩ := mem_candQuads.mp hq
    refine ⟨Hi, Hj, hHi, hHj, rfl, hne, hji, ?_⟩
    simp only [idx, Finset.sup_insert, Finset.sup_singleton, max_eq_left hji]
    rw [Finset.sum_pair hne, Nat.add_sub_cancel_left]
  have hterm_le : ∀ q ∈ candQuads n k H t,
      μ.real (pairEvent q) ≤ phiProb k p (idx q).2.1 * phiProb k p (idx q).2.2.1 := by
    intro q hq; obtain ⟨Hi, Hj, hHi, hHj, hpair, hne, _, hidx⟩ := hq_idx q hq
    have hsub : pairEvent q ⊆ disjointlyInternallySpannedEvent G 2 Hi Hj := by
      intro ω ⟨A, B, hAB, hdisj⟩; rw [mem_disjointlyInternallySpannedEvent]
      rcases pair_eq_cases hne (hpair.symm.trans hAB) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj
      · exact areDisjointlyInternallySpanned_symm hdisj
    rw [hidx]; dsimp only
    rw [← prob_internallySpannedEvent_projSubcube hk p hHi,
      ← prob_internallySpannedEvent_projSubcube hk p hHj]
    exact (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans
      (lem_vandenbergkesten G 2 p Hi Hj)
  have hU_sub : ∀ a : ℕ × ℕ × ℕ × ℕ, (candQuads n k H t).filter (fun q ↦ idx q = a) ⊆
      (candQuads n k H t).filter (fun q ↦ projDim q.1 = a.1 ∧ a.2.2.1 ≤ a.2.1 ∧
        (∃ Hi Hj, q.2.1 = {Hi, Hj} ∧ projDim Hi = a.2.1 ∧ projDim Hj = a.2.2.1) ∧
        q.2.2 = a.2.2.2) := by
    rintro ⟨l, i, j, d⟩ q hq; rw [Finset.mem_filter] at hq ⊢
    obtain ⟨Hi, Hj, _, _, hpair, _, hji, hidx⟩ := hq_idx q hq.1
    obtain ⟨h1, h2, h3, h4⟩ :
        projDim q.1 = l ∧ projDim Hi = i ∧ projDim Hj = j ∧ q.2.2 = d := by
      simpa only [Prod.mk.injEq] using hidx.symm.trans hq.2
    exact ⟨hq.1, h1, h2 ▸ h3 ▸ hji, ⟨Hi, Hj, hpair, h2, h3⟩, h4⟩
  have hmaps : ∀ q ∈ candQuads n k H t, idx q ∈ admissibleQuadsFinset m t := by
    intro q hq; rw [mem_admissibleQuadsFinset]; by_contra hadm
    have hpos : (0 : ℝ) < U_count n k H t (idx q).1 (idx q).2.1 (idx q).2.2.1 (idx q).2.2.2 := by
      rw [U_count_def]; exact_mod_cast (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr
        ⟨hq, rfl⟩⟩ : 0 < ((candQuads n k H t).filter fun q₁ ↦ idx q₁ = idx q).card).trans_le
        (Finset.card_le_card (hU_sub (idx q)))
    have hU_eq := lem_U_count hk hH hdim (t := t)
      (l := (idx q).1) (i := (idx q).2.1) (j := (idx q).2.2.1) (d := (idx q).2.2.2)
    rw [ite_eq_right_iff.mpr fun h ↦ (hadm h).elim, mul_zero] at hU_eq; linarith
  calc phiProb k p m
      = μ.real (internallySpannedEvent G 2 H) := by
        rw [← hdim]; exact (prob_internallySpannedEvent_projSubcube hk p hH).symm
    _ ≤ μ.real (⋃ q ∈ candQuads n k H t, pairEvent q) :=
        measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ q ∈ candQuads n k H t, μ.real (pairEvent q) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ candQuads n k H t, phiProb k p (idx q).2.1 * phiProb k p (idx q).2.2.1 :=
        Finset.sum_le_sum hterm_le
    _ = ∑ a ∈ admissibleQuadsFinset m t, (((candQuads n k H t).filter (idx · = a)).card : ℝ) *
          (phiProb k p a.2.1 * phiProb k p a.2.2.1) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_congr rfl (fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ admissibleQuadsFinset m t, (U_count n k H t a.1 a.2.1 a.2.2.1 a.2.2.2 : ℝ) *
          phiProb k p a.2.1 * phiProb k p a.2.2.1 :=
        Finset.sum_le_sum fun a _ ↦ by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by rw [U_count_def]; exact Finset.card_le_card (hU_sub a)))
            (mul_nonneg (phiProb_nonneg k p a.2.1) (phiProb_nonneg k p a.2.2.1))

/-- **Union-bound reformulation (`\label{lem:perc_unionbound_reformulation}`,
`eq:perc_unionbound_reformulation`)**: for `2 ≤ k` and `1 ≤ t ≤ n`,
`percolatesProb n k p` is bounded by the sum over `admissibleQuadsFinset n t`. -/
theorem lem_perc_unionbound_reformulation {n k : ℕ} (hk : 2 ≤ k)
    (p : unitInterval) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    percolatesProb n k p ≤ ∑ q ∈ admissibleQuadsFinset n t,
      (U_count n k Finset.univ t q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
        phiProb k p q.2.1 * phiProb k p q.2.2.1 := by
  rw [← phiProb_def]
  exact lem_perc_unionbound_reformulation_proj hk p (isProjection_univ n (by omega))
    (projDim_univ hk) ht1 htn

private theorem bernoulliHomMeasure_real_forall_true {ι : Type*} (p : unitInterval)
    (S : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω | ∀ v ∈ S, ω v = true} = (p : ℝ) ^ S.card := by
  have hpre : {ω : ι → Bool | ∀ v ∈ S, ω v = true} = (S : Set ι).domRestrict ⁻¹'
      ({fun _ : ↥(S : Set ι) ↦ true} : Set (↥(S : Set ι) → Bool)) := by ext ω; simp [funext_iff]
  have hf : Measurable ((S : Set ι).domRestrict (π := fun _ ↦ Bool)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [hpre, bernoulliHomMeasure_def, measureReal_def,
    ← Measure.map_apply hf (measurableSet_singleton _), map_domRestrict_bernoulliProdMeasure,
    ← measureReal_def, bernoulliProdMeasure_real_singleton]
  simp [Finset.prod_const]

private lemma phiProb_one_two (p : unitInterval) : phiProb 2 p 1 = (p : ℝ) ^ 2 := by
  rw [phiProb_def, percolatesProb_def]
  let u₀ : Fin 1 → Fin 2 := fun _ ↦ 0; let u₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have hu01 : u₀ ≠ u₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val (congrFun h 0))
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  have hev : percolatesEvent (uniformHammingGraph 1 2) 2 = {ω : (Fin 1 → Fin 2) → Bool |
      ∀ v ∈ ({u₀, u₁} : Finset (Fin 1 → Fin 2)), ω v = true} := by
    ext ω; rw [mem_percolatesEvent, Set.mem_ofPred_eq]; constructor
    · intro hperc v hv; by_contra hne
      let other : Fin 1 → Fin 2 := fun i ↦ 1 - v i
      have hsub : infectedSet ω ⊆ {other} := fun w hw ↦ by
        rw [Finset.mem_singleton]; ext i; rw [Subsingleton.elim i 0]
        have hw0 : w 0 ≠ v 0 := fun heq ↦ Bool.false_ne_true <| by
          have hwv : w = v := funext fun j ↦ (Subsingleton.elim j 0) ▸ heq
          rw [← Bool.eq_false_iff.mpr hne, ← hwv]; exact mem_infectedSet.mp hw
        rcases hfin2 (v 0) with hv0 | hv0 <;> rcases hfin2 (w 0) with hw0' | hw0' <;>
          first | exact absurd (hw0'.trans hv0.symm) hw0 | simp [other, hv0, hw0']
      have hcl :=
        bpClosure_subset_of_isBpClosed hsub (lem_projclosed (isProjection_singleton other))
      rw [(isNeighborPercolating_iff_bpClosure_eq_univ _ 2 _).mp hperc] at hcl
      have h0 : (v 0).1 = (1 - v 0).1 :=
        congrArg Fin.val (congrFun (Finset.mem_singleton.mp (hcl (Finset.mem_univ v))) 0)
      omega
    · intro hall
      rw [show infectedSet ω = Finset.univ from Finset.eq_univ_iff_forall.mpr fun v ↦ by
        rw [mem_infectedSet]; refine hall v ?_
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hfin2 (v 0) with hv0 | hv0 <;> [left; right] <;>
          exact funext fun i ↦ (Subsingleton.elim i 0) ▸ hv0]
      exact isNeighborPercolating_univ 2
  rw [hev, bernoulliHomMeasure_real_forall_true p {u₀, u₁}, Finset.card_pair hu01]

private lemma percolatesProb_two_two (p : unitInterval) :
    percolatesProb 2 2 p = 2 * (p : ℝ) ^ 2 - (p : ℝ) ^ 4 := by
  rw [percolatesProb_def]
  let a00 : Fin 2 → Fin 2 := ![0, 0]; let a01 : Fin 2 → Fin 2 := ![0, 1]
  let a10 : Fin 2 → Fin 2 := ![1, 0]; let a11 : Fin 2 → Fin 2 := ![1, 1]
  have hv4 : ∀ v : Fin 2 → Fin 2, v = a00 ∨ v = a01 ∨ v = a10 ∨ v = a11 := fun v ↦ by
    have hx : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
    rcases hx (v 0) with h0 | h0 <;> rcases hx (v 1) with h1 | h1 <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      exact funext fun | 0 => h0 | 1 => h1
  let E1 : Set ((Fin 2 → Fin 2) → Bool) :=
    {ω | ∀ v ∈ ({a00, a11} : Finset (Fin 2 → Fin 2)), ω v = true}
  let E2 : Set ((Fin 2 → Fin 2) → Bool) :=
    {ω | ∀ v ∈ ({a01, a10} : Finset (Fin 2 → Fin 2)), ω v = true}
  have ha00_11 : a00 ≠ a11 := by decide
  have ha01_10 : a01 ≠ a10 := by decide
  have hE1_E2 : E1 ∩ E2 = {ω | ∀ v ∈ (Finset.univ : Finset (Fin 2 → Fin 2)), ω v = true} := by
    ext ω; simp only [E1, E2, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.mem_univ, true_implies]
    exact ⟨fun ⟨⟨h00, h11⟩, ⟨h01, h10⟩⟩ v ↦ by
        rcases hv4 v with rfl | rfl | rfl | rfl <;> assumption,
      fun hall ↦ ⟨⟨hall a00, hall a11⟩, ⟨hall a01, hall a10⟩⟩⟩
  let G := uniformHammingGraph 2 2
  have hadj : ∀ x y : Fin 2 → Fin 2, (x 0 ≠ y 0 ∧ x 1 = y 1) ∨ (x 0 = y 0 ∧ x 1 ≠ y 1) →
      G.Adj x y := fun x y h ↦ uniformHammingGraph_adj.mpr (by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨0, h0, fun | 0 => fun h ↦ (h rfl).elim | 1 => fun _ ↦ h1⟩
    · exact ⟨1, h1, fun | 0 => fun _ ↦ h0 | 1 => fun h ↦ (h rfl).elim⟩)
  have hdiag : ∀ x y : Fin 2 → Fin 2, x ≠ y →
      (∀ u : Fin 2 → Fin 2, u = x ∨ u = y ∨ (G.Adj u x ∧ G.Adj u y)) →
      ∀ ω, (∀ v ∈ ({x, y} : Finset (Fin 2 → Fin 2)), ω v = true) →
        G.IsNeighborPercolating 2 (infectedSet ω) := fun x y hxy hall ω hω ↦
    ⟨1, Finset.eq_univ_iff_forall.mpr fun u ↦ by
      rw [neighborBootstrapSet_succ, neighborBootstrapSet_zero, mem_neighborBootstrapStep]
      rcases hall u with rfl | rfl | ⟨hux, huy⟩
      · exact Or.inl (mem_infectedSet.mpr (hω _ (by simp)))
      · exact Or.inl (mem_infectedSet.mpr (hω _ (by simp)))
      · refine Or.inr ((Finset.card_pair hxy).symm.trans_le (Finset.card_le_card fun v hv ↦ ?_))
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          mem_infectedSet] at hv ⊢
        rcases hv with rfl | rfl <;> [exact ⟨hω _ (by simp), hux⟩; exact ⟨hω _ (by simp), huy⟩]⟩
  have hev_eq : percolatesEvent G 2 = E1 ∪ E2 := by
    refine Set.Subset.antisymm ?_ fun ω hω ↦ ?_
    · intro ω hω; rw [mem_percolatesEvent, isNeighborPercolating_iff_bpClosure_eq_univ] at hω
      by_contra hnot
      have hpair_f : ∀ x y : Fin 2 → Fin 2,
          ¬ (∀ v ∈ ({x, y} : Finset (Fin 2 → Fin 2)), ω v = true) →
          ω x = false ∨ ω y = false := fun x y hf ↦ by
        by_contra h; rw [not_or] at h
        exact hf fun v hv ↦ (Finset.mem_insert.mp hv).elim
          (fun h1 ↦ h1 ▸ Bool.eq_true_of_not_eq_false h.1)
          (fun h2 ↦ (Finset.mem_singleton.mp h2) ▸ Bool.eq_true_of_not_eq_false h.2)
      have hkill' : ∀ i₀ : Fin 2, ∀ b : Fin 2 → Fin 2,
          (∀ v, ω v = true → v i₀ = b i₀) → False := fun i₀ b hb ↦ by
        have hF : (Finset.univ.erase i₀).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hcl := bpClosure_subset_of_isBpClosed (G := G) (r := 2) (fun v hv ↦
          mem_projSubcube.mpr fun i hi ↦ (by
            by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) : i = i₀) ▸
            hb v (mem_infectedSet.mp hv))
          (lem_projclosed (isProjection_projSubcube (Finset.univ.erase i₀) b))
        rw [hω] at hcl; have hcard := Finset.card_le_card hcl
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_projSubcube, hF] at hcard
        omega
      rcases hpair_f a00 a11 (fun h ↦ hnot (Or.inl h)) with h0 | h0 <;>
        rcases hpair_f a01 a10 (fun h ↦ hnot (Or.inr h)) with h1 | h1 <;>
        [refine hkill' 0 a11 ?_; refine hkill' 1 a11 ?_;
          refine hkill' 1 a00 ?_; refine hkill' 0 a00 ?_] <;>
        exact fun v hv ↦ by rcases hv4 v with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd (h0.symm.trans hv) Bool.false_ne_true |
            exact absurd (h1.symm.trans hv) Bool.false_ne_true
    · rw [mem_percolatesEvent]
      have h01_00 := hadj a01 a00 (Or.inr ⟨rfl, by decide⟩)
      have h01_11 := hadj a01 a11 (Or.inl ⟨by decide, rfl⟩)
      have h10_00 := hadj a10 a00 (Or.inl ⟨by decide, rfl⟩)
      have h10_11 := hadj a10 a11 (Or.inr ⟨rfl, by decide⟩)
      rcases hω with h1 | h2
      · exact hdiag a00 a11 ha00_11 (fun u ↦ by
          rcases hv4 u with rfl | rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr (Or.inr ⟨h01_00, h01_11⟩),
            Or.inr (Or.inr ⟨h10_00, h10_11⟩), Or.inr (Or.inl rfl)]) ω h1
      · exact hdiag a01 a10 ha01_10 (fun u ↦ by
          rcases hv4 u with rfl | rfl | rfl | rfl
          exacts [Or.inr (Or.inr ⟨h01_00.symm, h10_00.symm⟩), Or.inl rfl,
            Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h01_11.symm, h10_11.symm⟩)]) ω h2
  change (bernoulliHomMeasure (Fin 2 → Fin 2) p).real (percolatesEvent G 2) = _
  rw [hev_eq]
  let μ := bernoulliHomMeasure (Fin 2 → Fin 2) p
  have hunion := MeasureTheory.measureReal_union_add_inter (μ := μ) (s := E1)
    (Set.Countable.measurableSet (Set.to_countable E2))
    (measure_ne_top μ E1) (measure_ne_top μ E2)
  rw [(bernoulliHomMeasure_real_forall_true p {a00, a11}).trans
      (by rw [Finset.card_pair ha00_11]),
    (bernoulliHomMeasure_real_forall_true p {a01, a10}).trans (by rw [Finset.card_pair ha01_10]),
    show μ.real (E1 ∩ E2) = (p : ℝ) ^ 4 by
      rw [hE1_E2, bernoulliHomMeasure_real_forall_true p Finset.univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin]; norm_num] at hunion
  linarith

/-- **Case-1 Counterexample to literal `lem:perc_unionbound_reformulation`**:
on `Q_2` (`n = 2, k = 2, t = 2`) at `p = 1/4`, the literal sum over `admissibleQuadsLiteralFinset`
evaluates to `4 / 256`, strictly smaller than `percolatesProb 2 2 p = 31 / 256`. -/
theorem lem_perc_unionbound_reformulation_literal_false :
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    ∑ q ∈ admissibleQuadsLiteralFinset 2 2,
      (U_count 2 2 Finset.univ 2 q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
        phiProb 2 p q.2.1 * phiProb 2 p q.2.2.1 < percolatesProb 2 2 p := by
  intro p
  have hset : admissibleQuadsLiteralFinset 2 2 = {(2, 1, 1, 0)} := by
    ext ⟨l, i, j, d⟩; simp only [mem_admissibleQuadsLiteralFinset, admissibleIndicesLiteral_iff,
      Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq]; omega
  have hU : (U_count 2 2 Finset.univ 2 2 1 1 0 : ℝ) = 4 := by
    have h0 := lem_U_count (n := 2) (k := 2) (m := 2) (t := 2) (l := 2) (i := 1) (j := 1) (d := 0)
      (by omega) (isProjection_univ 2 (by omega)) (projDim_univ (by omega))
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_left_iff.mpr fun h ↦
      (h (admissibleIndices_iff.mpr (by simp))).elim] at h0; norm_num at h0; exact h0
  rw [hset, Finset.sum_singleton, hU, phiProb_one_two, percolatesProb_two_two]; norm_num [p]

end UnionBoundReformulation

section ConstantBound

private lemma one_le_nine_sqrt2_div_ten : (1 : ℝ) ≤ 9 * Real.sqrt 2 / 10 := by
  linarith [Real.le_sqrt_of_sq_le (by norm_num : (10 / 9 : ℝ) ^ 2 ≤ 2)]

private lemma half_nine_sqrt2_pow14_le :
    (1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ 14 ≤ 15 := by
  have hsq : (9 * Real.sqrt 2 / 10) ^ 2 = 81 / 50 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [show (9 * Real.sqrt 2 / 10) ^ 14 = ((9 * Real.sqrt 2 / 10) ^ 2) ^ 7 by ring, hsq]; norm_num

private lemma cSeq_add_fourteen_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (d : ℕ) :
    cSeq n k (14 + d) ≤ (1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ 14 *
      Real.exp (4 * (d : ℝ) / (n : ℝ) +
        ∑ j ∈ Finset.range d, (k : ℝ) ^ (-(((j + 4 : ℕ) : ℝ) / 2))) := by
  induction d with
  | zero => rw [Nat.add_zero, cSeq_le_fourteen n k (by omega) (by omega)]; simp
  | succ d ih =>
    rw [show 14 + (d + 1) = (14 + d) + 1 by omega, cSeq_ge_fifteen n k (by omega),
      Nat.add_sub_cancel]
    have h1 : 1 + (k : ℝ) ^ (-(((14 + d + 1 : ℕ) : ℝ) - 11) / 2) ≤
        Real.exp ((k : ℝ) ^ (-(((d + 4 : ℕ) : ℝ) / 2))) := by
      rw [show -(((14 + d + 1 : ℕ) : ℝ) - 11) / 2 = -(((d + 4 : ℕ) : ℝ) / 2) by push_cast; ring,
        add_comm]; exact Real.add_one_le_exp _
    refine (mul_le_mul (mul_le_mul ih h1 (by positivity) (by positivity))
      (add_comm (1 : ℝ) (4 / (n : ℝ)) ▸ Real.add_one_le_exp (4 / (n : ℝ)))
      (by positivity) (by positivity)).trans_eq ?_
    rw [mul_assoc ((1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ 14),
      mul_assoc ((1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ 14), ← Real.exp_add, ← Real.exp_add,
      Finset.sum_range_succ]; congr 2; push_cast; ring

/-- **Constant upper bound**: for `1 ≤ n`, `2 ≤ k`,
and `1 ≤ m ≤ tCrit n`, `cSeq n k m` is bounded explicitly by the exponential of the finite
geometric and `4 * tCrit n / n` sums. -/
theorem lem_upperboundcubeintspanconst {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ tCrit n) :
    cSeq n k m ≤ (1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ 14 *
      Real.exp (4 * (tCrit n : ℝ) / (n : ℝ) +
        (1 - (k : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (k : ℝ) ^ (-2 : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let r : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hgeom_nonneg : 0 ≤ (1 - r)⁻¹ * (k : ℝ) ^ (-2 : ℝ) :=
    mul_nonneg (inv_nonneg.mpr (by linarith)) (by positivity)
  by_cases ht14 : tCrit n ≤ 14
  · rw [cSeq_le_fourteen n k hm1 (hm.trans ht14)]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_nine_sqrt2_div_ten (hm.trans ht14)) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp
        (add_nonneg (show 0 ≤ 4 * (tCrit n : ℝ) / (n : ℝ) by positivity) hgeom_nonneg)))
  · let d : ℕ := tCrit n - 14
    have h4d : 4 * (d : ℝ) / (n : ℝ) ≤ 4 * (tCrit n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.sub_le (tCrit n) 14) (by norm_num)) (by positivity)
    have hgeom_le : ∑ j ∈ Finset.range d, (k : ℝ) ^ (-(((j + 4 : ℕ) : ℝ) / 2)) ≤
        (1 - r)⁻¹ * (k : ℝ) ^ (-2 : ℝ) := by
      have hsum_eq : ∑ j ∈ Finset.range d, (k : ℝ) ^ (-(((j + 4 : ℕ) : ℝ) / 2)) =
          (k : ℝ) ^ (-2 : ℝ) * ∑ j ∈ Finset.range d, r ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_add hk0]; congr 1; push_cast
        ring
      have hsum_le : ∑ j ∈ Finset.range d, r ^ j ≤ (1 - r)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (show 0 < 1 - r by linarith)]
        linarith [geom_sum_mul r d, pow_nonneg (Real.rpow_nonneg hk0.le (-(1 / 2 : ℝ))) d]
      rw [hsum_eq, mul_comm (1 - r)⁻¹]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    refine (cSeq_mono_of_one_le hn hk hm1 hm).trans ?_
    conv_lhs => rw [show tCrit n = 14 + d by omega]
    exact (cSeq_add_fourteen_le hn hk d).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (add_le_add h4d hgeom_le)) (by positivity))

/-- **Numerical corollary of `lem_upperboundcubeintspanconst`**:
for `225 ≤ n`, `2 ≤ k`, and `1 ≤ m ≤ tCrit n`, `cSeq n k m ≤ 1000`. -/
theorem lem_upperboundcubeintspanconst_le {n k : ℕ} (hn : 225 ≤ n) (hk : 2 ≤ k) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ tCrit n) : cSeq n k m ≤ 1000 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht_le : (tCrit n : ℝ) ≤ 2 * Real.sqrt n := by
    rw [tCrit_def]
    exact (by exact_mod_cast Nat.sub_le (Nat.floor (2 * Real.sqrt n)) 2 :
      ((Nat.floor (2 * Real.sqrt n) - 2 : ℕ) : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  have h4t : 4 * (tCrit n : ℝ) / (n : ℝ) ≤ 1 := by
    have hsqrt15 : (15 : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (show (15 : ℝ) ^ 2 ≤ n by norm_cast)
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hk_neg_half : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    refine (Real.rpow_le_rpow_of_nonpos zero_lt_two hk2 (by norm_num)).trans ?_
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, inv_eq_one_div,
      div_le_div_iff₀ (Real.sqrt_pos.mpr two_pos) (by norm_num)]
    linarith [Real.le_sqrt_of_sq_le (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 2)]
  have hgeom1 : (1 - (k : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (k : ℝ) ^ (-2 : ℝ) ≤ 1 := by
    have hinv : (1 - (k : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    exact (mul_le_mul hinv ((Real.rpow_le_rpow_of_nonpos zero_lt_two hk2
      (by norm_num : (-2 : ℝ) ≤ 0)).trans (by norm_num : (2 : ℝ) ^ (-2 : ℝ) ≤ 1 / 4))
      (by positivity) (by norm_num)).trans (by norm_num)
  have he1 : Real.exp 1 ≤ 3 := by
    have hbd := Real.exp_bound (x := 1) (by norm_num) (n := 3) (by norm_num)
    rw [show (∑ m ∈ Finset.range 3, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 5 / 2 by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num] at hbd
    linarith [(abs_le.mp hbd).2]
  have hexp9 : Real.exp (4 * (tCrit n : ℝ) / (n : ℝ) +
      (1 - (k : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (k : ℝ) ^ (-2 : ℝ)) ≤ 9 := by
    refine (Real.exp_le_exp.mpr (by linarith : _ ≤ (2 : ℝ))).trans ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 2).trans (by norm_num)
  exact (lem_upperboundcubeintspanconst (by omega) hk hm1 hm).trans
    ((mul_le_mul half_nine_sqrt2_pow14_le hexp9 (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num))

end ConstantBound

section SmallDimensionBound

private lemma sqrt_pLower_eq' {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    Real.sqrt (pLower n k) = (1 / (n : ℝ)) * (k : ℝ) ^ (-Real.sqrt n + 1 / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [pLower_def, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hk0.le, show (-2 : ℝ) * (1 / 2) = -1 by norm_num,
    show (-2 * Real.sqrt n + 1) * (1 / 2) = -Real.sqrt n + 1 / 2 by ring,
    Real.rpow_neg_one, ← one_div]

private lemma nine_sqrt2_pow_sub_two {m : ℕ} (hm : 2 ≤ m) :
    (9 * Real.sqrt 2 / 10) ^ m = (9 * Real.sqrt 2 / 10) ^ (m - 2) * (81 / 50 : ℝ) := by
  have hsq : (9 * Real.sqrt 2 / 10) ^ 2 = (81 / 50 : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nth_rw 1 [show m = (m - 2) + 2 by omega]; rw [pow_add, hsq]

private lemma phiProb_zero_eq {k : ℕ} (p : unitInterval) : phiProb k p 0 = (p : ℝ) := by
  rw [phiProb_def, percolatesProb_def]
  let v₀ : Fin 0 → Fin k := Fin.elim0
  have hev : percolatesEvent (uniformHammingGraph 0 k) 2 =
      {ω : (Fin 0 → Fin k) → Bool | ∀ v ∈ ({v₀} : Finset (Fin 0 → Fin k)), ω v = true} := by
    ext ω; simp only [mem_percolatesEvent, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    refine ⟨fun hperc ↦ ?_, fun htrue ↦ by
      rw [show infectedSet ω = Finset.univ from Finset.eq_univ_iff_forall.mpr fun v ↦ by
        rw [mem_infectedSet, Subsingleton.elim v v₀]; exact htrue]
      exact isNeighborPercolating_univ 2⟩
    by_contra hne
    have hemp : infectedSet ω = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
      Bool.false_ne_true <| by
        rw [← Bool.eq_false_iff.mpr hne, ← Subsingleton.elim w v₀]; exact mem_infectedSet.mp hw
    have hcl : bpClosure (uniformHammingGraph 0 k) 2 ∅ = ∅ :=
      isBpClosed_iff.mp (isBpClosed_iff_forall_lt.mpr fun _ _ ↦ by simp)
    have huniv := (isNeighborPercolating_iff_bpClosure_eq_univ _ 2 _).mp hperc
    rw [hemp, hcl] at huniv; exact Finset.notMem_empty v₀ (huniv ▸ Finset.mem_univ v₀)
  rw [hev, bernoulliHomMeasure_real_forall_true p {v₀}, Finset.card_singleton, pow_one]

private lemma phiProb_one_le {k : ℕ} (hk : 2 ≤ k) (p : unitInterval) :
    phiProb k p 1 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * (p : ℝ) ^ 2 := by
  rw [phiProb_def, percolatesProb_def]
  let V := Fin 1 → Fin k; let S2 := (Finset.univ : Finset V).powersetCard 2
  have hcover : percolatesEvent (uniformHammingGraph 1 k) 2 ⊆
      ⋃ s ∈ S2, {ω : V → Bool | ∀ v ∈ s, ω v = true} := by
    intro ω hω; rw [mem_percolatesEvent] at hω
    have hcard2 : 2 ≤ (infectedSet ω).card := by
      by_contra hlt
      have hlt1 : (infectedSet ω).card ≤ 1 := by omega
      have hcl : bpClosure (uniformHammingGraph 1 k) 2 (infectedSet ω) = infectedSet ω := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlt1 with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, ← isBpClosed_iff, isBpClosed_iff_forall_lt]
          intro v _; simp
        · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
          rw [hv]; exact isBpClosed_iff.mp (lem_projclosed (isProjection_singleton v))
      have hcard_eq := congrArg Finset.card
        (((isNeighborPercolating_iff_bpClosure_eq_univ _ 2 _).mp hω).symm.trans hcl)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one] at hcard_eq; omega
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard2
    exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩,
      fun v hv ↦ mem_infectedSet.mp (hs_sub hv)⟩
  have hS2_card : (S2.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have h1 : ((2 * S2.card : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
      rw [show S2.card = Nat.choose k 2 by simp [S2, V]]
      exact_mod_cast (by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd])
    push_cast [show 1 ≤ k by omega] at h1; linarith
  refine ((measureReal_mono (μ := bernoulliHomMeasure V p) hcover (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le S2 _)).trans_eq ?_
  rw [Finset.sum_congr rfl (fun s hs ↦ by
    rw [bernoulliHomMeasure_real_forall_true, (Finset.mem_powersetCard.mp hs).2]),
    Finset.sum_const, nsmul_eq_mul, hS2_card]

private lemma case1_term_eq {n k m : ℕ} (hk : 2 ≤ k) (hm2 : 2 ≤ m) (hm14 : m ≤ 14)
    {p : ℝ} (hp0 : 0 < p) :
    (U_count m k Finset.univ m m (m - 2) 0 2 : ℝ) * Phi n k p (m - 2) * Phi n k p 0 =
      (50 / 81 : ℝ) * Phi n k p m := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hU := lem_U_count (n := m) (k := k) (m := m) (t := m) (l := m) (i := m - 2) (j := 0)
    (d := 2) hk (isProjection_univ m (by omega)) (projDim_univ hk)
  rw [ite_eq_left_iff.mpr fun h ↦ (h (admissibleIndices_iff.mpr
    ⟨le_rfl, le_min (by omega) le_rfl, Nat.zero_le _, by omega, by omega, by simp⟩)).elim,
    mul_one, Nat.choose_self, show m - (m - 2) = 2 by omega, Nat.choose_self,
    show m - 2 + 0 + 2 - m = 0 by omega, Nat.choose_zero_right,
    show m + m - (m - 2) - 0 - 2 = m by omega] at hU
  have hfact : (Nat.choose m (m - 2) : ℝ) * ((m - 2).factorial : ℝ) = (m.factorial : ℝ) / 2 := by
    have hR : ((m.choose (m - 2) * 2 * (m - 2).factorial : ℕ) : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast (by
        rw [Nat.choose_symm hm2, ← Nat.factorial_two]
        exact Nat.choose_mul_factorial_mul_factorial hm2)
    push_cast at hR; linarith
  have hc_m2 : (if m - 2 = 0 then (1 / 2 : ℝ) else 1) * cSeq n k (m - 2) =
      (1 / 2 : ℝ) * (9 * Real.sqrt 2 / 10) ^ (m - 2) := by
    by_cases hm2_eq : m = 2
    · subst hm2_eq; simp [cSeq_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), one_mul,
        cSeq_le_fourteen n k (by omega) (by omega)]
  have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm2]; norm_num
  have htwo : (2 : ℝ) ^ (-((m - 2 : ℕ) : ℝ) / 2) = 2 * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [hcast, show -((m : ℝ) - 2) / 2 = -(m : ℝ) / 2 + 1 by ring, Real.rpow_add two_pos,
      Real.rpow_one]; ring
  have hp_pow : p ^ (((m - 2 : ℕ) : ℝ) / 2 + 1) * p = p ^ ((m : ℝ) / 2 + 1) := by
    rw [hcast, show ((m : ℝ) - 2) / 2 + 1 = ((m : ℝ) / 2 + 1) + (-1 : ℝ) by ring,
      Real.rpow_add hp0, mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ hp0.ne', mul_one]
  have hk_pow : (k : ℝ) ^ m * (k : ℝ) ^ ((((m - 2 : ℕ) : ℝ) ^ 2 +
      2 * ((m - 2 : ℕ) : ℝ)) / 4) = (k : ℝ) ^ (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 4) := by
    rw [← Real.rpow_natCast (k : ℝ) m, ← Real.rpow_add hk0, hcast]; congr 1; ring
  have hkm1 : ((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 1) ^ (m - 2) = ((k : ℝ) - 1) ^ m := by
    rw [← pow_add, show 2 + (m - 2) = m by omega]
  rw [hU, Phi_zero, Phi_def, Phi_def, cSeq_le_fourteen n k (by omega) hm14,
    nine_sqrt2_pow_sub_two hm2]
  simp only [Nat.cast_one, one_mul, mul_one]
  calc _ = ((if m - 2 = 0 then (1 / 2 : ℝ) else 1) * cSeq n k (m - 2)) *
          (p ^ (((m - 2 : ℕ) : ℝ) / 2 + 1) * p) * (↑(m.choose (m - 2)) * ↑(m - 2).factorial) *
          (2 : ℝ) ^ (-((m - 2 : ℕ) : ℝ) / 2) * ((↑k - 1) ^ 2 * (↑k - 1) ^ (m - 2)) *
          (↑k ^ m * ↑k ^ ((((m - 2 : ℕ) : ℝ) ^ 2 + 2 * ((m - 2 : ℕ) : ℝ)) / 4)) := by ring
    _ = _ := by rw [hc_m2, hp_pow, hfact, htwo, hkm1, hk_pow]; ring

private lemma case2_term_eq {n k m i j : ℕ} (hk : 2 ≤ k) (hm4 : 4 ≤ m) (hm14 : m ≤ 14)
    (hj1 : 1 ≤ j) (hji : j ≤ i) (hij : i + j = m - 2) {p : ℝ} (hp0 : 0 < p) :
    (U_count m k Finset.univ m m i j 2 : ℝ) * Phi n k p i * Phi n k p j =
      (25 / 81 : ℝ) * (if i = j then (1 / 2 : ℝ) else 1) *
        (k : ℝ) ^ (-((i * j : ℕ) : ℝ) / 2) * Phi n k p m := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hU := lem_U_count (n := m) (k := k) (m := m) (t := m) (l := m) (i := i) (j := j)
    (d := 2) hk (isProjection_univ m (by omega)) (projDim_univ hk)
  rw [ite_eq_left_iff.mpr fun h ↦ (h (admissibleIndices_iff.mpr
    ⟨le_rfl, le_min (by omega) le_rfl, hji, by omega, by omega, by simp⟩)).elim, mul_one,
    Nat.choose_self, show i + j + 2 - m = 0 by omega, Nat.choose_zero_right,
    show m + m - i - j - 2 = m by omega] at hU
  have hfact_R : (Nat.choose m i : ℝ) * (Nat.choose (m - i) 2 : ℝ) *
      (i.factorial : ℝ) * (j.factorial : ℝ) = (m.factorial : ℝ) / 2 := by
    have hmi : m - i = j + 2 := by omega
    have hR : ((2 * (m.choose i * (m - i).choose 2 * i.factorial * j.factorial) : ℕ) : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast (by
        rw [show 2 * (m.choose i * (m - i).choose 2 * i.factorial * j.factorial) =
          m.choose i * i.factorial * (2 * (m - i).choose 2 * j.factorial) by ring, hmi,
          Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (j + 2)).two_dvd,
          show (j + 2) * (j + 2 - 1) * j.factorial = (m - i).factorial by
            rw [hmi, show j + 2 - 1 = j + 1 by omega]; simp [Nat.factorial_succ]; ring]
        exact Nat.choose_mul_factorial_mul_factorial (by omega))
    push_cast at hR; linarith
  have hm_cast : (m : ℝ) = (i : ℝ) + (j : ℝ) + 2 := by exact_mod_cast (by omega : m = i + j + 2)
  have hpow9_ij : (9 * Real.sqrt 2 / 10) ^ i * (9 * Real.sqrt 2 / 10) ^ j =
      (9 * Real.sqrt 2 / 10) ^ (m - 2) := by rw [← pow_add, hij]
  have hp_pow : p ^ ((i : ℝ) / 2 + 1) * p ^ ((j : ℝ) / 2 + 1) = p ^ ((m : ℝ) / 2 + 1) := by
    rw [← Real.rpow_add hp0, hm_cast]; congr 1; ring
  have htwo_pow : (2 : ℝ) ^ (-(i : ℝ) / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2) =
      2 * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos,
      show -(i : ℝ) / 2 + -(j : ℝ) / 2 = 1 + -(m : ℝ) / 2 by rw [hm_cast]; ring,
      Real.rpow_add two_pos, Real.rpow_one]
  have hkm1 : ((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 1) ^ i * ((k : ℝ) - 1) ^ j = ((k : ℝ) - 1) ^ m := by
    rw [← pow_add, ← pow_add, show 2 + i + j = m by omega]
  have hk_pow : (k : ℝ) ^ m * (k : ℝ) ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
      (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4) =
      (k : ℝ) ^ (-((i * j : ℕ) : ℝ) / 2) * (k : ℝ) ^ (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 4) := by
    rw [← Real.rpow_natCast (k : ℝ) m, ← Real.rpow_add hk0, ← Real.rpow_add hk0,
      ← Real.rpow_add hk0, hm_cast, Nat.cast_mul]; congr 1; ring
  rw [hU, Phi_def, Phi_def, Phi_def, cSeq_le_fourteen n k (by omega) (by omega),
    cSeq_le_fourteen n k (by omega) (by omega), cSeq_le_fourteen n k (by omega) hm14,
    nine_sqrt2_pow_sub_two (m := m) (by omega)]
  simp only [Nat.cast_one, one_mul, mul_one]
  calc _ = (if i = j then (1 / 2 : ℝ) else 1) * ((1 / 4 : ℝ) *
          ((9 * √2 / 10) ^ i * (9 * √2 / 10) ^ j)) *
          (p ^ ((i : ℝ) / 2 + 1) * p ^ ((j : ℝ) / 2 + 1)) *
          (↑(m.choose i) * ↑((m - i).choose 2) * ↑i.factorial * ↑j.factorial) *
          ((2 : ℝ) ^ (-(i : ℝ) / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2)) *
          ((↑k - 1) ^ 2 * (↑k - 1) ^ i * (↑k - 1) ^ j) *
          (↑k ^ m * ↑k ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
            ↑k ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4)) := by ring
    _ = _ := by rw [hpow9_ij, hp_pow, hfact_R, htwo_pow, hkm1, hk_pow]; ring

private lemma case2_sum_le {n k m : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hm14 : m ≤ 14) {p : ℝ} (hp0 : 0 < p) :
    ∑ q ∈ (admissibleQuadsFinset m m).filter
        (fun q ↦ q.2.2.2 = 2 ∧ q.2.1 + q.2.2.1 = m - 2 ∧ 1 ≤ q.2.2.1),
      (U_count m k Finset.univ m q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
        Phi n k p q.2.1 * Phi n k p q.2.2.1 ≤ (25 / 162 : ℝ) * Phi n k p m := by
  let S2 := (admissibleQuadsFinset m m).filter
    (fun q ↦ q.2.2.2 = 2 ∧ q.2.1 + q.2.2.1 = m - 2 ∧ 1 ≤ q.2.2.1)
  have hPhi_pos : 0 < Phi n k p m := Phi_pos hn hk hp0 m
  change ∑ q ∈ S2, _ ≤ _
  by_cases hm4 : m < 4
  · have hS2 : S2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨l, i, j, d⟩ hq ↦ by
      rw [Finset.mem_filter, mem_admissibleQuadsFinset, admissibleIndices_iff] at hq
      dsimp only at hq; omega
    rw [hS2, Finset.sum_empty]; positivity
  · have hm4' : 4 ≤ m := by omega
    have hterm : ∀ q ∈ S2, (U_count m k Finset.univ m q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
          Phi n k p q.2.1 * Phi n k p q.2.2.1 = (25 / 81 : ℝ) * Phi n k p m *
          ((if q.2.1 = q.2.2.1 then (1 / 2 : ℝ) else 1) *
            (k : ℝ) ^ (-((q.2.1 * q.2.2.1 : ℕ) : ℝ) / 2)) := by
      intro ⟨l, i, j, d⟩ hq
      rw [Finset.mem_filter, mem_admissibleQuadsFinset, admissibleIndices_iff] at hq
      dsimp only at hq ⊢; rcases hq with ⟨⟨_, hlm, hji, _, _, _⟩, rfl, hij, hj1⟩
      have hl : l = m := by have := hlm.trans (min_le_right _ _); omega
      subst hl; rw [case2_term_eq hk hm4' hm14 hj1 hji hij hp0]; ring
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    let g : ℕ → ℝ := fun j ↦ (if m - 2 - j = j then (1 / 2 : ℝ) else 1) *
      (k : ℝ) ^ (-(((m - 2 - j) * j : ℕ) : ℝ) / 2)
    have hmap : ∑ q ∈ S2, (if q.2.1 = q.2.2.1 then (1 / 2 : ℝ) else 1) *
        (k : ℝ) ^ (-((q.2.1 * q.2.2.1 : ℕ) : ℝ) / 2) ≤
        ∑ j ∈ Finset.Icc 1 ((m - 2) / 2), g j := by
      refine Finset.sum_le_sum_of_injOn (fun q ↦ q.2.2.1) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
      · intro ⟨l₁, i₁, j₁, d₁⟩ hq₁ ⟨l₂, i₂, j₂, d₂⟩ hq₂ hEq; dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_filter, mem_admissibleQuadsFinset,
          admissibleIndices_iff] at hq₁ hq₂; dsimp only at hq₁ hq₂
        rcases hq₁ with ⟨⟨_, hlm₁, _⟩, rfl, hij₁, _⟩; rcases hq₂ with ⟨⟨_, hlm₂, _⟩, rfl, hij₂, _⟩
        have := hlm₁.trans (min_le_right _ _); have := hlm₂.trans (min_le_right _ _)
        rw [show l₁ = l₂ by omega, show i₁ = i₂ by omega, hEq]
      · intro j hj; obtain ⟨⟨l, i, j', d⟩, hq, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_filter, mem_admissibleQuadsFinset, admissibleIndices_iff] at hq
        dsimp only at hq ⊢; rw [Finset.mem_Icc]; omega
      · intro ⟨l, i, j, d⟩ hq; rw [Finset.mem_filter] at hq; dsimp only at hq ⊢
        rw [show i = m - 2 - j by omega]
    have hcoeff_le : ∑ j ∈ Finset.Icc 1 ((m - 2) / 2), g j ≤ 1 / 2 := by
      by_cases hm4_eq : m = 4
      · subst hm4_eq; simp only [show (4 - 2) / 2 = 1 by norm_num, Finset.Icc_self,
          Finset.sum_singleton, g]; norm_num [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      · by_cases hm5_eq : m = 5
        · subst hm5_eq; simp only [show (5 - 2) / 2 = 1 by norm_num, Finset.Icc_self,
            Finset.sum_singleton, g]
          norm_num [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : (2 : ℕ) ≠ 1)]
          have hle := Real.rpow_le_rpow_of_nonpos zero_lt_two hk2 (by norm_num : (-1 : ℝ) ≤ 0)
          norm_num at hle; linarith
        · by_cases hm6_eq : m = 6
          · subst hm6_eq
            rw [show Finset.Icc 1 ((6 - 2) / 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
            dsimp only [g]
            norm_num [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : (3 : ℕ) ≠ 1),
              ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            have h1 : (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 / 8 := by
              have hsq : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = 1 / 8 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
              have h2_le : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 / 8 := by by_contra!; nlinarith
              exact (Real.rpow_le_rpow_of_nonpos zero_lt_two hk2 (by norm_num)).trans h2_le
            have h2 : ((k : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
              rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; nlinarith
            linarith
          · have hm7 : 7 ≤ m := by omega
            let w : ℕ → ℝ := fun j ↦
              if j = 1 then 1 / 4 else if j = 2 then 1 / 8 else if j = 3 then 1 / 16 else 1 / 256
            have hw_bound : ∀ j ∈ Finset.Icc 1 ((m - 2) / 2), g j ≤ w j := by
              intro j hj; rw [Finset.mem_Icc] at hj
              have hpow : ∀ b : ℕ, b ≤ (m - 2 - j) * j →
                  g j ≤ (2 : ℝ) ^ (-((b : ℕ) : ℝ) / 2) := fun b hreq ↦
                (mul_le_of_le_one_left (by positivity) (by split_ifs <;> norm_num)).trans <|
                  (Real.rpow_le_rpow_of_nonpos zero_lt_two hk2
                    (by linarith [Nat.cast_nonneg (α := ℝ) ((m - 2 - j) * j)])).trans
                    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                      linarith [show ((b : ℕ) : ℝ) ≤ (((m - 2 - j) * j : ℕ) : ℝ) by
                        exact_mod_cast hreq]))
              match j with
              | 0 => omega
              | 1 => exact (hpow 4 (by omega)).trans_eq (by norm_num [w])
              | 2 => exact (hpow 6 (by omega)).trans_eq (by norm_num [w])
              | 3 => exact (hpow 8 (by omega)).trans_eq (by norm_num [w])
              | n + 4 =>
                exact (hpow 16 (Nat.mul_le_mul (by omega : 4 ≤ m - 2 - (n + 4))
                  (by omega : 4 ≤ n + 4))).trans
                  (by dsimp only [w]; split_ifs <;> first | omega | norm_num)
            exact ((Finset.sum_le_sum hw_bound).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (b₂ := 6) (by omega)) fun _ _ _ ↦ by
                dsimp only [w]; split_ifs <;> norm_num)).trans (by
              rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]; simp [w]; norm_num)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hmap.trans hcoeff_le) (by positivity)).trans_eq (by ring)

private lemma choose_le_two_pow_fourteen {a b : ℕ} (ha : a ≤ 14) : Nat.choose a b ≤ 2 ^ 14 := by
  by_cases hba : b ≤ a
  · have h1 := Finset.single_le_sum (f := Nat.choose a) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : b < a + 1))
    rw [Nat.sum_range_choose] at h1; exact h1.trans (Nat.pow_le_pow_right (by norm_num) ha)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private lemma Phi_small_le {n k r : ℕ} (hk : 2 ≤ k) (hr : r ≤ 13) {p : ℝ} (hp0 : 0 < p) :
    Phi n k p r ≤ 15 * p ^ ((r : ℝ) / 2 + 1) * (Nat.factorial 13 : ℝ) *
      ((k : ℝ) - 1) ^ r * (k : ℝ) ^ (((r : ℝ) ^ 2 + 2 * (r : ℝ)) / 4) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc15 : cSeq n k r ≤ 15 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [cSeq_zero]; norm_num
    · rw [cSeq_le_fourteen n k hrpos (by omega)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_nine_sqrt2_div_ten (by omega))
        (by norm_num)).trans half_nine_sqrt2_pow14_le
  have htwo : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hfac : (r.factorial : ℝ) ≤ (Nat.factorial 13 : ℝ) := by exact_mod_cast Nat.factorial_le hr
  have h1 : cSeq n k r * p ^ ((r : ℝ) / 2 + 1) * (r.factorial : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / 2) ≤
      15 * p ^ ((r : ℝ) / 2 + 1) * (Nat.factorial 13 : ℝ) :=
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hc15 (by positivity)) hfac
      (by positivity) (by positivity)) htwo (by positivity) (by positivity)).trans_eq (mul_one _)
  rw [Phi_def]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) r))
    (Real.rpow_nonneg (by positivity) _)

private lemma case3_sum_le {n k m : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) (hm2 : 2 ≤ m)
    (hm14 : m ≤ 14) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hp : p ≤ pLower n k) :
    ∑ q ∈ (admissibleQuadsFinset m m).filter
        (fun q ↦ ¬ (q.2.2.2 = 2 ∧ q.2.1 + q.2.2.1 = m - 2)),
      (U_count m k Finset.univ m q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
        Phi n k p q.2.1 * Phi n k p q.2.2.1 ≤ (37 / 162 : ℝ) * Phi n k p m := by
  let S3 := (admissibleQuadsFinset m m).filter
    (fun q ↦ ¬ (q.2.2.2 = 2 ∧ q.2.1 + q.2.2.1 = m - 2))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_p : Real.sqrt p ≤ (1 / 100000 : ℝ) * (k : ℝ) ^ (-315 : ℝ) :=
    ((Real.sqrt_le_sqrt hp).trans_eq (sqrt_pLower_eq' (by omega) hk)).trans
      (mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 100000)
        (by exact_mod_cast hn)) (Real.rpow_le_rpow_of_exponent_le hk1
        (by linarith [Real.le_sqrt_of_sq_le (show (316 : ℝ) ^ 2 ≤ n by norm_cast; omega)] :
          -Real.sqrt n + 1 / 2 ≤ -315)) (by positivity) (by norm_num))
  have hPhi_m_lb : p ^ ((m : ℝ) / 2 + 1) ≤ 256 * Phi n k p m := by
    have hc_m : (1 / 2 : ℝ) ≤ cSeq n k m := by
      rw [cSeq_le_fourteen n k (by omega) hm14]
      linarith [one_le_pow₀ one_le_nine_sqrt2_div_ten (n := m)]
    have htwo_m : (1 / 128 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2) :=
      (by norm_num : (1 / 128 : ℝ) = (2 : ℝ) ^ (-7 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [show (m : ℝ) ≤ 14 by exact_mod_cast hm14]))
    have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hkm1 : (1 : ℝ) ≤ ((k : ℝ) - 1) ^ m := one_le_pow₀ (by linarith)
    have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 4) :=
      Real.one_le_rpow hk1 (by positivity)
    have h1 : (1 / 256 : ℝ) * p ^ ((m : ℝ) / 2 + 1) ≤ Phi n k p m := by
      rw [Phi_def, show (1 / 256 : ℝ) * p ^ ((m : ℝ) / 2 + 1) =
        (1 / 2 : ℝ) * p ^ ((m : ℝ) / 2 + 1) * 1 * (1 / 128) * 1 * 1 by ring]; gcongr
    linarith
  have hPhi_m_nn : 0 ≤ Phi n k p m := (Phi_pos (by omega) hk hp0 m).le
  have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hC_nn : (0 : ℝ) ≤ (2 : ℝ) ^ 42 * 225 * (Nat.factorial 13 : ℝ) ^ 2 := by positivity
  have hterm_le : ∀ q ∈ S3,
      (U_count m k Finset.univ m q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
        Phi n k p q.2.1 * Phi n k p q.2.2.1 ≤
      (2 ^ 42 * 225 * (Nat.factorial 13 : ℝ) ^ 2 * 256 / 100000 : ℝ) *
        (2 : ℝ) ^ (-189 : ℝ) * Phi n k p m := by
    intro ⟨l, i, j, d⟩ hq
    rw [Finset.mem_filter, mem_admissibleQuadsFinset, admissibleIndices_iff] at hq
    dsimp only at hq ⊢; rcases hq with ⟨⟨htl, hlm, hji, hit, hid, hd⟩, hnot⟩
    have hl_eq : l = m := by have := hlm.trans (min_le_right _ _); omega
    rw [hl_eq] at htl hlm hid ⊢
    have hd2 : d ≤ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega
    have hspan : m ≤ i + j + d := hlm.trans (min_le_left _ _)
    have hij_ge : m - 1 ≤ i + j := by by_contra hlt; exact hnot ⟨by omega, by omega⟩
    have hU_eq := lem_U_count (n := m) (k := k) (m := m) (t := m) (l := m) (i := i) (j := j)
      (d := d) hk (isProjection_univ m (by omega)) (projDim_univ hk)
    rw [ite_eq_left_iff.mpr fun h ↦ (h (admissibleIndices_iff.mpr
      ⟨htl, hlm, hji, hit, hid, hd⟩)).elim, mul_one, Nat.choose_self, Nat.cast_one,
      one_mul] at hU_eq
    have hU_le : (U_count m k Finset.univ m m i j d : ℝ) ≤
        (2 : ℝ) ^ 42 * (k : ℝ) ^ (m + m - i - j - d) * ((k : ℝ) - 1) ^ d := by
      have hbin : (Nat.choose m i : ℝ) * (Nat.choose (m - i) d : ℝ) *
          (Nat.choose i (i + j + d - m) : ℝ) ≤ (2 : ℝ) ^ 42 := by
        exact_mod_cast ((Nat.mul_le_mul (Nat.mul_le_mul (choose_le_two_pow_fourteen hm14)
          (choose_le_two_pow_fourteen (by omega)))
          (choose_le_two_pow_fourteen (by omega))).trans_eq
          (by norm_num : 2 ^ 14 * 2 ^ 14 * 2 ^ 14 = 2 ^ 42))
      rw [hU_eq]
      exact (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbin (by positivity))
          (by positivity))
    have hp_prod : p ^ ((i : ℝ) / 2 + 1) * p ^ ((j : ℝ) / 2 + 1) ≤
        256 * Phi n k p m * ((1 / 100000 : ℝ) * (k : ℝ) ^ (-315 : ℝ)) := by
      have hp_ij : p ^ ((i : ℝ) / 2 + 1) * p ^ ((j : ℝ) / 2 + 1) ≤
          p ^ ((m : ℝ) / 2 + 1) * Real.sqrt p := by
        rw [← Real.rpow_add hp0, Real.sqrt_eq_rpow, ← Real.rpow_add hp0]
        exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1
          (by linarith [show (m : ℝ) ≤ i + j + 1 by exact_mod_cast (by omega : m ≤ i + j + 1)])
      exact hp_ij.trans (mul_le_mul hPhi_m_lb hsqrt_p (Real.sqrt_nonneg p)
        (mul_nonneg (by norm_num) hPhi_m_nn))
    have hk_main : (k : ℝ) ^ (m + m - i - j - d) *
        (((k : ℝ) - 1) ^ d * ((k : ℝ) - 1) ^ i * ((k : ℝ) - 1) ^ j) ≤ (k : ℝ) ^ 28 := by
      have hkm1 : ((k : ℝ) - 1) ^ (d + i + j) ≤ (k : ℝ) ^ (d + i + j) :=
        pow_le_pow_left₀ hkm1_nn (by linarith) _
      rw [← pow_add, ← pow_add]
      refine (mul_le_mul_of_nonneg_left hkm1 (pow_nonneg hk0.le _)).trans ?_
      rw [← pow_add, show (m + m - i - j - d) + (d + i + j) = 2 * m by omega]
      exact pow_le_pow_right₀ hk1 (by omega)
    have hk_quad : (k : ℝ) ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
        (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4) ≤ (k : ℝ) ^ (98 : ℝ) := by
      rw [← Real.rpow_add hk0]; refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
      nlinarith [show (i : ℝ) ≤ 13 by exact_mod_cast (by omega : i ≤ 13),
        show (j : ℝ) ≤ 13 by exact_mod_cast (by omega : j ≤ 13),
        Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
    have hk_all : (k : ℝ) ^ 28 * (k : ℝ) ^ (98 : ℝ) * (k : ℝ) ^ (-315 : ℝ) ≤
        (2 : ℝ) ^ (-189 : ℝ) := by
      rw [← Real.rpow_natCast (k : ℝ) 28, ← Real.rpow_add hk0, ← Real.rpow_add hk0,
        show ((28 : ℕ) : ℝ) + (98 : ℝ) + (-315 : ℝ) = -189 by norm_num]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_two hk2 (by norm_num)
    have hk_sub_nn : 0 ≤ ((k : ℝ) - 1) ^ d * ((k : ℝ) - 1) ^ i * ((k : ℝ) - 1) ^ j :=
      mul_nonneg (mul_nonneg (pow_nonneg hkm1_nn _) (pow_nonneg hkm1_nn _)) (pow_nonneg hkm1_nn _)
    calc _ ≤ _ := mul_le_mul (mul_le_mul hU_le (Phi_small_le hk (by omega) hp0)
            (Phi_pos (by omega) hk hp0 i).le (by positivity))
            (Phi_small_le hk (by omega) hp0) (Phi_pos (by omega) hk hp0 j).le (by positivity)
      _ = ((2 : ℝ) ^ 42 * 225 * ↑(13 : ℕ).factorial ^ 2) *
            (p ^ ((i : ℝ) / 2 + 1) * p ^ ((j : ℝ) / 2 + 1)) *
            (↑k ^ (m + m - i - j - d) * ((↑k - 1) ^ d * (↑k - 1) ^ i * (↑k - 1) ^ j)) *
            (↑k ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
              ↑k ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4)) := by ring
      _ ≤ (2 ^ 42 * 225 * ↑(13 : ℕ).factorial ^ 2 * 256 / 100000) *
            (↑k ^ 28 * ↑k ^ (98 : ℝ) * ↑k ^ (-315 : ℝ)) * Phi n k p m :=
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp_prod hC_nn) hk_main
            (mul_nonneg (pow_nonneg hk0.le _) hk_sub_nn) (by positivity)) hk_quad (by positivity)
            (mul_nonneg (mul_nonneg hC_nn (mul_nonneg (mul_nonneg (by norm_num) hPhi_m_nn)
              (by positivity))) (pow_nonneg hk0.le _))).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_all (by positivity))
            hPhi_m_nn
  have hS3_card : S3.card ≤ 588 := by
    have hcard := Finset.card_le_card (show S3 ⊆ Finset.Icc m m ×ˢ Finset.range m ×ˢ
        Finset.range m ×ˢ ({0, 1, 2} : Finset ℕ) from (Finset.filter_subset _ _).trans
      (by rw [admissibleQuadsFinset_def]; exact Finset.filter_subset _ _))
    simp only [Finset.card_product, Finset.Icc_self, Finset.card_singleton, Finset.card_range,
      one_mul, show ({0, 1, 2} : Finset ℕ).card = 3 by decide] at hcard; nlinarith
  have hnum : (588 : ℝ) * (2 ^ 42 * 225 * (Nat.factorial 13 : ℝ) ^ 2 * 256 / 100000) *
      (2 : ℝ) ^ (-189 : ℝ) ≤ 37 / 162 := by
    rw [show (-189 : ℝ) = -((189 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]; norm_num [Nat.factorial]
  refine ((Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    ((mul_le_mul_of_nonneg_right (show (S3.card : ℝ) ≤ 588 by exact_mod_cast hS3_card)
      (mul_nonneg (by positivity) hPhi_m_nn)).trans ?_)
  rw [← mul_assoc (588 : ℝ), ← mul_assoc (588 : ℝ)]
  exact mul_le_mul_of_nonneg_right hnum hPhi_m_nn

/-- **Small-dimension upper bound (`\label{lem:probintspanupperbound}`, `0 ≤ m ≤ 14`)**:
for `100000 ≤ n`, `2 ≤ k`, `0 < p ≤ pLower n k`, and `m ≤ 14`,
`phiProb k p m ≤ Phi n k (p : ℝ) m`. -/
theorem lem_probintspanupperbound_small {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) ≤ pLower n k)
    {m : ℕ} (hm : m ≤ 14) :
    phiProb k p m ≤ Phi n k (p : ℝ) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [phiProb_zero_eq, Phi_zero]
    · rcases eq_or_ne m 1 with rfl | hm1
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hsqrt_p : Real.sqrt (p : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) ≤ 9 / 10 := by
          have h1 := (Real.sqrt_le_sqrt hp).trans_eq (sqrt_pLower_eq' (by omega) hk)
          have hk_le1 : (k : ℝ) ^ (-Real.sqrt n + 1 / 2) * (k : ℝ) ^ (1 / 4 : ℝ) ≤ 1 := by
            rw [← Real.rpow_add hk0]; exact Real.rpow_le_one_of_one_le_of_nonpos hk1
              (by linarith [Real.le_sqrt_of_sq_le (show (316 : ℝ) ^ 2 ≤ n by norm_cast; omega)])
          exact ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (mul_assoc _ _ _)).trans
            ((mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 100000)
              (by exact_mod_cast hn)) hk_le1 (by positivity) (by norm_num)).trans (by norm_num))
        have hPhi1 : Phi n k (p : ℝ) 1 =
            (9 / 20 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Phi_def, cSeq_le_fourteen n k le_rfl (by omega), pow_one, Nat.factorial_one,
            Nat.cast_one, pow_one, mul_one, show ((1 : ℝ) / 2 + 1) = 3 / 2 by norm_num,
            show (((1 : ℝ) ^ 2 + 2 * 1) / 4) = 3 / 4 by norm_num]
          have hsq2 : Real.sqrt 2 * (2 : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
            rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
              ← Real.sqrt_eq_rpow, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne']
          linear_combination ((9 / 20 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) - 1) *
            (k : ℝ) ^ (3 / 4 : ℝ)) * hsq2
        calc phiProb k p 1
            ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * (p : ℝ) ^ 2 := phiProb_one_le hk p
          _ = (1 / 2) * (Real.sqrt (p : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ)) *
                ((p : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) ^ (3 / 4 : ℝ)) := by
              rw [show (p : ℝ) ^ 2 = (p : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (p : ℝ) by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0]; norm_num]
              nth_rw 1 [show (k : ℝ) = (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) by
                rw [← Real.rpow_add hk0]; norm_num]; ring
          _ ≤ Phi n k (p : ℝ) 1 := by
              rw [hPhi1]
              exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_p (by norm_num))
                (by positivity)).trans_eq (by ring)
      · have hm2 : 2 ≤ m := by omega
        let f : ℕ × ℕ × ℕ × ℕ → ℝ := fun q ↦
          (U_count m k Finset.univ m q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
            Phi n k (p : ℝ) q.2.1 * Phi n k (p : ℝ) q.2.2.1
        have hstep1 : ∑ q ∈ admissibleQuadsFinset m m,
            (U_count m k Finset.univ m q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
              phiProb k p q.2.1 * phiProb k p q.2.2.1 ≤ ∑ q ∈ admissibleQuadsFinset m m, f q :=
          Finset.sum_le_sum fun q hq ↦ by
            rw [mem_admissibleQuadsFinset, admissibleIndices_iff] at hq
            rcases hq with ⟨_, _, hji, hit, _, _⟩
            exact mul_le_mul (mul_le_mul_of_nonneg_left (ih q.2.1 hit (by omega))
              (Nat.cast_nonneg _)) (ih q.2.2.1 (hji.trans_lt hit) (by omega))
              (phiProb_nonneg k p q.2.2.1)
              (mul_nonneg (Nat.cast_nonneg _) (Phi_pos (by omega) hk hp0 q.2.1).le)
        let P : ℕ × ℕ × ℕ × ℕ → Prop := fun q ↦ q.2.2.2 = 2 ∧ q.2.1 + q.2.2.1 = m - 2
        have hS1_le : ∑ q ∈ ((admissibleQuadsFinset m m).filter P).filter (fun q ↦ q.2.2.1 = 0),
            f q ≤ (50 / 81 : ℝ) * Phi n k (p : ℝ) m := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (t := {(m, m - 2, 0, 2)})
            (fun ⟨l, i, j, d⟩ hq ↦ by
              simp only [Finset.mem_filter, mem_admissibleQuadsFinset, admissibleIndices_iff,
                Finset.mem_singleton, P] at hq ⊢
              rcases hq with ⟨⟨⟨_, hlm, _⟩, rfl, hij⟩, hj0⟩
              have hl_eq : l = m := by have := hlm.trans (min_le_right _ _); omega
              rw [hl_eq, show i = m - 2 by omega, hj0]) fun _ _ _ ↦
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Phi_pos (by omega) hk hp0 _).le)
                (Phi_pos (by omega) hk hp0 _).le).trans
            ((Finset.sum_singleton f _).trans (case1_term_eq hk hm2 hm hp0)).le
        have hS2_eq : ((admissibleQuadsFinset m m).filter P).filter (fun q ↦ ¬ q.2.2.1 = 0) =
            (admissibleQuadsFinset m m).filter
              (fun q ↦ q.2.2.2 = 2 ∧ q.2.1 + q.2.2.1 = m - 2 ∧ 1 ≤ q.2.2.1) := by
          ext q; simp only [Finset.mem_filter, P]; exact ⟨fun ⟨⟨h, h2, hs⟩, h0⟩ ↦
            ⟨h, h2, hs, by omega⟩, fun ⟨h, h2, hs, h1⟩ ↦ ⟨⟨h, h2, hs⟩, by omega⟩⟩
        have htot : ∑ q ∈ admissibleQuadsFinset m m, f q ≤ Phi n k (p : ℝ) m := by
          rw [← Finset.sum_filter_add_sum_filter_not (admissibleQuadsFinset m m) P f,
            ← Finset.sum_filter_add_sum_filter_not
              ((admissibleQuadsFinset m m).filter P) (fun q ↦ q.2.2.1 = 0) f]
          linarith [hS2_eq ▸ case2_sum_le (n := n) (by omega) hk hm hp0,
            case3_sum_le hn hk hm2 hm hp0 (p.2.2) hp]
        exact (lem_perc_unionbound_reformulation_proj hk p (isProjection_univ m (by omega))
          (projDim_univ hk) (t := m) (by omega) le_rfl).trans (hstep1.trans htot)

end SmallDimensionBound

end Papers.arxiv_2406_13341
