module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14398.SufficientGap

/-!
# Sprinkling Bridge and Constants (Diskin–Geisler, Section 3)

Single-partition sprinkling machinery (`main.tex`, lines 228–247)
for Sahar Diskin and Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually arrive
together* (`arXiv:2409.14398`):

1. **Star open-edge constant and explicit $C(c, k)$**: `starOpenConst`, `sufficientC`, and the
   elementary binomial lower bound `bondMeasure_real_card_open_ge_starOpenConst` showing that a
   vertex with at least $d / 3$ incident edges into a target set retains at least $k$ open edges
   at density $1 / d$ with probability at least `starOpenConst k`.
2. **Finite-product slice bound**: `prod_measureReal_inter_le_of_slice`, bounding a product event
   by a uniform bound over good first-coordinate slices.
3. **Single-partition sprinkling merge (`main.tex` l.233–247)**: `crossEdges` and
   `bondMeasure_real_no_highDeg_bridge_le`, combining `bondMeasure_real_exists_matching_ge` on
   $E_G(A', B')$ with `splitSetMeasurableEquiv` and disjoint-star independence across the matching
   edges to produce a bridge entirely within the high-degree core.
4. **Concrete non-vacuity witness**: `exists_nontrivial_sprinkling_witness`.

## Main declarations

- `Papers.arxiv_2409_14398.starOpenConst`, `Papers.arxiv_2409_14398.starOpenConst_def`,
  `Papers.arxiv_2409_14398.starOpenConst_pos`, `Papers.arxiv_2409_14398.starOpenConst_le_one`,
  `Papers.arxiv_2409_14398.sufficientC`, `Papers.arxiv_2409_14398.sufficientC_def`,
  `Papers.arxiv_2409_14398.sufficientC_pos`.
- `Papers.arxiv_2409_14398.bondMeasure_real_card_open_ge_starOpenConst`,
  `Papers.arxiv_2409_14398.prod_measureReal_inter_le_of_slice`,
  `Papers.arxiv_2409_14398.crossEdges`, `Papers.arxiv_2409_14398.crossEdges_def`,
  `Papers.arxiv_2409_14398.mem_crossEdges`,
  `Papers.arxiv_2409_14398.bondMeasure_real_no_highDeg_bridge_le`,
  `Papers.arxiv_2409_14398.exists_nontrivial_sprinkling_witness`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `l.233–247` (matching $M_1$ between $A'$ and $B'$ and disjoint high-degree star attachments
    into $A$ and $B$): `bondMeasure_real_no_highDeg_bridge_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph MeasureTheory ProbabilityTheory ProbabilityTheory.RandomGraphProcess Filter
open scoped Finset Topology ENNReal

private theorem iIndepSet_of_measurableSet_blockSigma
    {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Z : ∀ i, Ω → β i}
    (hZ : iIndepFun Z μ) (hZm : ∀ i, Measurable (Z i))
    {B : κ → Set ι} (hB : Pairwise fun u v ↦ Disjoint (B u) (B v))
    {E : κ → Set Ω} (hE : ∀ v, MeasurableSet[TauCeti.Probability.blockSigma Z (B v)] (E v)) :
    iIndepSet E μ := by
  have hE_meas : ∀ v, MeasurableSet (E v) := fun v ↦
    TauCeti.Probability.blockSigma_le (B v) (fun i _ ↦ hZm i) _ (hE v)
  rw [iIndepSet_iff_meas_biInter hE_meas]
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (B a) (⋃ v ∈ t, B v) :=
      Set.disjoint_iUnion₂_right.mpr fun v hv ↦ hB (fun h ↦ ha (h ▸ hv))
    have ht_meas :
        MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ v ∈ t, B v)] (⋂ v ∈ t, E v) :=
      MeasurableSet.biInter t.countable_toSet fun v hv ↦
        TauCeti.Probability.blockSigma_mono
          (Set.subset_iUnion₂_of_subset v hv Set.Subset.rfl) _ (hE v)
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZm hdisj
    rw [(Indep_iff _ _ _).mp hind (E a) (⋂ v ∈ t, E v) (hE a) ht_meas, ih]

/-! ### 1. Constants, Star Binomial Lower Bound, and Finite Product Fubini -/

section ConstantsAndStars

/-- Explicit positive constant `exp(-2) / (6^k * k!)` lower-bounding the probability that a
vertex with at least `d / 3` incident edges receives at least `k` open edges at density `1 / d`. -/
noncomputable def starOpenConst (k : ℕ) : ℝ :=
  Real.exp (-2) / ((6 : ℝ) ^ k * (k.factorial : ℝ))

/-- Definitional expansion of `starOpenConst`. -/
theorem starOpenConst_def (k : ℕ) :
    starOpenConst k = Real.exp (-2) / ((6 : ℝ) ^ k * (k.factorial : ℝ)) := rfl

/-- Positivity of `starOpenConst k`. -/
theorem starOpenConst_pos (k : ℕ) : 0 < starOpenConst k := by
  rw [starOpenConst_def]
  exact div_pos (Real.exp_pos _) (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)))

/-- Upper bound `starOpenConst k ≤ 1`. -/
theorem starOpenConst_le_one (k : ℕ) : starOpenConst k ≤ 1 := by
  have hden : (0 : ℝ) < (6 : ℝ) ^ k * (k.factorial : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [starOpenConst_def, div_le_one hden]
  have hexp : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h1 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  nlinarith

/-- Explicit positive constant `48 * (k + 3) / (starOpenConst k ^ 2 * c)` governing the local
expansion scale `C(c, k) * d * log n`. -/
noncomputable def sufficientC (c : ℝ) (k : ℕ) : ℝ :=
  48 * ((k : ℝ) + 3) / ((starOpenConst k) ^ 2 * c)

/-- Definitional expansion of `sufficientC`. -/
theorem sufficientC_def (c : ℝ) (k : ℕ) :
    sufficientC c k = 48 * ((k : ℝ) + 3) / ((starOpenConst k) ^ 2 * c) := rfl

/-- Positivity of `sufficientC c k` whenever `0 < c`. -/
theorem sufficientC_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < sufficientC c k := by
  rw [sufficientC_def]
  exact div_pos (by positivity) (mul_pos (pow_pos (starOpenConst_pos k) 2) hc)

private lemma pow_sub_le_descFactorial (m k : ℕ) : (m - k) ^ k ≤ m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    refine Nat.mul_le_mul (by omega : m - (k + 1) ≤ m - k) ?_
    exact (Nat.pow_le_pow_left (by omega : m - (k + 1) ≤ m - k) k).trans ih

private lemma exp_neg_two_le_one_sub_inv_pow {d : ℕ} (hd : 2 ≤ d) :
    Real.exp (-2) ≤ (1 - 1 / (d : ℝ)) ^ d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1d : 0 < 1 - 1 / (d : ℝ) := by rw [sub_pos, div_lt_one hd0]; exact_mod_cast hd
  have hprod : 1 ≤ (1 + 2 / (d : ℝ)) * (1 - 1 / (d : ℝ)) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    field_simp [hd0.ne']; nlinarith
  have hstep : Real.exp (-(2 / (d : ℝ))) ≤ 1 - 1 / (d : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (hprod.trans (mul_le_mul_of_nonneg_right
        (add_comm (2 / (d : ℝ)) 1 ▸ Real.add_one_le_exp (2 / (d : ℝ))) h1d.le))
      (Real.exp_pos (-(2 / (d : ℝ)))).le
    rwa [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
  simpa [← Real.exp_nat_mul,
      show (d : ℝ) * -(2 / (d : ℝ)) = -2 by field_simp [hd0.ne']] using
    pow_le_pow_left₀ (Real.exp_pos _).le hstep d

/-- Lower bound on the probability that a finite edge set `F ⊆ G.edgeSet` of size in `[d / 3, d]`
contains at least `k` open edges under bond percolation at density `1 / d`. -/
theorem bondMeasure_real_card_open_ge_starOpenConst {V : Type*} (G : SimpleGraph V)
    {d k : ℕ} (hd2 : 2 ≤ d) (h6k : 6 * k ≤ d) {p₂ : unitInterval}
    (hp₂ : (p₂ : ℝ) = 1 / (d : ℝ)) {F : Finset G.edgeSet}
    (hFd3 : (d : ℝ) / 3 ≤ (#F : ℝ)) (hFd : #F ≤ d) :
    starOpenConst k ≤ (G.bondMeasure p₂).real {ω | k ≤ #(F.filter fun e ↦ ω e = true)} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have huniv : {ω : G.edgeSet → Bool | 0 ≤ #(F.filter fun e ↦ ω e = true)} = Set.univ := by
      ext ω; simp
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    exact starOpenConst_le_one 0
  · set m := #F
    have h2k : 2 * k ≤ m := by
      have hm_r : (2 * k : ℝ) ≤ (m : ℝ) := by
        have h6kr : 6 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast h6k
        linarith
      exact_mod_cast hm_r
    have hsub : {ω : G.edgeSet → Bool | #(F.filter fun e ↦ ω e = true) = k} ⊆
        {ω | k ≤ #(F.filter fun e ↦ ω e = true)} := fun _ h ↦ h.ge
    have hdiff : {ω : G.edgeSet → Bool | #(F.filter fun e ↦ ω e = true) = k} =
        {ω | #(F.filter fun e ↦ ω e = true) ≤ k} \
          {ω | #(F.filter fun e ↦ ω e = true) ≤ k - 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]; omega
    have hle_sub : {ω : G.edgeSet → Bool | #(F.filter fun e ↦ ω e = true) ≤ k - 1} ⊆
        {ω | #(F.filter fun e ↦ ω e = true) ≤ k} := fun _ h ↦ h.trans (Nat.sub_le k 1)
    have hmeas_lt : MeasurableSet
        {ω : G.edgeSet → Bool | #(F.filter fun e ↦ ω e = true) ≤ k - 1} :=
      TauCeti.Probability.blockSigma_le (F : Set G.edgeSet) (fun e _ ↦ measurable_pi_apply e) _
        (measurableSet_blockSigma_card_open_le G F (k - 1))
    have heq_prob : (G.bondMeasure p₂).real
          {ω | #(F.filter fun e ↦ ω e = true) = k} =
        (m.choose k : ℝ) * (p₂ : ℝ) ^ k * (1 - (p₂ : ℝ)) ^ (m - k) := by
      rw [hdiff, measureReal_sdiff (μ := G.bondMeasure p₂) hle_sub hmeas_lt
          (measure_ne_top _ _),
        bondMeasure_real_card_open_le, bondMeasure_real_card_open_le,
        show k - 1 + 1 = k by omega, Finset.sum_range_succ, add_sub_cancel_left]
    have hchoose : ((d : ℝ) / 6) ^ k / (k.factorial : ℝ) ≤ (m.choose k : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
      have hdesc : ((m - k : ℕ) : ℝ) ^ k ≤ (m.choose k : ℝ) * (k.factorial : ℝ) := by
        have hnat := (pow_sub_le_descFactorial m k).trans_eq
          (Nat.descFactorial_eq_factorial_mul_choose m k)
        exact_mod_cast (by simpa [mul_comm] using hnat : (m - k) ^ k ≤ m.choose k * k.factorial)
      have hmk : (d : ℝ) / 6 ≤ ((m - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ m)]
        have h6kr : 6 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast h6k
        linarith
      exact (pow_le_pow_left₀ (by positivity) hmk k).trans hdesc
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have h1p_pow : Real.exp (-2) ≤ (1 - (p₂ : ℝ)) ^ (m - k) := by
      rw [hp₂]
      refine (exp_neg_two_le_one_sub_inv_pow hd2).trans ?_
      have h1d_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
        rw [sub_nonneg, div_le_one hd0]; exact_mod_cast (by omega : 1 ≤ d)
      exact pow_le_pow_of_le_one h1d_nn (sub_le_self 1 (by positivity)) (by omega : m - k ≤ d)
    have hprod_ge : starOpenConst k ≤
        (m.choose k : ℝ) * (p₂ : ℝ) ^ k * (1 - (p₂ : ℝ)) ^ (m - k) := by
      rw [starOpenConst_def]
      calc Real.exp (-2) / ((6 : ℝ) ^ k * (k.factorial : ℝ))
          = (((d : ℝ) / 6) ^ k / (k.factorial : ℝ)) * (1 / (d : ℝ)) ^ k * Real.exp (-2) := by
            rw [div_pow, div_pow, one_pow]; field_simp [hd0.ne', (Nat.factorial_pos k).ne']
        _ ≤ (m.choose k : ℝ) * (p₂ : ℝ) ^ k * (1 - (p₂ : ℝ)) ^ (m - k) := by
            rw [← hp₂]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hchoose (pow_nonneg p₂.2.1 k))
              h1p_pow (Real.exp_pos _).le
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p₂.2.1 k))
    exact hprod_ge.trans (heq_prob ▸ measureReal_mono hsub (measure_ne_top _ _))

/-- Product-measure slice bound on countable probability spaces: if every `x ∈ G₁` has
`μ₂.real {y | (x, y) ∈ Bad} ≤ b`, then `(μ₁.prod μ₂).real ({z | z.1 ∈ G₁} ∩ Bad) ≤ b`. -/
theorem prod_measureReal_inter_le_of_slice {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [Countable β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {μ₁ : Measure α} {μ₂ : Measure β}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {G₁ : Set α} {Bad : Set (α × β)} {b : ℝ} (hb : 0 ≤ b)
    (hslice : ∀ x ∈ G₁, μ₂.real {y | (x, y) ∈ Bad} ≤ b) :
    (μ₁.prod μ₂).real ({z : α × β | z.1 ∈ G₁} ∩ Bad) ≤ b := by
  have hmeas : MeasurableSet ({z : α × β | z.1 ∈ G₁} ∩ Bad) :=
    (Set.to_countable _).measurableSet
  rw [measureReal_def, Measure.prod_apply hmeas]
  have hle :
      ∫⁻ x, μ₂ (Prod.mk x ⁻¹' ({z : α × β | z.1 ∈ G₁} ∩ Bad)) ∂μ₁ ≤ ENNReal.ofReal b := by
    calc ∫⁻ x, μ₂ (Prod.mk x ⁻¹' ({z : α × β | z.1 ∈ G₁} ∩ Bad)) ∂μ₁
        ≤ ∫⁻ _x, ENNReal.ofReal b ∂μ₁ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ G₁
          · have hpre :
                Prod.mk x ⁻¹' ({z : α × β | z.1 ∈ G₁} ∩ Bad) = {y | (x, y) ∈ Bad} := by
              ext y; simp [hx]
            rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
            exact ENNReal.ofReal_le_ofReal (hslice x hx)
          · have hpre : Prod.mk x ⁻¹' ({z : α × β | z.1 ∈ G₁} ∩ Bad) = ∅ := by
              ext y; simp [hx]
            rw [hpre, measure_empty]; exact bot_le
      _ = ENNReal.ofReal b := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hb)

end ConstantsAndStars

/-! ### 2. Single-Partition Sprinkling Bridge (`main.tex` l.233–247) -/

section SprinklingBridge

/-- Finset of edges of `G` with one endpoint in `A'` and one endpoint in `B'`. -/
noncomputable def crossEdges {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (A' B' : Finset V) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e : G.edgeSet ↦
    ∃ a ∈ A', ∃ b ∈ B', (e : Sym2 V) = s(a, b)

/-- Definitional expansion of `crossEdges`. -/
theorem crossEdges_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (A' B' : Finset V) :
    crossEdges G A' B' = @Finset.filter G.edgeSet
      (fun e : G.edgeSet ↦ ∃ a ∈ A', ∃ b ∈ B', (e : Sym2 V) = s(a, b))
      (Classical.decPred _) Finset.univ := by
  classical ext e; simp [crossEdges]

/-- Membership characterization for `crossEdges`. -/
theorem mem_crossEdges {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (A' B' : Finset V) (e : G.edgeSet) :
    e ∈ crossEdges G A' B' ↔ ∃ a ∈ A', ∃ b ∈ B', (e : Sym2 V) = s(a, b) := by
  classical simp [crossEdges]

private lemma card_starEdges_eq_degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [G.LocallyFinite] (u : V) (S : Finset V) (hu : u ∉ S) :
    #((incEdges G u).filter fun e : G.edgeSet ↦ ∃ w ∈ S, (e : Sym2 V) = s(u, w)) =
      degIn G u (S : Set V) := by
  rw [degIn_def]
  have hfin : (G.neighborSet u ∩ (S : Set V)).Finite := Set.toFinite _
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun e he ↦ Classical.choose (Finset.mem_filter.mp he).2)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun w hw ↦ ?_)
  · have hspec := Classical.choose_spec (Finset.mem_filter.mp he).2
    refine hfin.mem_toFinset.mpr ⟨G.mem_edgeSet.mp (hspec.2 ▸ e.2), hspec.1⟩
  · have h1 := (Classical.choose_spec (Finset.mem_filter.mp he₁).2).2
    have h2 := (Classical.choose_spec (Finset.mem_filter.mp he₂).2).2
    exact Subtype.ext (h1.trans (by rw [heq, ← h2]))
  · obtain ⟨huw, hwS⟩ := hfin.mem_toFinset.mp hw
    refine ⟨⟨s(u, w), G.mem_edgeSet.mpr huw⟩, Finset.mem_filter.mpr
      ⟨(mem_incEdges G u _).mpr (Sym2.mem_mk_left u w), w, hwS, rfl⟩, ?_⟩
    have hspec := Classical.choose_spec
      (⟨w, hwS, rfl⟩ : ∃ x ∈ S, (s(u, w) : Sym2 V) = s(u, x))
    rcases Sym2.eq_iff.mp hspec.2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h.symm
    · exact absurd (h ▸ hspec.1) hu

/-- **Single-partition high-degree sprinkling merge**: given disjoint extensions `A ⊆ A'`,
`B ⊆ B'` with `deg_G(a, A) ≥ d / 3` on `A' \ A`, `deg_G(b, B) ≥ d / 3` on `B' \ B`, and
`#(crossEdges G A' B') ≥ c_half * #A`, under bond percolation at density `1 / d` the probability
that there is no open edge `s(a, b)` between `A'` and `B'` whose endpoints each either lie in
`A`/`B` or receive at least `k` open edges into `A`/`B` is at most
`2 * exp(-(starOpenConst k ^ 2 * c_half / 24) * #A / d)`. -/
theorem bondMeasure_real_no_highDeg_bridge_le {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [G.LocallyFinite] {d k : ℕ} (hd2 : 2 ≤ d) (h6k : 6 * k ≤ d)
    (hreg : G.IsRegularOfDegree d) {p₂ : unitInterval} (hp₂ : (p₂ : ℝ) = 1 / (d : ℝ))
    {A B A' B' : Finset V} (hAA' : A ⊆ A') (hBB' : B ⊆ B') (hdisj : Disjoint A' B')
    (hdegA : ∀ a ∈ A', a ∉ A → (d : ℝ) / 3 ≤ (degIn G a (A : Set V) : ℝ))
    (hdegB : ∀ b ∈ B', b ∉ B → (d : ℝ) / 3 ≤ (degIn G b (B : Set V) : ℝ))
    {c_half : ℝ} (hc_half : 0 < c_half)
    (hcross : c_half * (#A : ℝ) ≤ (#(crossEdges G A' B') : ℝ)) :
    (G.bondMeasure p₂).real
        {ω | ¬ ∃ (a b : V), a ∈ A' ∧ b ∈ B' ∧ (G.bondOpenGraph ω).Adj a b ∧
          (a ∈ A ∨ k ≤ ((G.bondOpenGraph ω).neighborSet a ∩ (A : Set V)).ncard) ∧
          (b ∈ B ∨ k ≤ ((G.bondOpenGraph ω).neighborSet b ∩ (B : Set V)).ncard)} ≤
      2 * Real.exp (-((starOpenConst k) ^ 2 * c_half / 24 * (#A : ℝ) / (d : ℝ))) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  set E₁ : Finset G.edgeSet := crossEdges G A' B'
  set S₁ : Set G.edgeSet := (E₁ : Set G.edgeSet)
  set F₁ : Finset (Sym2 V) := E₁.image Subtype.val
  have hF₁_sub : F₁ ⊆ G.edgeFinset := fun s hs ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs; exact G.mem_edgeFinset.mpr e.2
  have hF₁_card : #F₁ = #E₁ := Finset.card_image_of_injective E₁ Subtype.val_injective
  have hp₂_proj : p₂ = Set.projIcc 0 1 zero_le_one (1 / (d : ℝ)) := by
    ext; rw [hp₂, Set.coe_projIcc]
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    exact (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one hd0).mpr (by exact_mod_cast (by omega : 1 ≤ d))⟩)).symm
  let Bad : Set (G.edgeSet → Bool) :=
    {ω | ¬ ∃ (a b : V), a ∈ A' ∧ b ∈ B' ∧ (G.bondOpenGraph ω).Adj a b ∧
      (a ∈ A ∨ k ≤ ((G.bondOpenGraph ω).neighborSet a ∩ (A : Set V)).ncard) ∧
      (b ∈ B ∨ k ≤ ((G.bondOpenGraph ω).neighborSet b ∩ (B : Set V)).ncard)}
  let GoodM : Set (G.edgeSet → Bool) :=
    {ω | ∃ M ⊆ F₁, (∀ e ∈ M, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = true) ∧
      IsMatchingEdgeFinset M ∧ (1 / 24 : ℝ) * (c_half * (#A : ℝ)) / (d : ℝ) ≤ (#M : ℝ)}
  have hGoodM_compl : (G.bondMeasure p₂).real GoodMᶜ ≤
      Real.exp (-((1 / 24 : ℝ) * (c_half * (#A : ℝ)) / (d : ℝ))) := by
    have hm := bondMeasure_real_exists_matching_ge G (by omega : 1 ≤ d)
      (fun v ↦ (hreg.degree_eq v).le) hF₁_sub (by positivity : 0 ≤ c_half * (#A : ℝ))
      (hF₁_card.symm ▸ hcross) zero_lt_one
    rw [← hp₂_proj, min_self] at hm
    have h1 := probReal_compl_eq_one_sub (μ := G.bondMeasure p₂)
      (Set.to_countable GoodM).measurableSet
    linarith
  let GoodM₁ : Set (S₁ → Bool) :=
    {ω₁ | ∃ M ⊆ F₁, (∀ s ∈ M, ∃ he : s ∈ G.edgeSet, ∃ hS : (⟨s, he⟩ : G.edgeSet) ∈ S₁,
        ω₁ ⟨⟨s, he⟩, hS⟩ = true) ∧
      IsMatchingEdgeFinset M ∧ (1 / 24 : ℝ) * (c_half * (#A : ℝ)) / (d : ℝ) ≤ (#M : ℝ)}
  let eqv := splitSetMeasurableEquiv S₁
  have hmp : MeasurePreserving eqv (G.bondMeasure p₂)
      ((bernoulliHomMeasure S₁ p₂).prod (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂)) := by
    rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact measurePreserving_splitSetMeasurableEquiv (fun _ ↦ p₂) S₁
  have hslice_bound : ∀ ω₁ ∈ GoodM₁,
      (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real
        {ω₂ | eqv.symm (ω₁, ω₂) ∈ Bad} ≤
      Real.exp (-((starOpenConst k) ^ 2 * c_half / 24 * (#A : ℝ) / (d : ℝ))) := by
    intro ω₁ ⟨M, hMF₁, hMopen, hMmatch, hMcard⟩
    have hab_ex : ∀ s ∈ M, ∃ a ∈ A', ∃ b ∈ B', s = s(a, b) := fun s hs ↦ by
      obtain ⟨e, heE₁, rfl⟩ := Finset.mem_image.mp (hMF₁ hs)
      exact (mem_crossEdges G A' B' e).mp heE₁
    let aOf : M → V := fun s ↦ Classical.choose (hab_ex s.1 s.2)
    let bOf : M → V := fun s ↦ Classical.choose (Classical.choose_spec (hab_ex s.1 s.2)).2
    have ha_mem : ∀ s : M, aOf s ∈ A' := fun s ↦ (Classical.choose_spec (hab_ex s.1 s.2)).1
    have hb_mem : ∀ s : M, bOf s ∈ B' := fun s ↦
      (Classical.choose_spec (Classical.choose_spec (hab_ex s.1 s.2)).2).1
    have hs_eq : ∀ s : M, s.1 = s(aOf s, bOf s) := fun s ↦
      (Classical.choose_spec (Classical.choose_spec (hab_ex s.1 s.2)).2).2
    have ha_inj : Function.Injective aOf := fun s₁ s₂ heq ↦ by
      by_contra hne
      exact hMmatch.2 s₁.1 s₁.2 s₂.1 s₂.2 (Subtype.coe_ne_coe.mpr hne) (aOf s₁)
        ⟨(hs_eq s₁).symm ▸ Sym2.mem_mk_left _ _, heq ▸ (hs_eq s₂).symm ▸ Sym2.mem_mk_left _ _⟩
    have hb_inj : Function.Injective bOf := fun s₁ s₂ heq ↦ by
      by_contra hne
      exact hMmatch.2 s₁.1 s₁.2 s₂.1 s₂.2 (Subtype.coe_ne_coe.mpr hne) (bOf s₁)
        ⟨(hs_eq s₁).symm ▸ Sym2.mem_mk_right _ _, heq ▸ (hs_eq s₂).symm ▸ Sym2.mem_mk_right _ _⟩
    let starG : V → Finset V → Finset G.edgeSet := fun u T ↦
      if u ∈ T then ∅
      else (incEdges G u).filter fun e : G.edgeSet ↦ ∃ w ∈ T, (e : Sym2 V) = s(u, w)
    have hstarA_not_S₁ : ∀ (s : M) (e : G.edgeSet), e ∈ starG (aOf s) A → e ∉ S₁ := by
      intro s e he hS
      dsimp only [starG] at he; split_ifs at he with haA
      · exact absurd he (Finset.notMem_empty _)
      · obtain ⟨w, hwA, hwe⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨a', ha', b', hb', heq⟩ := (mem_crossEdges G A' B' e).mp (Finset.mem_coe.mp hS)
        rcases Sym2.eq_iff.mp (hwe.symm.trans heq) with ⟨_, h⟩ | ⟨h, _⟩
        · exact Finset.disjoint_left.mp hdisj (hAA' hwA) (h ▸ hb')
        · exact Finset.disjoint_left.mp hdisj (ha_mem s) (h ▸ hb')
    have hstarB_not_S₁ : ∀ (s : M) (e : G.edgeSet), e ∈ starG (bOf s) B → e ∉ S₁ := by
      intro s e he hS
      dsimp only [starG] at he; split_ifs at he with hbB
      · exact absurd he (Finset.notMem_empty _)
      · obtain ⟨w, hwB, hwe⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨a', ha', b', hb', heq⟩ := (mem_crossEdges G A' B' e).mp (Finset.mem_coe.mp hS)
        rcases Sym2.eq_iff.mp (hwe.symm.trans heq) with ⟨h, _⟩ | ⟨_, h⟩
        · exact Finset.disjoint_left.mp hdisj ha' (h ▸ hb_mem s)
        · exact Finset.disjoint_left.mp hdisj ha' (h ▸ hBB' hwB)
    let liftStar : (F : Finset G.edgeSet) → (∀ e ∈ F, e ∉ S₁) → Finset (S₁ᶜ : Set G.edgeSet) :=
      fun F hF ↦ F.attach.image fun e ↦ ⟨e.1, hF e.1 e.2⟩
    let SA : M → Finset (S₁ᶜ : Set G.edgeSet) :=
      fun s ↦ liftStar (starG (aOf s) A) (hstarA_not_S₁ s)
    let SB : M → Finset (S₁ᶜ : Set G.edgeSet) :=
      fun s ↦ liftStar (starG (bOf s) B) (hstarB_not_S₁ s)
    have hdisj_AB : ∀ s₁ s₂ : M, Disjoint (SA s₁) (SB s₂) := fun s₁ s₂ ↦
      Finset.disjoint_left.mpr fun x hxA hxB ↦ by
        obtain ⟨⟨e, heA⟩, _, rfl⟩ := Finset.mem_image.mp hxA
        obtain ⟨⟨e', heB⟩, _, heq⟩ := Finset.mem_image.mp hxB
        have hee' : e' = e := congrArg Subtype.val heq; subst hee'
        dsimp only [starG] at heA heB
        split_ifs at heA with haA
        · exact Finset.notMem_empty _ heA
        · split_ifs at heB with hbB
          · exact Finset.notMem_empty _ heB
          · obtain ⟨w₁, hw₁, h1⟩ := (Finset.mem_filter.mp heA).2
            obtain ⟨w₂, hw₂, h2⟩ := (Finset.mem_filter.mp heB).2
            rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, _⟩ | ⟨h, _⟩
            · exact Finset.disjoint_left.mp hdisj (ha_mem s₁) (h ▸ hb_mem s₂)
            · exact Finset.disjoint_left.mp hdisj (ha_mem s₁) (h ▸ hBB' hw₂)
    have hdisj_AA : Pairwise fun s₁ s₂ : M ↦ Disjoint (SA s₁) (SA s₂) := fun s₁ s₂ hne ↦
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨⟨e, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨⟨e', he₂⟩, _, heq⟩ := Finset.mem_image.mp hx₂
        have hee' : e' = e := congrArg Subtype.val heq; subst hee'
        dsimp only [starG] at he₁ he₂
        split_ifs at he₁ with ha₁
        · exact Finset.notMem_empty _ he₁
        · split_ifs at he₂ with ha₂
          · exact Finset.notMem_empty _ he₂
          · obtain ⟨w₁, hw₁, h1⟩ := (Finset.mem_filter.mp he₁).2
            obtain ⟨w₂, hw₂, h2⟩ := (Finset.mem_filter.mp he₂).2
            rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, _⟩ | ⟨h, _⟩
            · exact hne (ha_inj h)
            · exact ha₁ (h ▸ hw₂)
    have hdisj_BB : Pairwise fun s₁ s₂ : M ↦ Disjoint (SB s₁) (SB s₂) := fun s₁ s₂ hne ↦
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨⟨e, he₁⟩, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨⟨e', he₂⟩, _, heq⟩ := Finset.mem_image.mp hx₂
        have hee' : e' = e := congrArg Subtype.val heq; subst hee'
        dsimp only [starG] at he₁ he₂
        split_ifs at he₁ with hb₁
        · exact Finset.notMem_empty _ he₁
        · split_ifs at he₂ with hb₂
          · exact Finset.notMem_empty _ he₂
          · obtain ⟨w₁, hw₁, h1⟩ := (Finset.mem_filter.mp he₁).2
            obtain ⟨w₂, hw₂, h2⟩ := (Finset.mem_filter.mp he₂).2
            rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h, _⟩ | ⟨h, _⟩
            · exact hne (hb_inj h)
            · exact hb₁ (h ▸ hw₂)
    let EvA : M → Set ((S₁ᶜ : Set G.edgeSet) → Bool) := fun s ↦
      if aOf s ∈ A then Set.univ else {ω₂ | k ≤ #((SA s).filter fun e ↦ ω₂ e = true)}
    let EvB : M → Set ((S₁ᶜ : Set G.edgeSet) → Bool) := fun s ↦
      if bOf s ∈ B then Set.univ else {ω₂ | k ≤ #((SB s).filter fun e ↦ ω₂ e = true)}
    let Good : M → Set ((S₁ᶜ : Set G.edgeSet) → Bool) := fun s ↦ EvA s ∩ EvB s
    have hsub_inter : {ω₂ | eqv.symm (ω₁, ω₂) ∈ Bad} ⊆
        ⋂ s ∈ (Finset.univ : Finset M), (Good s)ᶜ := fun ω₂ hbad ↦ by
      rw [Set.mem_iInter₂]; intro s _ hgood; apply hbad
      refine ⟨aOf s, bOf s, ha_mem s, hb_mem s, ?_, ?_, ?_⟩
      · obtain ⟨he, hS, htrue⟩ := hMopen s.1 s.2
        have hadj : G.Adj (aOf s) (bOf s) := G.mem_edgeSet.mp ((hs_eq s) ▸ he)
        rw [bondOpenGraph_adj]; refine ⟨hadj, ?_⟩
        have hEq : (⟨s(aOf s, bOf s), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = ⟨s.1, he⟩ :=
          Subtype.ext (hs_eq s).symm
        rw [hEq, splitSetMeasurableEquiv_symm_apply_of_mem S₁ _ hS]; exact htrue
      · by_cases haA : aOf s ∈ A
        · exact Or.inl haA
        · right
          have hcardA : k ≤ #((SA s).filter fun e ↦ ω₂ e = true) := by
            simpa [Good, EvA, haA] using hgood.1
          have hfin :
              ((G.bondOpenGraph (eqv.symm (ω₁, ω₂))).neighborSet (aOf s) ∩ (A : Set V)).Finite :=
            Set.toFinite _
          rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
          refine hcardA.trans (Finset.card_le_card_of_injOn
            (fun e ↦ if h : ∃ w ∈ A, (e.1.1 : Sym2 V) = s(aOf s, w)
              then Classical.choose h else aOf s)
            (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_))
          · obtain ⟨heSA, heopen⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
            obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp heSA
            have hex : ∃ w ∈ A, (f.1 : Sym2 V) = s(aOf s, w) :=
              (by simpa [starG, haA] using hf :
                f ∈ incEdges G (aOf s) ∧ ∃ w ∈ A, (f.1 : Sym2 V) = s(aOf s, w)).2
            simp only [hex, ↓reduceDIte, Finset.mem_coe]
            have hspec := Classical.choose_spec hex
            refine hfin.mem_toFinset.mpr ⟨(G.bondOpenGraph_adj _ _ _).mpr
              ⟨G.mem_edgeSet.mp (hspec.2 ▸ f.2), ?_⟩, hspec.1⟩
            have hEq : (⟨s(aOf s, Classical.choose hex), G.mem_edgeSet.mpr
                (G.mem_edgeSet.mp (hspec.2 ▸ f.2))⟩ : G.edgeSet) = f := Subtype.ext hspec.2.symm
            rw [hEq, splitSetMeasurableEquiv_symm_apply_of_notMem S₁ _ (hstarA_not_S₁ s f hf)]
            exact heopen
          · obtain ⟨he₁SA, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
            obtain ⟨he₂SA, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
            obtain ⟨⟨f₁, hf₁⟩, _, rfl⟩ := Finset.mem_image.mp he₁SA
            obtain ⟨⟨f₂, hf₂⟩, _, rfl⟩ := Finset.mem_image.mp he₂SA
            have hex₁ : ∃ w ∈ A, (f₁.1 : Sym2 V) = s(aOf s, w) :=
              (by simpa [starG, haA] using hf₁ :
                f₁ ∈ incEdges G (aOf s) ∧ ∃ w ∈ A, (f₁.1 : Sym2 V) = s(aOf s, w)).2
            have hex₂ : ∃ w ∈ A, (f₂.1 : Sym2 V) = s(aOf s, w) :=
              (by simpa [starG, haA] using hf₂ :
                f₂ ∈ incEdges G (aOf s) ∧ ∃ w ∈ A, (f₂.1 : Sym2 V) = s(aOf s, w)).2
            simp only [hex₁, hex₂, ↓reduceDIte] at heq
            exact Subtype.ext (Subtype.ext ((Classical.choose_spec hex₁).2.trans
              (by rw [heq, ← (Classical.choose_spec hex₂).2])))
      · by_cases hbB : bOf s ∈ B
        · exact Or.inl hbB
        · right
          have hcardB : k ≤ #((SB s).filter fun e ↦ ω₂ e = true) := by
            simpa [Good, EvB, hbB] using hgood.2
          have hfin :
              ((G.bondOpenGraph (eqv.symm (ω₁, ω₂))).neighborSet (bOf s) ∩ (B : Set V)).Finite :=
            Set.toFinite _
          rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
          refine hcardB.trans (Finset.card_le_card_of_injOn
            (fun e ↦ if h : ∃ w ∈ B, (e.1.1 : Sym2 V) = s(bOf s, w)
              then Classical.choose h else bOf s)
            (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_))
          · obtain ⟨heSB, heopen⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
            obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp heSB
            have hex : ∃ w ∈ B, (f.1 : Sym2 V) = s(bOf s, w) :=
              (by simpa [starG, hbB] using hf :
                f ∈ incEdges G (bOf s) ∧ ∃ w ∈ B, (f.1 : Sym2 V) = s(bOf s, w)).2
            simp only [hex, ↓reduceDIte, Finset.mem_coe]
            have hspec := Classical.choose_spec hex
            refine hfin.mem_toFinset.mpr ⟨(G.bondOpenGraph_adj _ _ _).mpr
              ⟨G.mem_edgeSet.mp (hspec.2 ▸ f.2), ?_⟩, hspec.1⟩
            have hEq : (⟨s(bOf s, Classical.choose hex), G.mem_edgeSet.mpr
                (G.mem_edgeSet.mp (hspec.2 ▸ f.2))⟩ : G.edgeSet) = f := Subtype.ext hspec.2.symm
            rw [hEq, splitSetMeasurableEquiv_symm_apply_of_notMem S₁ _ (hstarB_not_S₁ s f hf)]
            exact heopen
          · obtain ⟨he₁SB, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
            obtain ⟨he₂SB, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
            obtain ⟨⟨f₁, hf₁⟩, _, rfl⟩ := Finset.mem_image.mp he₁SB
            obtain ⟨⟨f₂, hf₂⟩, _, rfl⟩ := Finset.mem_image.mp he₂SB
            have hex₁ : ∃ w ∈ B, (f₁.1 : Sym2 V) = s(bOf s, w) :=
              (by simpa [starG, hbB] using hf₁ :
                f₁ ∈ incEdges G (bOf s) ∧ ∃ w ∈ B, (f₁.1 : Sym2 V) = s(bOf s, w)).2
            have hex₂ : ∃ w ∈ B, (f₂.1 : Sym2 V) = s(bOf s, w) :=
              (by simpa [starG, hbB] using hf₂ :
                f₂ ∈ incEdges G (bOf s) ∧ ∃ w ∈ B, (f₂.1 : Sym2 V) = s(bOf s, w)).2
            simp only [hex₁, hex₂, ↓reduceDIte] at heq
            exact Subtype.ext (Subtype.ext ((Classical.choose_spec hex₁).2.trans
              (by rw [heq, ← (Classical.choose_spec hex₂).2])))
    let Z₂ : (S₁ᶜ : Set G.edgeSet) → ((S₁ᶜ : Set G.edgeSet) → Bool) → Bool := fun e ω ↦ ω e
    have hZ₂ : iIndepFun Z₂ (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂) := by
      rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _
    have hmeas_count : ∀ F : Finset (S₁ᶜ : Set G.edgeSet),
        MeasurableSet[TauCeti.Probability.blockSigma Z₂ (F : Set (S₁ᶜ : Set G.edgeSet))]
          {ω₂ | k ≤ #(F.filter fun e ↦ ω₂ e = true)} := fun F ↦ by
      rw [show {ω₂ : (S₁ᶜ : Set G.edgeSet) → Bool | k ≤ #(F.filter fun e ↦ ω₂ e = true)} =
          (fun ω₂ ↦ ∑ e ∈ F, if ω₂ e = true then (1 : ℕ) else 0) ⁻¹' Set.Ici k by
        ext ω₂; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, Finset.card_filter]]
      exact (Finset.measurable_sum F fun e he ↦
        (measurable_of_countable fun b : Bool ↦ if b = true then (1 : ℕ) else 0).comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z₂) (Finset.mem_coe.mpr he)))
        measurableSet_Ici
    have hGood_block : ∀ s : M,
        MeasurableSet[TauCeti.Probability.blockSigma Z₂
            ((SA s ∪ SB s : Finset (S₁ᶜ : Set G.edgeSet)) : Set (S₁ᶜ : Set G.edgeSet))]
          (Good s)ᶜ := fun s ↦ by
      refine MeasurableSet.compl (MeasurableSet.inter ?_ ?_)
      · dsimp only [EvA]; split_ifs
        · exact MeasurableSet.univ
        · exact TauCeti.Probability.blockSigma_mono
            (Finset.coe_subset.mpr Finset.subset_union_left) _ (hmeas_count (SA s))
      · dsimp only [EvB]; split_ifs
        · exact MeasurableSet.univ
        · exact TauCeti.Probability.blockSigma_mono
            (Finset.coe_subset.mpr Finset.subset_union_right) _ (hmeas_count (SB s))
    have hB_disj : Pairwise fun s₁ s₂ : M ↦
        Disjoint ((SA s₁ ∪ SB s₁ : Finset (S₁ᶜ : Set G.edgeSet)) : Set (S₁ᶜ : Set G.edgeSet))
          ((SA s₂ ∪ SB s₂ : Finset (S₁ᶜ : Set G.edgeSet)) : Set (S₁ᶜ : Set G.edgeSet)) :=
      fun s₁ s₂ hne ↦ Finset.disjoint_coe.mpr <|
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hdisj_AA hne, hdisj_AB s₁ s₂⟩,
            Finset.disjoint_union_right.mpr ⟨(hdisj_AB s₂ s₁).symm, hdisj_BB hne⟩⟩
    have hInd := iIndepSet_of_measurableSet_blockSigma hZ₂ (fun e ↦ measurable_pi_apply e)
      hB_disj hGood_block
    have hGood_prob : ∀ s : M,
        (starOpenConst k) ^ 2 ≤ (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real (Good s) := by
      intro s
      have hEvA_block :
          MeasurableSet[TauCeti.Probability.blockSigma Z₂ (SA s : Set _)] (EvA s) := by
        dsimp only [EvA]; split_ifs; exacts [MeasurableSet.univ, hmeas_count (SA s)]
      have hEvB_block :
          MeasurableSet[TauCeti.Probability.blockSigma Z₂ (SB s : Set _)] (EvB s) := by
        dsimp only [EvB]; split_ifs; exacts [MeasurableSet.univ, hmeas_count (SB s)]
      have hind_AB := TauCeti.Probability.indep_blockSigma_of_disjoint hZ₂ measurable_pi_apply
        (Finset.disjoint_coe.mpr (hdisj_AB s s))
      have hprod_eq : (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real (Good s) =
          (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real (EvA s) *
            (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real (EvB s) := by
        simp only [Good, measureReal_def,
          (Indep_iff _ _ _).mp hind_AB (EvA s) (EvB s) hEvA_block hEvB_block, ENNReal.toReal_mul]
      have hstar_prob : ∀ (F : Finset G.edgeSet) (hF : ∀ e ∈ F, e ∉ S₁),
          (d : ℝ) / 3 ≤ (#F : ℝ) → #F ≤ d →
          starOpenConst k ≤ (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real
            {ω₂ | k ≤ #((liftStar F hF).filter fun e ↦ ω₂ e = true)} := by
        intro F hF hFd3 hFd
        have hmap : (G.bondMeasure p₂).map (S₁ᶜ : Set G.edgeSet).domRestrict =
            bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂ := by
          rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
          exact map_domRestrict_bernoulliProdMeasure _ _
        rw [← hmap, map_measureReal_apply (Set.measurable_restrict _)
          (Set.to_countable _).measurableSet]
        have hpre : (S₁ᶜ : Set G.edgeSet).domRestrict ⁻¹'
            {ω₂ | k ≤ #((liftStar F hF).filter fun e ↦ ω₂ e = true)} =
            {ω | k ≤ #(F.filter fun e ↦ ω e = true)} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          have hcard_eq :
              #((liftStar F hF).filter fun e ↦
                (S₁ᶜ : Set G.edgeSet).domRestrict ω e = true) =
              #(F.filter fun e ↦ ω e = true) := by
            refine Finset.card_bij (fun e _ ↦ e.1)
              (fun e he ↦ by
                obtain ⟨heL, htrue⟩ := Finset.mem_filter.mp he
                obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp heL
                exact Finset.mem_filter.mpr ⟨hf, htrue⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun f hf ↦ by
                obtain ⟨hfF, htrue⟩ := Finset.mem_filter.mp hf
                exact ⟨⟨f, hF f hfF⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_image.mpr ⟨⟨f, hfF⟩, Finset.mem_attach _ _, rfl⟩, htrue⟩, rfl⟩)
          rw [hcard_eq]
        rw [hpre]
        exact bondMeasure_real_card_open_ge_starOpenConst G hd2 h6k hp₂ hFd3 hFd
      have hA_ge :
          starOpenConst k ≤ (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real (EvA s) := by
        dsimp only [EvA]; split_ifs with haA
        · rw [measureReal_def, measure_univ, ENNReal.toReal_one]; exact starOpenConst_le_one k
        · refine hstar_prob (starG (aOf s) A) (hstarA_not_S₁ s) ?_ ?_
          · simp only [starG, haA, ↓reduceIte, card_starEdges_eq_degIn G (aOf s) A haA]
            exact hdegA (aOf s) (ha_mem s) haA
          · simp only [starG, haA, ↓reduceIte]
            exact (Finset.card_filter_le _ _).trans
              ((card_incEdges_eq_degree G (aOf s)).trans (hreg.degree_eq (aOf s))).le
      have hB_ge :
          starOpenConst k ≤ (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real (EvB s) := by
        dsimp only [EvB]; split_ifs with hbB
        · rw [measureReal_def, measure_univ, ENNReal.toReal_one]; exact starOpenConst_le_one k
        · refine hstar_prob (starG (bOf s) B) (hstarB_not_S₁ s) ?_ ?_
          · simp only [starG, hbB, ↓reduceIte, card_starEdges_eq_degIn G (bOf s) B hbB]
            exact hdegB (bOf s) (hb_mem s) hbB
          · simp only [starG, hbB, ↓reduceIte]
            exact (Finset.card_filter_le _ _).trans
              ((card_incEdges_eq_degree G (bOf s)).trans (hreg.degree_eq (bOf s))).le
      rw [hprod_eq, sq]
      exact mul_le_mul hA_ge hB_ge (starOpenConst_pos k).le measureReal_nonneg
    have hbiInter :
        (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real
            (⋂ s ∈ (Finset.univ : Finset M), (Good s)ᶜ) =
          ∏ s ∈ (Finset.univ : Finset M),
            (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real (Good s)ᶜ := by
      rw [measureReal_def,
        (iIndepSet_iff_meas_biInter fun s ↦ (Set.to_countable _).measurableSet).mp hInd
          Finset.univ,
        ENNReal.toReal_prod]
      rfl
    have hc2_le1 : (starOpenConst k) ^ 2 ≤ 1 := by
      nlinarith [starOpenConst_pos k, starOpenConst_le_one k]
    calc (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real {ω₂ | eqv.symm (ω₁, ω₂) ∈ Bad}
        ≤ ∏ s ∈ (Finset.univ : Finset M),
            (bernoulliHomMeasure (S₁ᶜ : Set G.edgeSet) p₂).real (Good s)ᶜ :=
          (measureReal_mono hsub_inter (measure_ne_top _ _)).trans_eq hbiInter
      _ ≤ ∏ _s ∈ (Finset.univ : Finset M), (1 - (starOpenConst k) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun s _ ↦ ?_
          rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
          linarith [hGood_prob s]
      _ = (1 - (starOpenConst k) ^ 2) ^ #M := by simp
      _ ≤ (Real.exp (-((starOpenConst k) ^ 2))) ^ #M :=
          pow_le_pow_left₀ (by linarith)
            (by linarith [Real.add_one_le_exp (-((starOpenConst k) ^ 2))]) _
      _ = Real.exp (-((starOpenConst k) ^ 2 * (#M : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((starOpenConst k) ^ 2 * c_half / 24 * (#A : ℝ) / (d : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_left hMcard (pow_nonneg (starOpenConst_pos k).le 2)
          have heq : (starOpenConst k) ^ 2 * (1 / 24 * (c_half * (#A : ℝ)) / (d : ℝ)) =
              (starOpenConst k) ^ 2 * c_half / 24 * (#A : ℝ) / (d : ℝ) := by ring
          linarith
  have hGoodBad : (G.bondMeasure p₂).real (GoodM ∩ Bad) ≤
      Real.exp (-((starOpenConst k) ^ 2 * c_half / 24 * (#A : ℝ) / (d : ℝ))) := by
    have hpre :
        eqv ⁻¹' ({z : (S₁ → Bool) × ((S₁ᶜ : Set G.edgeSet) → Bool) | z.1 ∈ GoodM₁} ∩
          {z | eqv.symm z ∈ Bad}) = GoodM ∩ Bad := by
      ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
        MeasurableEquiv.symm_apply_apply]
      refine and_congr_left fun _ ↦ ⟨fun ⟨M, hMF₁, hMo, hMm, hMc⟩ ↦
        ⟨M, hMF₁, fun s hs ↦ let ⟨he, hS, ht⟩ := hMo s hs; ⟨he, ht⟩, hMm, hMc⟩,
        fun ⟨M, hMF₁, hMo, hMm, hMc⟩ ↦ ⟨M, hMF₁, fun s hs ↦ ?_, hMm, hMc⟩⟩
      obtain ⟨he, ht⟩ := hMo s hs
      obtain ⟨e, heE₁, heq⟩ := Finset.mem_image.mp (hMF₁ hs)
      have hS : (⟨s, he⟩ : G.edgeSet) ∈ S₁ := by
        have : (⟨s, he⟩ : G.edgeSet) = e := Subtype.ext heq.symm
        exact this ▸ Finset.mem_coe.mpr heE₁
      exact ⟨he, hS, ht⟩
    rw [← hpre, ← map_measureReal_apply eqv.measurable (Set.to_countable _).measurableSet,
      hmp.map_eq]
    exact prod_measureReal_inter_le_of_slice (Real.exp_pos _).le hslice_bound
  have hsplit : Bad ⊆ GoodMᶜ ∪ (GoodM ∩ Bad) := fun ω hω ↦ by
    by_cases h : ω ∈ GoodM; exacts [Or.inr ⟨h, hω⟩, Or.inl h]
  have hexp_le : Real.exp (-((1 / 24 : ℝ) * (c_half * (#A : ℝ)) / (d : ℝ))) ≤
      Real.exp (-((starOpenConst k) ^ 2 * c_half / 24 * (#A : ℝ) / (d : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hc2_le : (starOpenConst k) ^ 2 ≤ 1 := by
      nlinarith [starOpenConst_pos k, starOpenConst_le_one k]
    have hnn : 0 ≤ c_half * (#A : ℝ) / (24 * (d : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hc2_le hnn
    linarith [show (starOpenConst k) ^ 2 * c_half / 24 * (#A : ℝ) / (d : ℝ) =
        (starOpenConst k) ^ 2 * (c_half * (#A : ℝ) / (24 * (d : ℝ))) by ring,
      show (1 / 24 : ℝ) * (c_half * (#A : ℝ)) / (d : ℝ) =
        1 * (c_half * (#A : ℝ) / (24 * (d : ℝ))) by ring]
  have hu := (measureReal_mono (μ := G.bondMeasure p₂) hsplit (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  change (G.bondMeasure p₂).real Bad ≤ _
  linarith

end SprinklingBridge

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity witness exercising `starOpenConst_pos`,
`starOpenConst_le_one`, `sufficientC_pos`, `crossEdges`, and
`bondMeasure_real_card_open_ge_starOpenConst` on `K₄`. -/
theorem exists_nontrivial_sprinkling_witness :
    0 < starOpenConst 2 ∧ starOpenConst 2 ≤ 1 ∧ 0 < sufficientC (1 / 10) 2 ∧
    0 < #(crossEdges (⊤ : SimpleGraph (Fin 4)) {0, 1} {2, 3}) ∧
    starOpenConst 0 ≤ ((⊤ : SimpleGraph (Fin 4)).bondMeasure
        (Set.projIcc 0 1 zero_le_one (1 / (3 : ℝ)))).real
      {ω | 0 ≤ #((incEdges (⊤ : SimpleGraph (Fin 4)) 0).filter fun e ↦ ω e = true)} := by
  have hcard : #(incEdges (⊤ : SimpleGraph (Fin 4)) 0) = 3 := by
    rw [card_incEdges_eq_degree]; decide
  refine ⟨starOpenConst_pos 2, starOpenConst_le_one 2, sufficientC_pos (by norm_num) 2, ?_,
    bondMeasure_real_card_open_ge_starOpenConst (⊤ : SimpleGraph (Fin 4)) (d := 3) (k := 0)
      (by decide) (by decide)
      (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (by norm_num)))
      (by rw [hcard]; norm_num) (by omega)⟩
  refine Finset.card_pos.mpr ⟨⟨s(0, 2), by simp⟩,
    (mem_crossEdges _ _ _ _).mpr ⟨0, by simp, 2, by simp, rfl⟩⟩

end Witnesses

end Papers.arxiv_2409_14398
