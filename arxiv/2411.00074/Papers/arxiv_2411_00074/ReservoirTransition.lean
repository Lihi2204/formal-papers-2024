module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamine Diop, Marc Plantevit, Arnaud Soulet,
   "RPS: A Generic Reservoir Patterns Sampler", arXiv:2411.00074 (v1),
   https://arxiv.org/abs/2411.00074. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00074.StepOneAndTwo
public import Papers.arxiv_2411_00074.PatternSampler

/-!
# Repaired Single-Batch Reservoir Transition and Slotwise Equivalence

Formalizes the repaired Step 2+3 single-batch reservoir transition (`tex/myalgo.tex:30-45`,
`tex/contribution.tex:76-130`) using a `Binomial(k, p)` replacement count, a uniformly chosen
`nᵣ`-subset of slots to remove (`getPatternsToRemove`), and `nᵣ` independent pattern draws via
`sampleMulti`. Proves exact distributional equality (`rpsStepBinomial_eq_slotwise`) with
independent per-slot Bernoulli(`p`) updates (`rpsStepSlotwise`), and derives the exact
single-slot marginal (`rpsStepBinomial_coord_marginal`). All declarations use standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2411_00074.SubsetOfCard`, `Papers.arxiv_2411_00074.card_subsetOfCard`,
  `Papers.arxiv_2411_00074.uniformSubset` — uniform `nᵣ`-subset removal operator
  `getPatternsToRemove`.
* `Papers.arxiv_2411_00074.replaceSlots`, `Papers.arxiv_2411_00074.rpsStepBinomial` —
  binomial-count subset replacement transition for one batch.
* `Papers.arxiv_2411_00074.slotUpdate`, `Papers.arxiv_2411_00074.rpsStepSlotwise` —
  independent per-slot Bernoulli(`p`) transition.
* `Papers.arxiv_2411_00074.rpsStepBinomial_eq_slotwise`,
  `Papers.arxiv_2411_00074.rpsStepBinomial_coord_marginal` — equivalence between the
  binomial-subset step and the slotwise product step, plus exact coordinate marginals.

## Source correspondence

* `tex/myalgo.tex:30-45` — `getPatternsToRemove`, reservoir slot replacement, and `Sample`.
* `tex/contribution.tex:76-130` — Step 2 equivalence between `k` independent Bernoulli(`p`) trials
  and binomial replacement count `nᵣ`.

## Formalization Notes

None in this module (the algorithmic discrepancy in `alg:spasx` line 7 is treated in the main
reservoir sampler module).
-/

public section

namespace Papers.arxiv_2411_00074

section SubsetRemoval

/-- Subsets of `Fin k` of exact cardinality `r`, representing candidate removal index sets
`E = getPatternsToRemove(S, nᵣ)` (`tex/myalgo.tex:34, 45`). -/
abbrev SubsetOfCard (k r : ℕ) : Type :=
  {E : Finset (Fin k) // E.card = r}

theorem card_subsetOfCard (k r : ℕ) : Fintype.card (SubsetOfCard k r) = k.choose r := by
  rw [Fintype.card_subtype]
  have hfilter :
      Finset.univ.filter (fun E : Finset (Fin k) ↦ E.card = r) =
        Finset.powersetCard r (Finset.univ : Finset (Fin k)) := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  rw [hfilter, Finset.card_powersetCard, Finset.card_fin]

/-- Uniform distribution over all `r`-element index subsets of `Fin k`, modeling
`getPatternsToRemove(S, r)` (`tex/myalgo.tex:34, 45`). -/
noncomputable def uniformSubset (k r : ℕ) (hr : r ≤ k) : PMF (SubsetOfCard k r) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal ((k.choose r : ℝ)⁻¹)) (by
    have hpos : (0 : ℝ) < (k.choose r : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hr)
    have hne : (k.choose r : ENNReal) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
    have htop : (k.choose r : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [Finset.sum_const, Finset.card_univ, card_subsetOfCard, nsmul_eq_mul,
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.mul_inv_cancel hne htop])

@[simp]
theorem uniformSubset_apply (k r : ℕ) (hr : r ≤ k) (E : SubsetOfCard k r) :
    uniformSubset k r hr E = ENNReal.ofReal ((k.choose r : ℝ)⁻¹) := by
  rw [uniformSubset, PMF.ofFintype_apply]

/-- Replaces the reservoir slots indexed by `E` with `(i, w t)` ordered by
`E.1.orderIsoOfFin E.2`, leaving slots outside `E` unchanged (`tex/myalgo.tex:35-38`). -/
def replaceSlots {ι : Type*} (k i : ℕ) (S : Fin k → ℕ × Pattern ι) {r : ℕ}
    (E : SubsetOfCard k r) (w : Fin r → Pattern ι) : Fin k → ℕ × Pattern ι :=
  fun j ↦ if hj : j ∈ E.1 then (i, w ((E.1.orderIsoOfFin E.2).symm ⟨j, hj⟩)) else S j

theorem replaceSlots_def {ι : Type*} (k i : ℕ) (S : Fin k → ℕ × Pattern ι) {r : ℕ}
    (E : SubsetOfCard k r) (w : Fin r → Pattern ι) :
    replaceSlots k i S E w = fun j ↦
      if hj : j ∈ E.1 then (i, w ((E.1.orderIsoOfFin E.2).symm ⟨j, hj⟩)) else S j := by
  funext j
  rw [replaceSlots]

theorem replaceSlots_of_mem {ι : Type*} (k i : ℕ) (S : Fin k → ℕ × Pattern ι) {r : ℕ}
    (E : SubsetOfCard k r) (w : Fin r → Pattern ι) {j : Fin k} (hj : j ∈ E.1) :
    replaceSlots k i S E w j = (i, w ((E.1.orderIsoOfFin E.2).symm ⟨j, hj⟩)) := by
  rw [replaceSlots_def]
  dsimp only
  rw [dite_eq_left hj]

theorem replaceSlots_of_notMem {ι : Type*} (k i : ℕ) (S : Fin k → ℕ × Pattern ι) {r : ℕ}
    (E : SubsetOfCard k r) (w : Fin r → Pattern ι) {j : Fin k} (hj : j ∉ E.1) :
    replaceSlots k i S E w j = S j := by
  rw [replaceSlots_def]
  dsimp only
  rw [dite_eq_right hj]

private lemma eq_replaceSlots_iff {ι : Type*} {k i : ℕ} {S S' : Fin k → ℕ × Pattern ι}
    {r : ℕ} {E : SubsetOfCard k r} {w : Fin r → Pattern ι} :
    S' = replaceSlots k i S E w ↔
      (∀ j ∈ E.1, (S' j).1 = i) ∧ (∀ j ∉ E.1, S' j = S j) ∧
        w = fun t ↦ (S' (E.1.orderIsoOfFin E.2 t).1).2 := by
  constructor
  · intro hS'
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [hS', replaceSlots_of_mem _ _ _ _ _ hj]
    · intro j hj
      rw [hS', replaceSlots_of_notMem _ _ _ _ _ hj]
    · funext t
      have hmem : (E.1.orderIsoOfFin E.2 t).1 ∈ E.1 := (E.1.orderIsoOfFin E.2 t).2
      have hval := congrArg (fun f ↦ (f (E.1.orderIsoOfFin E.2 t).1).2) hS'
      rw [replaceSlots_of_mem _ _ _ _ _ hmem, Subtype.coe_eta, OrderIso.symm_apply_apply] at hval
      exact hval.symm
  · rintro ⟨hmem, hnot, hw⟩
    funext j
    by_cases hj : j ∈ E.1
    · rw [replaceSlots_of_mem _ _ _ _ _ hj, hw]
      simp only [OrderIso.apply_symm_apply]
      exact Prod.ext (hmem j hj) rfl
    · rw [replaceSlots_of_notMem _ _ _ _ _ hj, hnot j hj]

end SubsetRemoval

section TransitionOperators

variable {ι : Type*}

/-- Every count `r` in the support of `binomialCountPMF k p hp0 hp1` satisfies `r ≤ k`. -/
theorem le_of_mem_support_binomialCountPMF {k r : ℕ} {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (hr : r ∈ (binomialCountPMF k p hp0 hp1).support) : r ≤ k := by
  refine Nat.le_of_not_lt fun hlt ↦ ?_
  exact (PMF.mem_support_iff _ _).1 hr (binomialCountPMF_apply_of_gt hlt p hp0 hp1)

/-- Repaired single-batch Step 2+3 reservoir transition (`tex/myalgo.tex:30-45`,
`tex/contribution.tex:76-130`): draw `r ~ Binomial(k, p)`, a uniform `r`-subset `E` of slots
to remove, and `r` independent patterns `w ~ sampleMulti`, then replace slots in `E`. -/
noncomputable def rpsStepBinomial [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (S : Fin k → ℕ × Pattern ι) : PMF (Fin k → ℕ × Pattern ι) :=
  (binomialCountPMF k p hp0 hp1).bindOnSupport fun r hr ↦
    (uniformSubset k r (le_of_mem_support_binomialCountPMF hr)).bind fun E ↦
      (sampleMulti m B hpos r).bind fun w ↦
        PMF.pure (replaceSlots k i S E w)

theorem rpsStepBinomial_def [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (S : Fin k → ℕ × Pattern ι) :
    rpsStepBinomial m B hpos k p hp0 hp1 i S =
      (binomialCountPMF k p hp0 hp1).bindOnSupport fun r hr ↦
        (uniformSubset k r (le_of_mem_support_binomialCountPMF hr)).bind fun E ↦
          (sampleMulti m B hpos r).bind fun w ↦
            PMF.pure (replaceSlots k i S E w) := by
  rw [rpsStepBinomial]

/-- Boolean Bernoulli(`p`) probability mass function on `Bool`. -/
noncomputable def bernoulliBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun accept : Bool ↦ ENNReal.ofReal (if accept then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]
    norm_num)

@[simp]
theorem bernoulliBoolPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (accept : Bool) :
    bernoulliBoolPMF p hp0 hp1 accept = ENNReal.ofReal (if accept then p else 1 - p) := by
  rw [bernoulliBoolPMF, PMF.ofFintype_apply]

/-- Single-slot Bernoulli(`p`) replacement kernel: with probability `p`, replace slot `s` by
`(i, φ)` with `φ ~ q`; otherwise retain `s` (`tex/contribution.tex:76-82`). -/
noncomputable def slotUpdate (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : PMF (Pattern ι))
    (i : ℕ) (s : ℕ × Pattern ι) : PMF (ℕ × Pattern ι) :=
  (bernoulliBoolPMF p hp0 hp1).bind fun accept ↦
    if accept then q.map (i, ·) else PMF.pure s

theorem slotUpdate_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : PMF (Pattern ι))
    (i : ℕ) (s : ℕ × Pattern ι) :
    slotUpdate p hp0 hp1 q i s =
      (bernoulliBoolPMF p hp0 hp1).bind fun accept ↦
        if accept then q.map (i, ·) else PMF.pure s := by
  rw [slotUpdate]

private lemma map_pair_apply (q : PMF (Pattern ι)) (i : ℕ) (s' : ℕ × Pattern ι) :
    (q.map (i, ·)) s' = if s'.1 = i then q s'.2 else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases h1 : s'.1 = i
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h1 hne), tsum_eq_single s'.2]
    · exact ite_eq_left (Prod.ext h1 rfl : s' = (i, s'.2))
    · intro φ hne
      split_ifs with heq
      · exact absurd (congrArg Prod.snd heq).symm hne
      · rfl
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h1), tsum_eq_zero_iff]
    intro φ
    split_ifs with heq
    · exact absurd (congrArg Prod.fst heq) h1
    · rfl

@[simp]
theorem slotUpdate_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : PMF (Pattern ι))
    (i : ℕ) (s s' : ℕ × Pattern ι) [Decidable (s' = s)] :
    slotUpdate p hp0 hp1 q i s s' =
      ENNReal.ofReal p * (if s'.1 = i then q s'.2 else 0) +
        ENNReal.ofReal (1 - p) * (if s' = s then 1 else 0) := by
  classical
  rw [slotUpdate_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [bernoulliBoolPMF_apply, ↓reduceIte, Bool.false_eq_true, map_pair_apply,
    PMF.pure_apply]
  congr 2
  split_ifs <;> rfl

theorem slotUpdate_zero (q : PMF (Pattern ι)) (i : ℕ) (s : ℕ × Pattern ι) :
    slotUpdate 0 le_rfl zero_le_one q i s = PMF.pure s := by
  classical
  ext s'
  rw [slotUpdate_apply, PMF.pure_apply]
  simp only [ENNReal.ofReal_zero, zero_mul, sub_zero, ENNReal.ofReal_one, one_mul, zero_add]
  split_ifs <;> rfl

theorem slotUpdate_one (q : PMF (Pattern ι)) (i : ℕ) (s : ℕ × Pattern ι) :
    slotUpdate 1 zero_le_one le_rfl q i s = q.map (i, ·) := by
  classical
  ext s'
  rw [slotUpdate_apply, map_pair_apply]
  simp

private def slotSupport [DecidableEq ι] (B : Batch ι) (i : ℕ) (s : ℕ × Pattern ι) :
    Finset (ℕ × Pattern ι) :=
  insert s (B.patterns.image (i, ·))

private lemma slotUpdate_eq_zero_of_notMem_slotSupport [DecidableEq ι] (m : NormUtility)
    (B : Batch ι) (hpos : 0 < batchWeight m B) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) {s s' : ℕ × Pattern ι} (hs' : s' ∉ slotSupport B i s) :
    slotUpdate p hp0 hp1 (sampleOne m B hpos) i s s' = 0 := by
  simp only [slotSupport, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hs'
  rw [slotUpdate_apply]
  have hne : s' ≠ s := hs'.1
  have hfirst : (if s'.1 = i then sampleOne m B hpos s'.2 else 0) = 0 := by
    split_ifs with h1
    · refine sampleOne_eq_zero_of_notMem_patterns m B hpos fun hmem ↦ ?_
      exact hs'.2 s'.2 hmem (Prod.ext h1.symm rfl : (i, s'.2) = s')
    · rfl
  rw [hfirst, mul_zero, zero_add]
  split_ifs with heq
  · exact absurd heq hne
  · exact mul_zero _

private lemma sum_slotSupport_slotUpdate_eq_one [DecidableEq ι] (m : NormUtility)
    (B : Batch ι) (hpos : 0 < batchWeight m B) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (s : ℕ × Pattern ι) :
    ∑ s' ∈ slotSupport B i s, slotUpdate p hp0 hp1 (sampleOne m B hpos) i s s' = 1 := by
  have htsum :
      ∑' s' : ℕ × Pattern ι, slotUpdate p hp0 hp1 (sampleOne m B hpos) i s s' =
        ∑ s' ∈ slotSupport B i s, slotUpdate p hp0 hp1 (sampleOne m B hpos) i s s' :=
    tsum_eq_sum fun _ hs' ↦ slotUpdate_eq_zero_of_notMem_slotSupport m B hpos p hp0 hp1 i hs'
  rw [← htsum, PMF.tsum_coe]

/-- Independent slotwise Bernoulli(`p`) reservoir transition across all `k` slots
(`tex/contribution.tex:76-82`). -/
noncomputable def rpsStepSlotwise [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (S : Fin k → ℕ × Pattern ι) : PMF (Fin k → ℕ × Pattern ι) :=
  PMF.ofFinset
    (fun S' ↦ ∏ j : Fin k, slotUpdate p hp0 hp1 (sampleOne m B hpos) i (S j) (S' j))
    (Fintype.piFinset fun j : Fin k ↦ slotSupport B i (S j))
    (by
      rw [← Finset.prod_univ_sum]
      exact Finset.prod_eq_one fun j _ ↦
        sum_slotSupport_slotUpdate_eq_one m B hpos p hp0 hp1 i (S j))
    (by
      intro S' hS'
      simp only [Fintype.mem_piFinset, not_forall] at hS'
      obtain ⟨j, hj⟩ := hS'
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (slotUpdate_eq_zero_of_notMem_slotSupport m B hpos p hp0 hp1 i hj))

@[simp]
theorem rpsStepSlotwise_apply [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (S S' : Fin k → ℕ × Pattern ι) :
    rpsStepSlotwise m B hpos k p hp0 hp1 i S S' =
      ∏ j : Fin k, slotUpdate p hp0 hp1 (sampleOne m B hpos) i (S j) (S' j) := by
  rw [rpsStepSlotwise, PMF.ofFinset_apply]

end TransitionOperators

section TransitionEquivalence

variable {ι : Type*}

private lemma bind_sampleMulti_replaceSlots_apply [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (k i : ℕ) (S S' : Fin k → ℕ × Pattern ι)
    {r : ℕ} (E : SubsetOfCard k r) :
    ((sampleMulti m B hpos r).bind fun w ↦ PMF.pure (replaceSlots k i S E w)) S' =
      if (∀ j ∈ E.1, (S' j).1 = i) ∧ (∀ j ∉ E.1, S' j = S j) then
        ∏ j ∈ E.1, sampleOne m B hpos (S' j).2
      else 0 := by
  classical
  rw [PMF.bind_apply]
  let w₀ : Fin r → Pattern ι := fun t ↦ (S' (E.1.orderIsoOfFin E.2 t).1).2
  by_cases hcond : (∀ j ∈ E.1, (S' j).1 = i) ∧ (∀ j ∉ E.1, S' j = S j)
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hcond hne), tsum_eq_single w₀]
    · have hS'eq : S' = replaceSlots k i S E w₀ := eq_replaceSlots_iff.2 ⟨hcond.1, hcond.2, rfl⟩
      rw [PMF.pure_apply, ite_eq_left hS'eq, mul_one, sampleMulti_apply]
      calc
        (∏ t : Fin r, sampleOne m B hpos (w₀ t))
          = ∏ x : E.1, sampleOne m B hpos (S' x.1).2 :=
            Fintype.prod_equiv (E.1.orderIsoOfFin E.2).toEquiv _ _ fun _ ↦ rfl
        _ = ∏ j ∈ E.1, sampleOne m B hpos (S' j).2 :=
            Finset.prod_coe_sort E.1 fun j ↦ sampleOne m B hpos (S' j).2
    · intro w hne
      rw [PMF.pure_apply]
      split_ifs with heq
      · exact absurd (eq_replaceSlots_iff.1 heq).2.2 hne
      · rw [mul_zero]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hcond), tsum_eq_zero_iff]
    intro w
    rw [PMF.pure_apply]
    split_ifs with heq
    · have hparts := eq_replaceSlots_iff.1 heq
      exact absurd ⟨hparts.1, hparts.2.1⟩ hcond
    · rw [mul_zero]

private lemma rpsStepSlotwise_apply_expanded [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (S S' : Fin k → ℕ × Pattern ι) :
    rpsStepSlotwise m B hpos k p hp0 hp1 i S S' =
      ∑ r ∈ Finset.Iic k,
        ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ (k - r) *
          ∑ E ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
            if (∀ j ∈ E, (S' j).1 = i) ∧ (∀ j ∉ E, S' j = S j) then
              ∏ j ∈ E, sampleOne m B hpos (S' j).2
            else 0 := by
  rw [rpsStepSlotwise_apply]
  have hslot :
      (∏ j : Fin k, slotUpdate p hp0 hp1 (sampleOne m B hpos) i (S j) (S' j)) =
        ∏ j ∈ (Finset.univ : Finset (Fin k)),
          (ENNReal.ofReal p * (if (S' j).1 = i then sampleOne m B hpos (S' j).2 else 0) +
            ENNReal.ofReal (1 - p) * (if S' j = S j then 1 else 0)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact slotUpdate_apply p hp0 hp1 (sampleOne m B hpos) i (S j) (S' j)
  rw [hslot, Finset.prod_add]
  have hterm : ∀ E ∈ (Finset.univ : Finset (Fin k)).powerset,
      (∏ j ∈ E, ENNReal.ofReal p *
          (if (S' j).1 = i then sampleOne m B hpos (S' j).2 else 0)) *
        (∏ j ∈ Finset.univ \ E,
          ENNReal.ofReal (1 - p) * (if S' j = S j then 1 else 0)) =
      ENNReal.ofReal p ^ E.card * ENNReal.ofReal (1 - p) ^ (k - E.card) *
        if (∀ j ∈ E, (S' j).1 = i) ∧ (∀ j ∉ E, S' j = S j) then
          ∏ j ∈ E, sampleOne m B hpos (S' j).2
        else 0 := by
    intro E _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.univ \ E).card = k - E.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hleft :
        (∏ j ∈ E, if (S' j).1 = i then sampleOne m B hpos (S' j).2 else 0) =
          if ∀ j ∈ E, (S' j).1 = i then ∏ j ∈ E, sampleOne m B hpos (S' j).2 else 0 := by
      by_cases h1 : ∀ j ∈ E, (S' j).1 = i
      · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h1 hne)]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [h1 j hj]
      · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne h1)]
        push Not at h1
        obtain ⟨j, hjE, hjne⟩ := h1
        exact Finset.prod_eq_zero hjE (by simp [hjne])
    have hright :
        (∏ j ∈ Finset.univ \ E, if S' j = S j then (1 : ENNReal) else 0) =
          if ∀ j ∉ E, S' j = S j then 1 else 0 := by
      by_cases h2 : ∀ j ∉ E, S' j = S j
      · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h2 hne)]
        refine Finset.prod_eq_one fun j hj ↦ ?_
        simp [h2 j (Finset.mem_sdiff.1 hj).2]
      · rw [ite_eq_right_iff.mpr (fun hne ↦ absurd hne h2)]
        push Not at h2
        obtain ⟨j, hjnot, hjne⟩ := h2
        exact Finset.prod_eq_zero (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjnot⟩) (by simp [hjne])
    rw [hcard, hleft, hright]
    split_ifs <;> first | tauto | ring
  rw [Finset.sum_congr rfl hterm]
  have hmaps :
      ∀ E ∈ (Finset.univ : Finset (Fin k)).powerset, Finset.card E ∈ Finset.Iic k := by
    intro E _
    rw [Finset.mem_Iic]
    exact E.card_le_univ.trans_eq (Fintype.card_fin k)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib :
      (Finset.univ : Finset (Fin k)).powerset.filter (fun E ↦ E.card = r) =
        Finset.powersetCard r (Finset.univ : Finset (Fin k)) := by
    rw [Finset.powersetCard_eq_filter]
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [(Finset.mem_powersetCard.1 hE).2]

/-- Exact equivalence between the binomial-count uniform-subset reservoir transition and
independent per-slot Bernoulli(`p`) updates (`tex/myalgo.tex:30-45`,
`tex/contribution.tex:76-130`). -/
theorem rpsStepBinomial_eq_slotwise [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (S : Fin k → ℕ × Pattern ι) :
    rpsStepBinomial m B hpos k p hp0 hp1 i S = rpsStepSlotwise m B hpos k p hp0 hp1 i S := by
  ext S'
  rw [rpsStepBinomial_def, PMF.bindOnSupport_apply,
    rpsStepSlotwise_apply_expanded m B hpos k p hp0 hp1 i S S']
  have htsum :
      (∑' r : ℕ, binomialCountPMF k p hp0 hp1 r *
          if hr : binomialCountPMF k p hp0 hp1 r = 0 then 0
          else
            ((uniformSubset k r
              (le_of_mem_support_binomialCountPMF ((PMF.mem_support_iff _ r).2 hr))).bind
              fun E ↦ (sampleMulti m B hpos r).bind fun w ↦
                PMF.pure (replaceSlots k i S E w)) S') =
        ∑ r ∈ Finset.Iic k,
          binomialCountPMF k p hp0 hp1 r *
            if hr : binomialCountPMF k p hp0 hp1 r = 0 then 0
            else
              ((uniformSubset k r
                (le_of_mem_support_binomialCountPMF ((PMF.mem_support_iff _ r).2 hr))).bind
                fun E ↦ (sampleMulti m B hpos r).bind fun w ↦
                  PMF.pure (replaceSlots k i S E w)) S' := by
    refine tsum_eq_sum fun r hr ↦ ?_
    have hgt : k < r := by simpa [Finset.mem_Iic] using hr
    have hzr : binomialCountPMF k p hp0 hp1 r = 0 := binomialCountPMF_apply_of_gt hgt p hp0 hp1
    rw [dite_eq_left hzr, mul_zero]
  rw [htsum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ k := Finset.mem_Iic.1 hr
  have hbin :
      binomialCountPMF k p hp0 hp1 r =
        (k.choose r : ENNReal) * ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ (k - r) := by
    rw [binomialCountPMF_apply,
      ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 r)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hp0 r, ENNReal.ofReal_pow (sub_nonneg.2 hp1) (k - r)]
  by_cases hzero : binomialCountPMF k p hp0 hp1 r = 0
  · have hprob : ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ (k - r) = 0 := by
      have hbin0 := hzero
      rw [hbin, mul_assoc, mul_eq_zero] at hbin0
      rcases hbin0 with hch | hpprod
      · exact absurd hch (Nat.cast_ne_zero.2 (Nat.choose_pos hrle).ne')
      · exact hpprod
    rw [dite_eq_left hzero, mul_zero, hprob, zero_mul]
  · rw [dite_eq_right hzero, PMF.bind_apply, tsum_fintype]
    have hinner :
        (∑ E : SubsetOfCard k r,
            uniformSubset k r
              (le_of_mem_support_binomialCountPMF ((PMF.mem_support_iff _ r).2 hzero)) E *
              ((sampleMulti m B hpos r).bind fun w ↦ PMF.pure (replaceSlots k i S E w)) S') =
          ENNReal.ofReal ((k.choose r : ℝ)⁻¹) *
            ∑ E ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
              if (∀ j ∈ E, (S' j).1 = i) ∧ (∀ j ∉ E, S' j = S j) then
                ∏ j ∈ E, sampleOne m B hpos (S' j).2
              else 0 := by
      have hterm : ∀ E : SubsetOfCard k r,
          uniformSubset k r
            (le_of_mem_support_binomialCountPMF ((PMF.mem_support_iff _ r).2 hzero)) E *
            ((sampleMulti m B hpos r).bind fun w ↦ PMF.pure (replaceSlots k i S E w)) S' =
          ENNReal.ofReal ((k.choose r : ℝ)⁻¹) *
            if (∀ j ∈ E.1, (S' j).1 = i) ∧ (∀ j ∉ E.1, S' j = S j) then
              ∏ j ∈ E.1, sampleOne m B hpos (S' j).2
            else 0 := fun E ↦ by
        rw [uniformSubset_apply, bind_sampleMulti_replaceSlots_apply]
      rw [Finset.sum_congr rfl fun E _ ↦ hterm E, ← Finset.mul_sum]
      congr 1
      refine (Finset.sum_subtype (Finset.powersetCard r (Finset.univ : Finset (Fin k)))
        (fun E ↦ by simp [Finset.mem_powersetCard]) fun E ↦
          if (∀ j ∈ E, (S' j).1 = i) ∧ (∀ j ∉ E, S' j = S j) then
            ∏ j ∈ E, sampleOne m B hpos (S' j).2
          else 0).symm
    rw [hinner, hbin, ← mul_assoc]
    congr 1
    have hpos_ch : (0 : ℝ) < (k.choose r : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hrle)
    have hne : (k.choose r : ENNReal) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrle).ne'
    have htop : (k.choose r : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.ofReal_inv_of_pos hpos_ch, ENNReal.ofReal_natCast]
    calc
      (k.choose r : ENNReal) * ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ (k - r) *
          (k.choose r : ENNReal)⁻¹
        = (k.choose r : ENNReal) * (k.choose r : ENNReal)⁻¹ *
            (ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ (k - r)) := by ring
      _ = ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ (k - r) := by
          rw [ENNReal.mul_inv_cancel hne htop, one_mul]

/-- Exact single-slot marginal of `rpsStepBinomial`: projecting to any reservoir coordinate
`j : Fin k` yields `slotUpdate p hp0 hp1 (sampleOne m B hpos) i (S j)`
(`tex/contribution.tex:76-82`). -/
theorem rpsStepBinomial_coord_marginal [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : ℕ) (S : Fin k → ℕ × Pattern ι) (j : Fin k) :
    (rpsStepBinomial m B hpos k p hp0 hp1 i S).map (fun S' ↦ S' j) =
      slotUpdate p hp0 hp1 (sampleOne m B hpos) i (S j) := by
  classical
  rw [rpsStepBinomial_eq_slotwise]
  ext s
  let T : Finset (Fin k → ℕ × Pattern ι) :=
    Fintype.piFinset fun j' : Fin k ↦ slotSupport B i (S j')
  rw [PMF.map_apply, tsum_eq_sum (s := T)]
  · let q (j' : Fin k) (x : ℕ × Pattern ι) : ENNReal :=
      slotUpdate p hp0 hp1 (sampleOne m B hpos) i (S j') x
    let g (j' : Fin k) (x : ℕ × Pattern ι) : ENNReal :=
      if j' = j then (if x = s then q j' x else 0) else q j' x
    have hmain :
        (∑ S' ∈ T, if s = S' j then rpsStepSlotwise m B hpos k p hp0 hp1 i S S' else 0) =
          q j s := by
      calc
        (∑ S' ∈ T, if s = S' j then rpsStepSlotwise m B hpos k p hp0 hp1 i S S' else 0)
          = ∑ S' ∈ T, ∏ j' : Fin k, g j' (S' j') := by
            refine Finset.sum_congr rfl fun S' _ ↦ ?_
            rw [rpsStepSlotwise_apply]
            by_cases hs : s = S' j
            · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hs hne)]
              refine Finset.prod_congr rfl fun j' _ ↦ ?_
              dsimp only [g, q]
              split_ifs with hj' hx
              · rfl
              · exact absurd ((congrArg S' hj').trans hs.symm) hx
              · rfl
            · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hs)]
              refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
              dsimp only [g]
              simp [Ne.symm hs]
        _ = ∏ j' : Fin k, ∑ x ∈ slotSupport B i (S j'), g j' x := (Finset.prod_univ_sum _ _).symm
        _ = ∑ x ∈ slotSupport B i (S j), g j x := by
            refine Finset.prod_eq_single j ?_ ?_
            · intro j' _ hj'
              have hsimp :
                  (∑ x ∈ slotSupport B i (S j'), g j' x) =
                    ∑ x ∈ slotSupport B i (S j'), q j' x := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                simp [g, hj']
              rw [hsimp]
              exact sum_slotSupport_slotUpdate_eq_one m B hpos p hp0 hp1 i (S j')
            · intro hjnot
              exact absurd (Finset.mem_univ j) hjnot
        _ = ∑ x ∈ slotSupport B i (S j), if x = s then q j x else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [g]
        _ = if s ∈ slotSupport B i (S j) then q j s else 0 := Finset.sum_ite_eq' _ _ _
        _ = q j s := by
            split_ifs with hmem
            · rfl
            · exact (slotUpdate_eq_zero_of_notMem_slotSupport m B hpos p hp0 hp1 i hmem).symm
    convert hmain
  · intro S' hS'
    simp only [T, Fintype.mem_piFinset, not_forall] at hS'
    obtain ⟨j', hj'⟩ := hS'
    have hzero : rpsStepSlotwise m B hpos k p hp0 hp1 i S S' = 0 := by
      rw [rpsStepSlotwise_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j')
        (slotUpdate_eq_zero_of_notMem_slotSupport m B hpos p hp0 hp1 i hj')
    simp [hzero]

end TransitionEquivalence

end Papers.arxiv_2411_00074
