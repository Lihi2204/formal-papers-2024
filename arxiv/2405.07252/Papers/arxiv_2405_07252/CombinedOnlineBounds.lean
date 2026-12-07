module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v2),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07252.CombinedOnline
public import Papers.arxiv_2405_07252.RegretBounds

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Regret Bounds for Combined Batch and Online Learning

Formalization of Section V-A-2 (`Bounding the Min-Max Regret`, `main.tex:705-743`) of
`arXiv:2405.07252v2`:
* I.i.d. product sequence models `iidModel` and single-letter divergence `singleDiv` /
  `singleSetDiv` / `iidEpsShell` (`main.tex:708,714`);
* Chain rules `combPriorCondMutualInfo_eq_sum_priorCondMutualInfo` (`main.tex:749-750`) and
  `combCondKLDivModel_iidModel` (`main.tex:730-736`), giving `minimaxCombRegret_iid_le_avg_batch`;
* Theorem 5 (`\label{thmCombinedSettingBounds}`, `main.tex:707-743`) both at finite horizons
  (`thmCombinedSettingBounds_finite`) and asymptotically uniformly over $L \ge 1$
  (`thmCombinedSettingBounds`).

## Source correspondence

* Section V-A-2 (`main.tex:705-743`): `iidModel`, `iidModelClass`, `singleDiv`, `singleSetDiv`,
  `iidEpsShell`, `combSlicePrefix`, `combSlice`,
  `combPriorCondMutualInfo_eq_sum_priorCondMutualInfo`, `combCondKLDivModel_iidModel`,
  `minimaxCombRegret_iid_le_avg_batch`, `thmCombinedSettingBounds_finite`,
  `thmCombinedSettingBounds`.

## Formalization Notes

None in Section V-A-2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2405_07252

section IidModels

variable {Y : Type*}

/-- Product i.i.d. sequence distribution $P_\theta(y^M) = \prod_{t=1}^M q_\theta(y_t)$ induced by
a single-letter distribution $q_\theta \in \mathrm{PMF}(Y)$ (`main.tex:708,730`). -/
@[expose] def iidModel [Fintype Y] (M : ℕ) (q : PMF Y) : PMF (Fin M → Y) :=
  PMF.ofFintype (fun y : Fin M → Y ↦ ∏ i : Fin M, q (y i)) (by
    rw [← Fintype.prod_sum (fun (_ : Fin M) (b : Y) ↦ q b)]
    simp_rw [(tsum_fintype _).symm.trans q.tsum_coe]; simp)

lemma iidModel_apply [Fintype Y] (M : ℕ) (q : PMF Y) (y : Fin M → Y) :
    iidModel M q y = ∏ i : Fin M, q (y i) := by
  simp [iidModel]

lemma iidModel_injective [Fintype Y] {M : ℕ} (hM : 1 ≤ M) :
    Function.Injective (iidModel (Y := Y) M) := by
  intro q₁ q₂ h; ext z
  have hz := congrArg (fun P : PMF (Fin M → Y) ↦ (P (fun _ ↦ z)).toReal) h
  simp only [iidModel_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow] at hz
  have hreal : (q₁ z).toReal = (q₂ z).toReal := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pow_lt_pow_left₀ hlt ENNReal.toReal_nonneg (Nat.ne_of_gt hM)).ne hz
    · exact (pow_lt_pow_left₀ hlt ENNReal.toReal_nonneg (Nat.ne_of_gt hM)).ne hz.symm
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hreal

/-- Image of a single-letter model class $S \subseteq \mathrm{PMF}(Y)$ as i.i.d. sequence models
on `Fin M → Y`. -/
@[expose] def iidModelClass [Fintype Y] (M : ℕ) (S : Set (PMF Y)) : Set (PMF (Fin M → Y)) :=
  iidModel M '' S

lemma iidModelClass_def [Fintype Y] (M : ℕ) (S : Set (PMF Y)) :
    iidModelClass M S = iidModel M '' S := rfl

lemma iidModelClass_mono [Fintype Y] (M : ℕ) {S₁ S₂ : Set (PMF Y)} (h : S₁ ⊆ S₂) :
    iidModelClass M S₁ ⊆ iidModelClass M S₂ := Set.image_mono h

lemma iidModelClass_nonempty [Fintype Y] (M : ℕ) {S : Set (PMF Y)} (hS : S.Nonempty) :
    (iidModelClass M S).Nonempty := hS.image _

/-- Single-letter KL divergence $D(q_\phi \Vert q_\theta)$ between distributions on $Y$. -/
@[expose] def singleDiv (q₁ q₂ : PMF Y) : ℝ≥0∞ :=
  @klDiv Y ⊤ (@PMF.toMeasure Y ⊤ q₁) (@PMF.toMeasure Y ⊤ q₂)

lemma singleDiv_def (q₁ q₂ : PMF Y) :
    singleDiv q₁ q₂ = @klDiv Y ⊤ (@PMF.toMeasure Y ⊤ q₁) (@PMF.toMeasure Y ⊤ q₂) := rfl

@[simp] lemma singleDiv_self (q : PMF Y) : singleDiv q q = 0 := by
  let m : MeasurableSpace Y := ⊤
  exact @klDiv_self Y m (@PMF.toMeasure Y m q) _

/-- Single-letter set KL divergence $D_c(q_\phi \Vert \Theta_1) = \inf_{q_\theta \in \Theta_1}
D(q_\phi \Vert q_\theta)$ (`main.tex:714`). -/
@[expose] def singleSetDiv (q : PMF Y) (S : Set (PMF Y)) : ℝ≥0∞ :=
  ⨅ q' ∈ S, singleDiv q q'

lemma singleSetDiv_def (q : PMF Y) (S : Set (PMF Y)) :
    singleSetDiv q S = ⨅ q' ∈ S, singleDiv q q' := rfl

/-- Single-letter i.i.d. $\epsilon$-shell $\{q_\phi^M : q_\phi \in \Phi_1, D(q_\phi \Vert \Theta_1)
< \epsilon\}$ (`main.tex:714`). -/
@[expose] def iidEpsShell [Fintype Y] (M : ℕ) (Θ₁ Φ₁ : Set (PMF Y)) (ε : ℝ) :
    Set (PMF (Fin M → Y)) :=
  iidModelClass M {q ∈ Φ₁ | singleSetDiv q Θ₁ < ENNReal.ofReal ε}

lemma iidEpsShell_def [Fintype Y] (M : ℕ) (Θ₁ Φ₁ : Set (PMF Y)) (ε : ℝ) :
    iidEpsShell M Θ₁ Φ₁ ε =
      iidModelClass M {q ∈ Φ₁ | singleSetDiv q Θ₁ < ENNReal.ofReal ε} := rfl

/-- Evaluation of `iidModel` on a snoc sequence `snocSeq hM u z`. -/
lemma iidModel_snocSeq [Fintype Y] {M : ℕ} (hM : 1 ≤ M) (q : PMF Y)
    (u : Fin (M - 1) → Y) (z : Y) :
    iidModel M q (snocSeq hM u z) = (∏ i : Fin (M - 1), q (u i)) * q z := by
  rw [iidModel_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨M - 1, by omega⟩),
    mul_comm]
  have hlast : q (snocSeq hM u z ⟨M - 1, by omega⟩) = q z := by simp [snocSeq_def]
  rw [hlast]
  refine congrArg (· * q z) ?_
  symm
  refine Finset.prod_bij (fun (i : Fin (M - 1)) _ ↦ (⟨i.1, by omega⟩ : Fin M))
    (fun i _ ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b hb ↦ ⟨⟨b.1, by
      have hne := (Finset.mem_erase.mp hb).1
      have hne' : b.1 ≠ M - 1 := fun h ↦ hne (Fin.ext h)
      have := b.2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ by simp [snocSeq_def, i.2])

/-- Prefix marginal of an i.i.d. model `iidModel M q`. -/
lemma prefixPMF_iidModel [Fintype Y] {M : ℕ} (hM : 1 ≤ M) (q : PMF Y)
    (u : Fin (M - 1) → Y) :
    prefixPMF hM (iidModel M q) u = ∏ i : Fin (M - 1), q (u i) := by
  rw [prefixPMF_apply_eq_sum]
  simp_rw [iidModel_snocSeq hM q u, ← Finset.mul_sum,
    (tsum_fintype _).symm.trans q.tsum_coe, mul_one]

private lemma iidModel_combJoin [Fintype Y] (N L : ℕ) (q : PMF Y)
    (u : Fin N → Y) (v : Fin L → Y) :
    iidModel (N + L) q (combJoin N L u v) =
      (∏ i : Fin N, q (u i)) * (∏ j : Fin L, q (v j)) := by
  rw [iidModel_apply, Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  · simp [combJoin_def]
  · simp [combJoin_def]

private lemma combPrefixPMF_iidModel [Fintype Y] (N L : ℕ) (q : PMF Y) (u : Fin N → Y) :
    combPrefixPMF N L (iidModel (N + L) q) u = ∏ i : Fin N, q (u i) := by
  rw [combPrefixPMF_apply_eq_sum]
  simp_rw [iidModel_combJoin N L q u, ← Finset.mul_sum]
  have hsum : ∑ v : Fin L → Y, ∏ j : Fin L, q (v j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin L) (b : Y) ↦ q b)]
    simp_rw [(tsum_fintype _).symm.trans q.tsum_coe]; simp
  rw [hsum, mul_one]

/-- Conditional predictive kernel of `iidModel M q` equals `(q z).toReal` on nonzero prefixes. -/
lemma toReal_modelCondKernel_iidModel_of_prefix_ne_zero [Fintype Y] [Nonempty Y]
    {M : ℕ} (hM : 1 ≤ M) (q : PMF Y) {u : Fin (M - 1) → Y}
    (hu : prefixPMF hM (iidModel M q) u ≠ 0) (z : Y) :
    (modelCondKernel hM (iidModel M q) u z).toReal = (q z).toReal := by
  rw [toReal_modelCondKernel_of_prefix_ne_zero hM hu, condProb_def, batchPrefix_snocSeq,
    iidModel_snocSeq hM q u z, prefixPMF_iidModel hM q u, ENNReal.toReal_mul]
  have hpre : (∏ i : Fin (M - 1), q (u i)).toReal ≠ 0 := by
    rw [← prefixPMF_iidModel hM q u]
    exact (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _)).ne'
  exact mul_div_cancel_left₀ _ hpre

private lemma toReal_combModelCondKernel_iidModel_of_prefix_ne_zero [Fintype Y] [Nonempty Y]
    (N L : ℕ) (q : PMF Y) {u : Fin N → Y}
    (hu : combPrefixPMF N L (iidModel (N + L) q) u ≠ 0) (v : Fin L → Y) :
    (combModelCondKernel N L (iidModel (N + L) q) u v).toReal =
      ∏ j : Fin L, (q (v j)).toReal := by
  rw [toReal_combModelCondKernel_of_prefix_ne_zero N L hu, combCondProb_def,
    combPrefix_combJoin, iidModel_combJoin N L q u v, combPrefixPMF_iidModel N L q u,
    ENNReal.toReal_mul]
  have hpre : (∏ i : Fin N, q (u i)).toReal ≠ 0 := by
    rw [← combPrefixPMF_iidModel N L q u]
    exact (ENNReal.toReal_pos hu (PMF.apply_ne_top _ _)).ne'
  rw [mul_div_cancel_left₀ _ hpre, ENNReal.toReal_prod]

end IidModels

section SliceMarginals

variable {Y : Type*}

private def prefixProj (N L m : ℕ) (_hm : m ≤ L) (y : Fin (N + L) → Y) : Fin (N + m) → Y :=
  fun i ↦ y ⟨i.1, by omega⟩

private def prefixMarginal (N L m : ℕ) (hm : m ≤ L) (P : PMF (Fin (N + L) → Y)) :
    PMF (Fin (N + m) → Y) :=
  P.map (prefixProj N L m hm)

/-- Prefix coordinate projection $y^{N+L} \mapsto y^{N+k+1}$ for step $k \in \{0, \dots, L-1\}$. -/
@[expose] def combSlicePrefix (N L : ℕ) (k : Fin L) (y : Fin (N + L) → Y) :
    Fin (N + k.1 + 1) → Y :=
  fun i ↦ y ⟨i.1, by omega⟩

lemma combSlicePrefix_def (N L : ℕ) (k : Fin L) (y : Fin (N + L) → Y) :
    combSlicePrefix N L k y = fun i ↦ y ⟨i.1, by omega⟩ := rfl

@[simp] lemma combSlicePrefix_apply (N L : ℕ) (k : Fin L) (y : Fin (N + L) → Y)
    (i : Fin (N + k.1 + 1)) :
    combSlicePrefix N L k y i = y ⟨i.1, by omega⟩ := rfl

/-- Prefix marginal $P(Y^{N+k+1})$ of a combined model $P \in \mathrm{PMF}(Y^{N+L})$. -/
@[expose] def combSlice (N L : ℕ) (k : Fin L) (P : PMF (Fin (N + L) → Y)) :
    PMF (Fin (N + k.1 + 1) → Y) :=
  P.map (combSlicePrefix N L k)

lemma combSlice_def (N L : ℕ) (k : Fin L) (P : PMF (Fin (N + L) → Y)) :
    combSlice N L k P = P.map (combSlicePrefix N L k) := rfl

private lemma pmf_map_apply_ne_zero {α β : Type*} (f : α → β) {P : PMF α} {x : α} (hx : P x ≠ 0) :
    P.map f (f x) ≠ 0 := by
  classical
  rw [PMF.map_apply]; intro h0
  have hz := tsum_eq_zero_iff.mp h0 x; rw [ite_eq_left rfl] at hz; exact hx hz

private lemma prefixPMF_combSlice (N L : ℕ) (k : Fin L) (P : PMF (Fin (N + L) → Y)) :
    prefixPMF (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P) =
      prefixMarginal N L k.1 (by omega) P := by
  rw [prefixPMF_def, combSlice_def, PMF.map_comp]; rfl

private lemma prefixMarginal_zero (N L : ℕ) (P : PMF (Fin (N + L) → Y)) :
    prefixMarginal N L 0 (Nat.zero_le L) P = combPrefixPMF N L P := by
  rw [prefixMarginal, combPrefixPMF_def]; rfl

private lemma prefixMarginal_eq_self (N L : ℕ) (P : PMF (Fin (N + L) → Y)) :
    prefixMarginal N L L (le_refl L) P = P := by
  rw [prefixMarginal, show prefixProj N L L (le_refl L) = id from rfl, PMF.map_id]

private lemma sum_combSlice_eq_sum_univ [Fintype Y] (N L : ℕ) (k : Fin L)
    (P : PMF (Fin (N + L) → Y)) (f : (Fin (N + k.1 + 1) → Y) → ℝ) :
    ∑ y : Fin (N + L) → Y, (P y).toReal * f (combSlicePrefix N L k y) =
      ∑ z : Fin (N + k.1 + 1) → Y, (combSlice N L k P z).toReal * f z := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := combSlicePrefix N L k) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hinner : ∑ y ∈ Finset.univ.filter (fun y ↦ combSlicePrefix N L k y = z),
      (P y).toReal * f (combSlicePrefix N L k y) =
      (∑ y ∈ Finset.univ.filter (fun y ↦ combSlicePrefix N L k y = z), (P y).toReal) * f z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
  rw [hinner]; congr 1
  rw [combSlice_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ ↦ by
    split_ifs <;> [exact PMF.apply_ne_top _ _; simp]), Finset.sum_filter]
  exact Finset.sum_congr rfl fun y _ ↦ by
    by_cases hy : combSlicePrefix N L k y = z
    · simp [hy]
    · simp [hy, Ne.symm hy]

/-- Prefix slicing `combSlice` sends an i.i.d. sequence model `iidModel (N + L) q` to
`iidModel (N + k + 1) q`. -/
lemma combSlice_iidModel [Fintype Y] (N L : ℕ) (k : Fin L) (q : PMF Y) :
    combSlice N L k (iidModel (N + L) q) = iidModel (N + k.1 + 1) q := by
  classical
  let m : ℕ := L - k.1 - 1
  let eIdx : Fin (N + L) ≃ Fin ((N + k.1 + 1) + m) := finCongr (by omega)
  let e : (Fin (N + L) → Y) ≃ (Fin (N + k.1 + 1) → Y) × (Fin m → Y) :=
    { toFun := fun y ↦ (combSlicePrefix N L k y, fun j ↦ y ⟨N + k.1 + 1 + j.1, by omega⟩)
      invFun := fun p t ↦ if ht : t.1 < N + k.1 + 1 then p.1 ⟨t.1, ht⟩
        else p.2 ⟨t.1 - (N + k.1 + 1), by omega⟩
      left_inv := fun y ↦ by
        ext t; dsimp only; split_ifs with ht
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun p ↦ Prod.ext
        (by ext i; dsimp only [combSlicePrefix_def]; rw [dite_eq_left i.2])
        (by
          ext j; dsimp only; split_ifs with h
          · omega
          · exact congrArg p.2 (Fin.ext (by dsimp; omega))) }
  ext z
  rw [combSlice_def, PMF.map_apply, tsum_fintype]
  have hsplit : ∑ y : Fin (N + L) → Y,
      (if z = combSlicePrefix N L k y then iidModel (N + L) q y else 0) =
      ∑ p : (Fin (N + k.1 + 1) → Y) × (Fin m → Y),
        (if z = p.1 then iidModel (N + k.1 + 1) q p.1 * iidModel m q p.2 else 0) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpre : combSlicePrefix N L k (e.symm p) = p.1 := by
      ext i
      change (if ht : i.1 < N + k.1 + 1 then p.1 ⟨i.1, ht⟩
        else p.2 ⟨i.1 - (N + k.1 + 1), by omega⟩) = p.1 i
      rw [dite_eq_left i.2]
    have hprod : iidModel (N + L) q (e.symm p) =
        iidModel (N + k.1 + 1) q p.1 * iidModel m q p.2 := by
      rw [iidModel_apply, iidModel_apply, iidModel_apply, ← Equiv.prod_comp eIdx.symm,
        Fin.prod_univ_add]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
        (Finset.prod_congr rfl fun j _ ↦ ?_)
      · dsimp only [e, eIdx, Equiv.coe_fn_symm_mk]
        rw [dite_eq_left (by simpa [finCongr] using i.2)]
        exact congrArg (fun x ↦ q (p.1 x)) (Fin.ext (by simp [finCongr]))
      · dsimp only [e, eIdx, Equiv.coe_fn_symm_mk]
        have hnot : ¬ ((eIdx.symm (Fin.natAdd (N + k.1 + 1) j)).1 < N + k.1 + 1) := by
          simp [eIdx, finCongr]; omega
        rw [dite_eq_right hnot]
        exact congrArg (fun x ↦ q (p.2 x)) (Fin.ext (by dsimp [eIdx, finCongr]; omega))
    rw [hpre, hprod]
  refine (Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl).trans (hsplit.trans ?_)
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : Fin (N + k.1 + 1) → Y, (∑ b : Fin m → Y,
      if z = a then iidModel (N + k.1 + 1) q a * iidModel m q b else 0) =
      if z = a then iidModel (N + k.1 + 1) q a else 0 := fun a ↦ by
    by_cases ha : z = a
    · simp only [ha, ↓reduceIte, ← Finset.mul_sum,
        (tsum_fintype _).symm.trans (iidModel m q).tsum_coe, mul_one]
    · simp [ha]
  simp_rw [hrow]; simp

private lemma prod_ratio_fin (L : ℕ) (g : ∀ j ≤ L, ℝ) (hg : ∀ j hj, g j hj ≠ 0) :
    (∏ k : Fin L, g (k.1 + 1) (by omega) / g k.1 (by omega)) =
      g L (le_refl L) / g 0 (Nat.zero_le L) := by
  suffices h : ∀ m (hm : m ≤ L), (∏ k : Fin m, g (k.1 + 1) (by omega) / g k.1 (by omega)) =
      g m hm / g 0 (Nat.zero_le L) from h L (le_refl L)
  intro m hm; induction m with
  | zero => simp [div_self (hg 0 (Nat.zero_le L))]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih (by omega)]
    field_simp [hg m (by omega), hg 0 (Nat.zero_le L)]

private lemma combCondProb_eq_prod_slice (N L : ℕ)
    {P : PMF (Fin (N + L) → Y)} {y : Fin (N + L) → Y} (hy : P y ≠ 0) :
    combCondProb N L P y = ∏ k : Fin L,
      condProb (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P) (combSlicePrefix N L k y) := by
  let g : ∀ j ≤ L, ℝ := fun j hj ↦ (prefixMarginal N L j hj P (prefixProj N L j hj y)).toReal
  have hg_ne : ∀ j hj, prefixMarginal N L j hj P (prefixProj N L j hj y) ≠ 0 :=
    fun j hj ↦ pmf_map_apply_ne_zero (prefixProj N L j hj) hy
  have hg : ∀ j hj, g j hj ≠ 0 :=
    fun j hj ↦ (ENNReal.toReal_pos (hg_ne j hj) (PMF.apply_ne_top _ _)).ne'
  have hL_eq : g L (le_refl L) = (P y).toReal := by
    change (prefixMarginal N L L (le_refl L) P (prefixProj N L L (le_refl L) y)).toReal = _
    rw [prefixMarginal_eq_self]; rfl
  have h0_eq : g 0 (Nat.zero_le L) = (combPrefixPMF N L P (combPrefix N L y)).toReal := by
    change (prefixMarginal N L 0 (Nat.zero_le L) P (prefixProj N L 0 (Nat.zero_le L) y)).toReal = _
    rw [prefixMarginal_zero]; rfl
  rw [combCondProb_def, ← hL_eq, ← h0_eq, ← prod_ratio_fin L g hg]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [condProb_def, prefixPMF_combSlice]; rfl

end SliceMarginals

section CombinedChainRules

variable {Y : Type*}

private lemma combCondKLDiv_eq_top_of_not_ac (N L : ℕ) {P : PMF (Fin (N + L) → Y)}
    {Q : (Fin N → Y) → PMF (Fin L → Y)} {y : Fin (N + L) → Y}
    (hP : P y ≠ 0) (hQ : Q (combPrefix N L y) (combSuffix N L y) = 0) :
    combCondKLDiv N L P Q = ∞ := by
  let m : MeasurableSpace (Fin (N + L) → Y) := ⊤
  have _ : @MeasurableSingletonClass (Fin (N + L) → Y) m := ⟨fun _ ↦ trivial⟩
  rw [combCondKLDiv_def]
  refine @klDiv_of_not_ac (Fin (N + L) → Y) m _ _ fun hac ↦ ?_
  have h0 : @PMF.toMeasure (Fin (N + L) → Y) m (combPrefixBindKernel N L P Q) {y} = 0 := by
    rw [@PMF.toMeasure_apply_singleton _ m _ y trivial, combPrefixBindKernel_apply, hQ, mul_zero]
  have hP0 := hac h0
  rw [@PMF.toMeasure_apply_singleton _ m _ y trivial] at hP0
  exact hP hP0

private lemma priorExpectation_map_combSlice {α β : Type*} (f : α → β) (p : PMF α) (g : β → ℝ≥0∞) :
    priorExpectation (p.map f) g = priorExpectation p (fun a ↦ g (f a)) := by
  classical
  simp_rw [priorExpectation_def, PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]; exact tsum_congr fun a ↦
    (tsum_eq_single (f a) fun b hb ↦ by simp [hb]).trans (by simp)

private lemma mixtureJointPMF_map_combSlice (N L : ℕ) (k : Fin L)
    (p : PMF (PMF (Fin (N + L) → Y))) :
    mixtureJointPMF (p.map (combSlice N L k)) = combSlice N L k (combMixtureJointPMF N L p) := by
  have hL : mixtureJointPMF (p.map (combSlice N L k)) = (p.map (combSlice N L k)).bind id := by
    rw [mixtureJointPMF_def, priorJointPMF_def, PMF.map_bind]
    congr 1; ext P; rw [PMF.map_comp]; simp [Function.comp_def]
  have hR : combMixtureJointPMF N L p = p.bind id := by
    rw [combMixtureJointPMF_def, mixtureJointPMF_def, priorJointPMF_def, PMF.map_bind]
    congr 1; ext P; rw [PMF.map_comp]; simp [Function.comp_def]
  rw [hL, hR, PMF.bind_map, combSlice_def, PMF.map_bind]; rfl

/-- Pushing forward a finitely supported prior on `S` along `f` yields a finitely supported prior
on `f '' S`. -/
lemma isFinPriorOn_map_combSlice {α β : Type*} {f : α → β} {S : Set α} {p : PMF α}
    (hp : IsFinPriorOn S p) : IsFinPriorOn (f '' S) (p.map f) := by
  have hsub : (p.map f).support ⊆ f '' p.support := fun b hb ↦ by
    rw [PMF.mem_support_iff] at hb; by_contra hnone; apply hb; rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases h : b = f a
    · have ha : p a = 0 := by
        by_contra ha0; exact hnone ⟨a, (PMF.mem_support_iff _ _).mpr ha0, h.symm⟩
      simp [h, ha]
    · simp [h]
  exact ⟨(hp.1.image f).subset hsub, hsub.trans (Set.image_mono hp.2)⟩

private lemma toReal_combMixturePredictor_eq_prod [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ}
    (_hL : 1 ≤ L) {p : PMF (PMF (Fin (N + L) → Y))} (hp : p.support.Finite)
    {P : PMF (Fin (N + L) → Y)} (hP : p P ≠ 0) {y : Fin (N + L) → Y} (hy : P y ≠ 0) :
    (combMixturePredictor N L p (combPrefix N L y) (combSuffix N L y)).toReal =
      ∏ k : Fin L, (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))
        (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
        (testOutcome (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))).toReal := by
  have hmix : combMixtureJointPMF N L p y ≠ 0 := by
    rw [combMixtureJointPMF_def, mixtureJointPMF_apply_eq_sum p hp y]; intro hsum
    exact mul_ne_zero hP hy
      (Finset.sum_eq_zero_iff.mp hsum P (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hP)))
  have hpre := combPrefixPMF_ne_zero_of_ne_zero N L hmix
  rw [combMixturePredictor_def, toReal_combModelCondKernel_of_prefix_ne_zero N L hpre,
    combJoin_combPrefix_combSuffix, combCondProb_eq_prod_slice N L hmix]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hslice_ne : combSlice N L k (combMixtureJointPMF N L p) (combSlicePrefix N L k y) ≠ 0 :=
    pmf_map_apply_ne_zero (combSlicePrefix N L k) hmix
  have hpre_k := prefixPMF_ne_zero_of_ne_zero (by omega : 1 ≤ N + k.1 + 1) hslice_ne
  rw [mixturePredictor_def, mixtureJointPMF_map_combSlice N L k p,
    toReal_modelCondKernel_of_prefix_ne_zero (by omega : 1 ≤ N + k.1 + 1) hpre_k,
    snocSeq_batchPrefix_testOutcome]

/-- Chain rule for conditional mutual information in combined batch-online learning
(`main.tex:749-750`): $I_\pi(Y^L; \Phi \mid Y^N) = \sum_{k=0}^{L-1} I_{\pi_k}(Y_{N+k}; \Phi \mid
Y^{N+k})$. -/
theorem combPriorCondMutualInfo_eq_sum_priorCondMutualInfo [Fintype Y] [Nonempty Y] (N : ℕ)
    {L : ℕ} (hL : 1 ≤ L) (p : PMF (PMF (Fin (N + L) → Y))) (hp : p.support.Finite) :
    combPriorCondMutualInfo N L p = ∑ k : Fin L,
      priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k)) := by
  rw [combPriorCondMutualInfo_eq_priorExpectation_combCondKLDiv N L p hp,
    priorExpectation_eq_sum p hp]
  have hterm : ∀ P ∈ hp.toFinset,
      combCondKLDiv N L P (combMixturePredictor N L p) = ∑ k : Fin L,
        condKLDiv (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P)
          (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))) := by
    intro P hP
    have hP0 : p P ≠ 0 := (PMF.mem_support_iff _ _).mp (hp.mem_toFinset.mp hP)
    have hsupp_comb : ∀ y : Fin (N + L) → Y, P y ≠ 0 →
        combMixturePredictor N L p (combPrefix N L y) (combSuffix N L y) ≠ 0 := fun y hy ↦ by
      have hmix : combMixtureJointPMF N L p y ≠ 0 := by
        rw [combMixtureJointPMF_def, mixtureJointPMF_apply_eq_sum p hp y]; intro hsum
        exact mul_ne_zero hP0 hy (Finset.sum_eq_zero_iff.mp hsum P hP)
      rw [combMixturePredictor_def, combModelCondKernel_def,
        dite_eq_right (fun h ↦ False.elim (combPrefixPMF_ne_zero_of_ne_zero N L hmix h)),
        PMF.ofFintype_apply, combJoin_combPrefix_combSuffix]
      exact (ENNReal.ofReal_pos.mpr (combCondProb_pos_of_ne_zero N L hmix)).ne'
    have hsupp_k : ∀ (k : Fin L) (z : Fin (N + k.1 + 1) → Y), combSlice N L k P z ≠ 0 →
        mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))
          (batchPrefix (by omega : 1 ≤ N + k.1 + 1) z)
          (testOutcome (by omega : 1 ≤ N + k.1 + 1) z) ≠ 0 := fun k z hz ↦ by
      have hmix_k : mixtureJointPMF (p.map (combSlice N L k)) z ≠ 0 := by
        rw [mixtureJointPMF_map_combSlice N L k p]
        classical
        obtain ⟨y, hy, rfl⟩ : ∃ y, P y ≠ 0 ∧ combSlicePrefix N L k y = z := by
          by_contra hnone; push Not at hnone; apply hz; rw [combSlice_def, PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun y ↦ by
            by_cases he : z = combSlicePrefix N L k y
            · simp [he, not_not.mp fun h0 ↦ hnone y h0 he.symm]
            · simp [he]
        refine pmf_map_apply_ne_zero (combSlicePrefix N L k) ?_
        rw [combMixtureJointPMF_def, mixtureJointPMF_apply_eq_sum p hp y]; intro hsum
        exact mul_ne_zero hP0 hy (Finset.sum_eq_zero_iff.mp hsum P hP)
      rw [mixturePredictor_def, modelCondKernel_def,
        dite_eq_right (fun h ↦ False.elim
          (prefixPMF_ne_zero_of_ne_zero (by omega : 1 ≤ N + k.1 + 1) hmix_k h)),
        PMF.ofFintype_apply, snocSeq_batchPrefix_testOutcome]
      exact (ENNReal.ofReal_pos.mpr
        (condProb_pos_of_ne_zero (by omega : 1 ≤ N + k.1 + 1) hmix_k)).ne'
    rw [combCondKLDiv_eq_ofReal_sum N hL hsupp_comb]
    simp_rw [condKLDiv_eq_ofReal_sum _ (hsupp_k _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      sum_condProb_log_nonneg (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P) (hsupp_k k))]
    congr 1
    have hlog : ∀ y : Fin (N + L) → Y, P y ≠ 0 →
        Real.log (combCondProb N L P y /
          (combMixturePredictor N L p (combPrefix N L y) (combSuffix N L y)).toReal) =
        ∑ k : Fin L, Real.log (condProb (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P)
            (combSlicePrefix N L k y) /
          (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))
            (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
            (testOutcome (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))).toReal) := by
      intro y hy
      rw [combCondProb_eq_prod_slice N L hy, toReal_combMixturePredictor_eq_prod N hL hp hP0 hy,
        ← Finset.prod_div_distrib, Real.log_prod]
      intro k _
      have hsk := pmf_map_apply_ne_zero (combSlicePrefix N L k) hy
      exact div_ne_zero (condProb_pos_of_ne_zero (by omega : 1 ≤ N + k.1 + 1) hsk).ne'
        (ENNReal.toReal_pos (hsupp_k k _ hsk) (PMF.apply_ne_top _ _)).ne'
    calc ∑ y : Fin (N + L) → Y, (P y).toReal * Real.log (combCondProb N L P y /
            (combMixturePredictor N L p (combPrefix N L y) (combSuffix N L y)).toReal)
        = ∑ y : Fin (N + L) → Y, ∑ k : Fin L, (P y).toReal * Real.log (condProb
            (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P) (combSlicePrefix N L k y) /
            (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))
              (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
              (testOutcome (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))).toReal) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hy : P y = 0
          · simp [hy]
          · rw [hlog y hy, Finset.mul_sum]
      _ = ∑ k : Fin L, ∑ y : Fin (N + L) → Y, (P y).toReal * Real.log (condProb
            (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P) (combSlicePrefix N L k y) /
            (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))
              (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
              (testOutcome (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))).toReal) :=
          Finset.sum_comm
      _ = ∑ k : Fin L, ∑ z : Fin (N + k.1 + 1) → Y, (combSlice N L k P z).toReal * Real.log
            (condProb (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P) z /
              (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))
                (batchPrefix (by omega : 1 ≤ N + k.1 + 1) z)
                (testOutcome (by omega : 1 ≤ N + k.1 + 1) z)).toReal) :=
          Finset.sum_congr rfl fun k _ ↦ sum_combSlice_eq_sum_univ N L k P fun z ↦ Real.log
            (condProb (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P) z /
              (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))
                (batchPrefix (by omega : 1 ≤ N + k.1 + 1) z)
                (testOutcome (by omega : 1 ≤ N + k.1 + 1) z)).toReal)
  calc ∑ P ∈ hp.toFinset, p P * combCondKLDiv N L P (combMixturePredictor N L p)
      = ∑ P ∈ hp.toFinset, ∑ k : Fin L, p P * condKLDiv (by omega : 1 ≤ N + k.1 + 1)
          (combSlice N L k P)
          (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))) := by
        refine Finset.sum_congr rfl fun P hP ↦ by rw [hterm P hP, Finset.mul_sum]
    _ = ∑ k : Fin L, ∑ P ∈ hp.toFinset, p P * condKLDiv (by omega : 1 ≤ N + k.1 + 1)
          (combSlice N L k P)
          (mixturePredictor (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))) :=
        Finset.sum_comm
    _ = ∑ k : Fin L, priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1)
          (p.map (combSlice N L k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [priorCondMutualInfo_eq_priorExpectation_condKLDiv (by omega : 1 ≤ N + k.1 + 1)
          (p.map (combSlice N L k)) (isFinPriorOn_map_combSlice ⟨hp, Set.subset_univ _⟩).1,
          priorExpectation_map_combSlice, priorExpectation_eq_sum p hp]

/-- Exact chain-rule factorization of `combCondKLDivModel` against an i.i.d. reference model
`iidModel (N + L) q_θ` across all `q_θ : PMF Y` (including non-full-support cases). -/
lemma combCondKLDivModel_iidModel [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (P_φ : PMF (Fin (N + L) → Y)) (q_θ : PMF Y) :
    combCondKLDivModel N L P_φ (iidModel (N + L) q_θ) = ∑ k : Fin L,
      condKLDivModel (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P_φ)
        (iidModel (N + k.1 + 1) q_θ) := by
  let Pθ := iidModel (N + L) q_θ
  by_cases hbad : ∃ y : Fin (N + L) → Y, P_φ y ≠ 0 ∧
      (∀ i : Fin N, q_θ (y (Fin.castAdd L i)) ≠ 0) ∧
      (∃ k : Fin L, q_θ (y (Fin.natAdd N k)) = 0)
  · rcases hbad with ⟨y, hy, hpre_ne, ⟨k₀, hk₀⟩⟩
    have hpre_Pθ : combPrefixPMF N L Pθ (combPrefix N L y) ≠ 0 := by
      rw [combPrefixPMF_iidModel]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpre_ne i
    have hK_zero : combModelCondKernel N L Pθ (combPrefix N L y) (combSuffix N L y) = 0 := by
      rw [combModelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre_Pθ h)),
        PMF.ofFintype_apply, combCondProb_def, combJoin_combPrefix_combSuffix,
        show Pθ y = 0 from by
          rw [show Pθ = iidModel (N + L) q_θ from rfl, iidModel_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd N k₀)) hk₀,
        ENNReal.toReal_zero, zero_div, ENNReal.ofReal_zero]
    have hL_top : combCondKLDivModel N L P_φ Pθ = ∞ :=
      combCondKLDiv_eq_top_of_not_ac N L hy hK_zero
    classical
    let S := Finset.univ.filter (fun k : Fin L ↦ q_θ (y (Fin.natAdd N k)) = 0)
    have hS : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
    let k₁ := S.min' hS
    have hk₁_mem := S.min'_mem hS
    have hk₁_0 : q_θ (y (Fin.natAdd N k₁)) = 0 := (Finset.mem_filter.mp hk₁_mem).2
    have hk₁_min : ∀ j : Fin L, j < k₁ → q_θ (y (Fin.natAdd N j)) ≠ 0 := fun j hj h0 ↦
      (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)).not_gt hj
    have hpre_k₁ : prefixPMF (by omega : 1 ≤ N + k₁.1 + 1) (iidModel (N + k₁.1 + 1) q_θ)
        (batchPrefix (by omega : 1 ≤ N + k₁.1 + 1) (combSlicePrefix N L k₁ y)) ≠ 0 := by
      rw [prefixPMF_iidModel]; refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      change q_θ (y ⟨i.1, by omega⟩) ≠ 0
      by_cases hi : i.1 < N
      · exact hpre_ne ⟨i.1, hi⟩
      · have hj : (⟨i.1 - N, by omega⟩ : Fin L) < k₁ := by
          change i.1 - N < k₁.1; have := i.2; omega
        simpa [Fin.natAdd, show N + (i.1 - N) = i.1 by omega] using hk₁_min ⟨i.1 - N, by omega⟩ hj
    have hslice_y : combSlice N L k₁ P_φ (combSlicePrefix N L k₁ y) ≠ 0 :=
      pmf_map_apply_ne_zero (combSlicePrefix N L k₁) hy
    have hKk₁_0 : modelCondKernel (by omega : 1 ≤ N + k₁.1 + 1) (iidModel (N + k₁.1 + 1) q_θ)
        (batchPrefix (by omega : 1 ≤ N + k₁.1 + 1) (combSlicePrefix N L k₁ y))
        (testOutcome (by omega : 1 ≤ N + k₁.1 + 1) (combSlicePrefix N L k₁ y)) = 0 := by
      rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre_k₁ h)),
        PMF.ofFintype_apply, condProb_def, snocSeq_batchPrefix_testOutcome]
      have hzero : iidModel (N + k₁.1 + 1) q_θ (combSlicePrefix N L k₁ y) = 0 := by
        rw [iidModel_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨N + k₁.1, by omega⟩)
          (by simpa [combSlicePrefix_apply, Fin.natAdd] using hk₁_0)
      rw [hzero, ENNReal.toReal_zero, zero_div, ENNReal.ofReal_zero]
    have hRk₁_top : condKLDivModel (by omega : 1 ≤ N + k₁.1 + 1) (combSlice N L k₁ P_φ)
        (iidModel (N + k₁.1 + 1) q_θ) = ∞ :=
      condKLDiv_eq_top_of_not_ac (by omega : 1 ≤ N + k₁.1 + 1) hslice_y hKk₁_0
    rw [hL_top, eq_comm, ENNReal.sum_eq_top]; exact ⟨k₁, Finset.mem_univ _, hRk₁_top⟩
  · push Not at hbad
    have hdich : ∀ y : Fin (N + L) → Y, P_φ y ≠ 0 →
        (∀ i : Fin (N + L), q_θ (y i) ≠ 0) ∨ (∃ i : Fin N, q_θ (y (Fin.castAdd L i)) = 0) := by
      intro y hy
      by_cases hex : ∃ i : Fin N, q_θ (y (Fin.castAdd L i)) = 0
      · exact Or.inr hex
      · push Not at hex; left; intro t
        by_cases ht : t.1 < N
        · exact hex ⟨t.1, ht⟩
        · have ht' : t = Fin.natAdd N ⟨t.1 - N, by omega⟩ := Fin.ext (by simp; omega)
          rw [ht']; exact hbad y hy hex ⟨t.1 - N, by omega⟩
    have hsupp_comb : ∀ y : Fin (N + L) → Y, P_φ y ≠ 0 →
        combModelCondKernel N L Pθ (combPrefix N L y) (combSuffix N L y) ≠ 0 := by
      intro y hy; rcases hdich y hy with hall | ⟨i₀, hi₀⟩
      · have hpre : combPrefixPMF N L Pθ (combPrefix N L y) ≠ 0 := by
          rw [combPrefixPMF_iidModel]
          exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hall (Fin.castAdd L i)
        rw [combModelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre h)),
          PMF.ofFintype_apply, combJoin_combPrefix_combSuffix]
        refine (ENNReal.ofReal_pos.mpr (combCondProb_pos_of_ne_zero N L ?_)).ne'
        rw [show Pθ y = ∏ i : Fin (N + L), q_θ (y i) from iidModel_apply _ _ _]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hall i
      · have hpre0 : combPrefixPMF N L Pθ (combPrefix N L y) = 0 := by
          rw [combPrefixPMF_iidModel]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
        rw [combModelCondKernel_def, dite_eq_left hpre0, PMF.uniformFintype_apply]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hsupp_k : ∀ (k : Fin L) (z : Fin (N + k.1 + 1) → Y), combSlice N L k P_φ z ≠ 0 →
        modelCondKernel (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
          (batchPrefix (by omega : 1 ≤ N + k.1 + 1) z)
          (testOutcome (by omega : 1 ≤ N + k.1 + 1) z) ≠ 0 := by
      intro k z hz
      classical
      obtain ⟨y, hy, rfl⟩ : ∃ y, P_φ y ≠ 0 ∧ combSlicePrefix N L k y = z := by
        by_contra hnone; push Not at hnone; apply hz; rw [combSlice_def, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun y ↦ by
          by_cases he : z = combSlicePrefix N L k y
          · simp [he, not_not.mp fun h0 ↦ hnone y h0 he.symm]
          · simp [he]
      rcases hdich y hy with hall | ⟨i₀, hi₀⟩
      · have hpre : prefixPMF (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
            (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y)) ≠ 0 := by
          rw [prefixPMF_iidModel]
          exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hall ⟨i.1, by omega⟩
        rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre h)),
          PMF.ofFintype_apply, snocSeq_batchPrefix_testOutcome]
        refine (ENNReal.ofReal_pos.mpr (condProb_pos_of_ne_zero _ ?_)).ne'
        rw [iidModel_apply]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hall ⟨i.1, by omega⟩
      · have hpre0 : prefixPMF (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
            (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y)) = 0 := by
          rw [prefixPMF_iidModel]
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀.1, by omega⟩ : Fin (N + k.1))) hi₀
        rw [modelCondKernel_def, dite_eq_left hpre0, PMF.uniformFintype_apply]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hK_eq : ∀ y : Fin (N + L) → Y, P_φ y ≠ 0 →
        (combModelCondKernel N L Pθ (combPrefix N L y) (combSuffix N L y)).toReal =
        ∏ k : Fin L, (modelCondKernel (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
          (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
          (testOutcome (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))).toReal := by
      intro y hy; rcases hdich y hy with hall | ⟨i₀, hi₀⟩
      · have hpre : combPrefixPMF N L Pθ (combPrefix N L y) ≠ 0 := by
          rw [combPrefixPMF_iidModel]
          exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hall (Fin.castAdd L i)
        rw [toReal_combModelCondKernel_iidModel_of_prefix_ne_zero N L q_θ hpre]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hpre_k : prefixPMF (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
            (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y)) ≠ 0 := by
          rw [prefixPMF_iidModel]
          exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hall ⟨i.1, by omega⟩
        rw [toReal_modelCondKernel_iidModel_of_prefix_ne_zero _ q_θ hpre_k]; rfl
      · have hpre0 : combPrefixPMF N L Pθ (combPrefix N L y) = 0 := by
          rw [combPrefixPMF_iidModel]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
        have hLHS : (combModelCondKernel N L Pθ (combPrefix N L y) (combSuffix N L y)).toReal =
            ((Fintype.card Y : ℝ) ^ L)⁻¹ := by
          rw [combModelCondKernel_def, dite_eq_left hpre0, PMF.uniformFintype_apply,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin,
            Nat.cast_pow]
        have hRHS : ∀ k : Fin L, (modelCondKernel (by omega : 1 ≤ N + k.1 + 1)
            (iidModel (N + k.1 + 1) q_θ)
            (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
            (testOutcome (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))).toReal =
            (Fintype.card Y : ℝ)⁻¹ := fun k ↦ by
          have hprek0 : prefixPMF (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
              (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y)) = 0 := by
            rw [prefixPMF_iidModel]
            exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀.1, by omega⟩ : Fin (N + k.1))) hi₀
          rw [modelCondKernel_def, dite_eq_left hprek0, PMF.uniformFintype_apply,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        rw [hLHS]; simp_rw [hRHS, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    rw [combCondKLDivModel_def, combCondKLDiv_eq_ofReal_sum N hL hsupp_comb]
    simp_rw [condKLDivModel_def, condKLDiv_eq_ofReal_sum _ (hsupp_k _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      sum_condProb_log_nonneg (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P_φ) (hsupp_k k))]
    congr 1
    have hlog : ∀ y : Fin (N + L) → Y, P_φ y ≠ 0 →
        Real.log (combCondProb N L P_φ y /
          (combModelCondKernel N L Pθ (combPrefix N L y) (combSuffix N L y)).toReal) =
        ∑ k : Fin L, Real.log (condProb (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P_φ)
            (combSlicePrefix N L k y) /
          (modelCondKernel (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
            (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
            (testOutcome (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))).toReal) := by
      intro y hy; rw [combCondProb_eq_prod_slice N L hy, hK_eq y hy, ← Finset.prod_div_distrib,
        Real.log_prod]
      intro k _
      have hsk := pmf_map_apply_ne_zero (combSlicePrefix N L k) hy
      exact div_ne_zero (condProb_pos_of_ne_zero (by omega : 1 ≤ N + k.1 + 1) hsk).ne'
        (ENNReal.toReal_pos (hsupp_k k _ hsk) (PMF.apply_ne_top _ _)).ne'
    calc ∑ y : Fin (N + L) → Y, (P_φ y).toReal * Real.log (combCondProb N L P_φ y /
            (combModelCondKernel N L Pθ (combPrefix N L y) (combSuffix N L y)).toReal)
        = ∑ y : Fin (N + L) → Y, ∑ k : Fin L, (P_φ y).toReal * Real.log (condProb
            (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P_φ) (combSlicePrefix N L k y) /
            (modelCondKernel (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
              (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
              (testOutcome (by omega : 1 ≤ N + k.1 + 1)
                (combSlicePrefix N L k y))).toReal) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hy : P_φ y = 0
          · simp [hy]
          · rw [hlog y hy, Finset.mul_sum]
      _ = ∑ k : Fin L, ∑ y : Fin (N + L) → Y, (P_φ y).toReal * Real.log (condProb
            (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P_φ) (combSlicePrefix N L k y) /
            (modelCondKernel (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
              (batchPrefix (by omega : 1 ≤ N + k.1 + 1) (combSlicePrefix N L k y))
              (testOutcome (by omega : 1 ≤ N + k.1 + 1)
                (combSlicePrefix N L k y))).toReal) := Finset.sum_comm
      _ = ∑ k : Fin L, ∑ z : Fin (N + k.1 + 1) → Y, (combSlice N L k P_φ z).toReal * Real.log
            (condProb (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P_φ) z /
              (modelCondKernel (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
                (batchPrefix (by omega : 1 ≤ N + k.1 + 1) z)
                (testOutcome (by omega : 1 ≤ N + k.1 + 1) z)).toReal) :=
          Finset.sum_congr rfl fun k _ ↦ sum_combSlice_eq_sum_univ N L k P_φ fun z ↦ Real.log
            (condProb (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P_φ) z /
              (modelCondKernel (by omega : 1 ≤ N + k.1 + 1) (iidModel (N + k.1 + 1) q_θ)
                (batchPrefix (by omega : 1 ≤ N + k.1 + 1) z)
                (testOutcome (by omega : 1 ≤ N + k.1 + 1) z)).toReal)

private lemma sum_condSetDiv_le_combCondSetDiv_iid [Fintype Y] [Nonempty Y] (N : ℕ)
    {L : ℕ} (hL : 1 ≤ L) (P_φ : PMF (Fin (N + L) → Y)) (Θ₁ : Set (PMF Y)) :
    ∑ k : Fin L, condSetDiv (by omega : 1 ≤ N + k.1 + 1) (combSlice N L k P_φ)
        (iidModelClass (N + k.1 + 1) Θ₁) ≤
      combCondSetDiv N L P_φ (iidModelClass (N + L) Θ₁) := by
  rw [combCondSetDiv_def, iidModelClass_def, iInf_image]
  refine le_iInf₂ fun q_θ hθ ↦ ?_
  rw [combCondKLDivModel_iidModel N hL P_φ q_θ]
  exact Finset.sum_le_sum fun k _ ↦
    condSetDiv_le_of_mem (by omega : 1 ≤ N + k.1 + 1) _ ⟨q_θ, hθ, rfl⟩

private lemma inv_natCast_pos' {L : ℕ} (hL : 1 ≤ L) : (0 : ℝ) < (L : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr hL)

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, EReal.coe_add]

private lemma condKLDiv_sub_condSetDiv_le_iSup [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (P_φ : PMF (Fin N → Y)) (Θ : Set (PMF (Fin N → Y)))
    (Q : (Fin (N - 1) → Y) → PMF Y) :
    (condKLDiv hN P_φ Q : EReal) - (condSetDiv hN P_φ Θ : EReal) ≤
      ⨆ P_θ ∈ Θ, batchRegret hN P_φ P_θ Q := by
  by_cases htopS : condSetDiv hN P_φ Θ = ∞
  · rw [htopS, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  by_cases htopQ : condKLDiv hN P_φ Q = ∞
  · obtain ⟨P_θ, hθ, hfin⟩ : ∃ P_θ ∈ Θ, condKLDivModel hN P_φ P_θ ≠ ∞ := by
      by_contra hnone; push Not at hnone
      exact htopS (top_le_iff.mp (le_iInf₂ fun P_θ hθ ↦ (hnone P_θ hθ).ge))
    refine le_top.trans_eq ?_
    rw [eq_comm]; refine le_antisymm le_top (le_iSup₂_of_le P_θ hθ ?_)
    rw [batchRegret_def, htopQ, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hfin)]
  rw [← EReal.coe_ennreal_toReal htopQ, ← EReal.coe_ennreal_toReal htopS, ← EReal.coe_sub]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  induction c using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hc (not_lt_of_ge le_top)
  | coe r =>
    set ε : ℝ := (condKLDiv hN P_φ Q).toReal - (condSetDiv hN P_φ Θ).toReal - r
    have hε : 0 < ε := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
    have hlt := ENNReal.lt_add_right htopS (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨P_θ, hθ, hPθ⟩ : ∃ P_θ ∈ Θ,
        condKLDivModel hN P_φ P_θ < condSetDiv hN P_φ Θ + ENNReal.ofReal ε := by
      by_contra hnone; push Not at hnone
      exact hlt.not_ge (le_iInf₂ fun P_θ hθ ↦ hnone P_θ hθ)
    refine le_trans ?_ (le_iSup₂_of_le P_θ hθ le_rfl)
    rw [batchRegret_def, ← EReal.coe_ennreal_toReal htopQ,
      ← EReal.coe_ennreal_toReal hPθ.ne_top, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h1 := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.mpr ⟨htopS, ENNReal.ofReal_ne_top⟩) hPθ
    rw [ENNReal.toReal_add htopS ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h1
    linarith

private lemma priorExp_condKLDiv_sub_le_iSup [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Φ : Set (PMF (Fin N → Y))} {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p)
    (Q : (Fin (N - 1) → Y) → PMF Y) (Θ : Set (PMF (Fin N → Y))) :
    (priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) : EReal) -
      (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) : EReal) ≤
      ⨆ P_φ ∈ Φ, ((condKLDiv hN P_φ Q : EReal) - (condSetDiv hN P_φ Θ : EReal)) := by
  by_cases htopS : priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) = ∞
  · rw [htopS, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  have hS_fin : ∀ P ∈ hp.1.toFinset, p P ≠ 0 → condSetDiv hN P Θ ≠ ∞ := fun P hP hpne hinf ↦ by
    apply htopS; rw [priorExpectation_eq_sum p hp.1, ← top_le_iff]
    exact (ENNReal.mul_eq_top.mpr (Or.inl ⟨hpne, hinf⟩)).symm.le.trans
      (Finset.single_le_sum (f := fun P' ↦ p P' * condSetDiv hN P' Θ) (fun _ _ ↦ zero_le) hP)
  by_cases htopQ : priorExpectation p (fun P_φ ↦ condKLDiv hN P_φ Q) = ∞
  · rw [priorExpectation_eq_sum p hp.1] at htopQ
    obtain ⟨P₀, hP₀, hP₀_top⟩ : ∃ P₀ ∈ hp.1.toFinset, p P₀ * condKLDiv hN P₀ Q = ∞ := by
      by_contra hnone; push Not at hnone
      exact (ENNReal.sum_lt_top.mpr fun P hP ↦ lt_top_iff_ne_top.mpr (hnone P hP)).ne htopQ
    have hp0 : p P₀ ≠ 0 := fun h0 ↦ by simp [h0] at hP₀_top
    have hQ0_top : condKLDiv hN P₀ Q = ∞ := by
      by_contra hfin; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) hfin hP₀_top
    refine le_iSup₂_of_le P₀ (hp.2 (hp.1.mem_toFinset.mp hP₀)) ?_
    rw [hQ0_top, EReal.coe_ennreal_top, EReal.top_sub (by simpa using hS_fin P₀ hP₀ hp0)]
    exact le_top
  have hQ_fin : ∀ P ∈ hp.1.toFinset, p P ≠ 0 → condKLDiv hN P Q ≠ ∞ := fun P hP hpne hinf ↦ by
    apply htopQ; rw [priorExpectation_eq_sum p hp.1, ← top_le_iff]
    exact (ENNReal.mul_eq_top.mpr (Or.inl ⟨hpne, hinf⟩)).symm.le.trans
      (Finset.single_le_sum (f := fun P' ↦ p P' * condKLDiv hN P' Q) (fun _ _ ↦ zero_le) hP)
  set M : EReal := ⨆ P_φ ∈ Φ, ((condKLDiv hN P_φ Q : EReal) - (condSetDiv hN P_φ Θ : EReal))
  by_cases hM_top : M = ⊤; · rw [hM_top]; exact le_top
  obtain ⟨P₁, hP₁⟩ := p.support_nonempty
  have hp1_ne : p P₁ ≠ 0 := (PMF.mem_support_iff _ _).mp hP₁
  have hM_bot : M ≠ ⊥ := by
    have hle : ((condKLDiv hN P₁ Q : EReal) - (condSetDiv hN P₁ Θ : EReal)) ≤ M :=
      le_iSup₂_of_le P₁ (hp.2 hP₁) le_rfl
    rw [← EReal.coe_ennreal_toReal (hQ_fin P₁ (hp.1.mem_toFinset.mpr hP₁) hp1_ne),
      ← EReal.coe_ennreal_toReal (hS_fin P₁ (hp.1.mem_toFinset.mpr hP₁) hp1_ne),
      ← EReal.coe_sub] at hle
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)
  have hsum1 : ∑ P ∈ hp.1.toFinset, (p P).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ← ENNReal.toReal_one]; congr 1
    exact (tsum_eq_sum (s := hp.1.toFinset) fun P hP ↦ not_not.mp fun hne ↦
      hP (hp.1.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))).symm.trans p.tsum_coe
  rw [← EReal.coe_ennreal_toReal htopQ, ← EReal.coe_ennreal_toReal htopS, ← EReal.coe_sub,
    ← EReal.coe_toReal hM_top hM_bot, EReal.coe_le_coe_iff,
    priorExpectation_eq_sum p hp.1, priorExpectation_eq_sum p hp.1,
    ENNReal.toReal_sum (fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (hQ_fin P hP ((PMF.mem_support_iff _ _).mp (hp.1.mem_toFinset.mp hP)))),
    ENNReal.toReal_sum (fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (hS_fin P hP ((PMF.mem_support_iff _ _).mp (hp.1.mem_toFinset.mp hP)))),
    ← Finset.sum_sub_distrib]
  simp_rw [ENNReal.toReal_mul, ← mul_sub]
  calc ∑ P ∈ hp.1.toFinset, (p P).toReal * ((condKLDiv hN P Q).toReal - (condSetDiv hN P Θ).toReal)
      ≤ ∑ P ∈ hp.1.toFinset, (p P).toReal * M.toReal := by
        refine Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hp0 := (PMF.mem_support_iff _ _).mp (hp.1.mem_toFinset.mp hP)
        have h1 : ((condKLDiv hN P Q : EReal) - (condSetDiv hN P Θ : EReal)) ≤ (M.toReal : EReal) :=
          (le_iSup₂_of_le P (hp.2 (hp.1.mem_toFinset.mp hP)) le_rfl).trans_eq
            (EReal.coe_toReal hM_top hM_bot).symm
        rwa [← EReal.coe_ennreal_toReal (hQ_fin P hP hp0),
          ← EReal.coe_ennreal_toReal (hS_fin P hP hp0), ← EReal.coe_sub,
          EReal.coe_le_coe_iff] at h1
    _ = M.toReal := by rw [← Finset.sum_mul, hsum1, one_mul]

private lemma regretObjective_le_minimaxBatchRegret [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Φ : Set (PMF (Fin N → Y))} {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p)
    (Θ : Set (PMF (Fin N → Y))) :
    regretObjective hN Θ p ≤ minimaxBatchRegret hN Θ Φ := by
  rw [minimaxBatchRegret_def]
  refine le_iInf fun Q ↦ ((thmFirst_universal_predictor hN hp.1).2 Q).trans ?_
  exact (priorExp_condKLDiv_sub_le_iSup hN hp Q Θ).trans (iSup₂_le fun P_φ hφ ↦
    le_iSup₂_of_le P_φ hφ (condKLDiv_sub_condSetDiv_le_iSup hN P_φ Θ Q))

private lemma sum_le_sum_ereal {ι : Type*} (s : Finset ι) {f g : ι → EReal}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact add_le_add (h a (Finset.mem_cons_self _ _))
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- Per-prior batch-averaging inequality for i.i.d. hypothesis classes `iidModelClass _ Θ₁`
under any projective family `Φ`. -/
lemma combRegretObjective_iid_le_sum [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (Θ₁ : Set (PMF Y)) (Φ : ∀ M : ℕ, Set (PMF (Fin M → Y)))
    (hproj : ∀ (k : Fin L) {P}, P ∈ Φ (N + L) → combSlice N L k P ∈ Φ (N + k.1 + 1))
    {p : PMF (PMF (Fin (N + L) → Y))} (hp : IsFinPriorOn (Φ (N + L)) p) :
    combRegretObjective N hL (iidModelClass (N + L) Θ₁) p ≤
      (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
        minimaxBatchRegret (by omega : 1 ≤ N + k.1 + 1)
          (iidModelClass (N + k.1 + 1) Θ₁) (Φ (N + k.1 + 1)) := by
  rw [combRegretObjective_def]
  refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr (inv_natCast_pos' hL).le)
  let D : ℝ≥0∞ := priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ (iidModelClass (N + L) Θ₁))
  by_cases hD_top : D = ∞
  · change (combPriorCondMutualInfo N L p : EReal) - (D : EReal) ≤ _
    rw [hD_top, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  let I_k : Fin L → ℝ≥0∞ := fun k ↦
    priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1) (p.map (combSlice N L k))
  let D_k : Fin L → ℝ≥0∞ := fun k ↦
    priorExpectation (p.map (combSlice N L k))
      (fun P' ↦ condSetDiv (by omega : 1 ≤ N + k.1 + 1) P' (iidModelClass (N + k.1 + 1) Θ₁))
  have hD_le : ∑ k : Fin L, D_k k ≤ D := by
    dsimp only [D]
    simp_rw [D_k, priorExpectation_map_combSlice]
    rw [priorExpectation_eq_sum p hp.1]
    simp_rw [priorExpectation_eq_sum p hp.1]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_condSetDiv_le_combCondSetDiv_iid N hL P Θ₁) zero_le
  have hD_k_ne : ∀ k : Fin L, D_k k ≠ ∞ := fun k hinf ↦ hD_top <| top_le_iff.mp <| calc
    (∞ : ℝ≥0∞) = D_k k := hinf.symm
    _ ≤ ∑ j : Fin L, D_k j := Finset.single_le_sum (f := D_k) (fun _ _ ↦ zero_le)
      (Finset.mem_univ k)
    _ ≤ D := hD_le
  have hI_k_ne : ∀ k : Fin L, I_k k ≠ ∞ := fun k ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priorCondMutualInfo_le_log_card
      (by omega : 1 ≤ N + k.1 + 1) _ (isFinPriorOn_map_combSlice hp).1)
  have hI_eq : combPriorCondMutualInfo N L p = ∑ k : Fin L, I_k k :=
    combPriorCondMutualInfo_eq_sum_priorCondMutualInfo N hL p hp.1
  have hI_ne : combPriorCondMutualInfo N L p ≠ ∞ := by
    rw [hI_eq]; exact ENNReal.sum_ne_top.mpr fun k _ ↦ hI_k_ne k
  have hobj_k : ∀ k : Fin L, ((I_k k : EReal) - (D_k k : EReal)) ≤
      minimaxBatchRegret (by omega : 1 ≤ N + k.1 + 1)
        (iidModelClass (N + k.1 + 1) Θ₁) (Φ (N + k.1 + 1)) := fun k ↦ by
    have hpk : IsFinPriorOn (Φ (N + k.1 + 1)) (p.map (combSlice N L k)) := by
      have h1 := isFinPriorOn_map_combSlice (f := combSlice N L k) hp
      refine ⟨h1.1, h1.2.trans ?_⟩
      rintro _ ⟨P, hP, rfl⟩; exact hproj k hP
    exact regretObjective_le_minimaxBatchRegret (by omega : 1 ≤ N + k.1 + 1) hpk _
  have hI_real : (combPriorCondMutualInfo N L p).toReal = ∑ k : Fin L, (I_k k).toReal := by
    rw [hI_eq, ENNReal.toReal_sum (fun k _ ↦ hI_k_ne k)]
  have hD_real : ∑ k : Fin L, (D_k k).toReal ≤ D.toReal := by
    rw [← ENNReal.toReal_sum (fun k _ ↦ hD_k_ne k)]
    exact ENNReal.toReal_mono hD_top hD_le
  have hdiff_le : ((combPriorCondMutualInfo N L p : EReal) - (D : EReal)) ≤
      ∑ k : Fin L, ((I_k k : EReal) - (D_k k : EReal)) := by
    rw [← EReal.coe_ennreal_toReal hI_ne, ← EReal.coe_ennreal_toReal hD_top, ← EReal.coe_sub]
    have hsum_coe : (∑ k : Fin L, ((I_k k : EReal) - (D_k k : EReal))) =
        ((∑ k : Fin L, ((I_k k).toReal - (D_k k).toReal) : ℝ) : EReal) := by
      simp_rw [← EReal.coe_ennreal_toReal (hI_k_ne _),
        ← EReal.coe_ennreal_toReal (hD_k_ne _), ← EReal.coe_sub, ereal_coe_sum]
    rw [hsum_coe, EReal.coe_le_coe_iff, Finset.sum_sub_distrib, ← hI_real]
    linarith
  exact hdiff_le.trans (sum_le_sum_ereal Finset.univ fun k _ ↦ hobj_k k)

end CombinedChainRules

section MinimaxCombinedBounds

variable {Y : Type*}

/-- Batch-averaged upper bound on `minimaxCombRegret` for i.i.d. reference models
(`main.tex:733-736`). -/
theorem minimaxCombRegret_iid_le_avg_batch [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {Θ₁ : Set (PMF Y)} (hΘ₁ : Θ₁.Nonempty) (Φ : ∀ M : ℕ, Set (PMF (Fin M → Y)))
    (hsub : iidModelClass (N + L) Θ₁ ⊆ Φ (N + L))
    (hproj : ∀ (k : Fin L) {P}, P ∈ Φ (N + L) → combSlice N L k P ∈ Φ (N + k.1 + 1)) :
    minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ≤
      (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
        minimaxBatchRegret (by omega : 1 ≤ N + k.1 + 1)
          (iidModelClass (N + k.1 + 1) Θ₁) (Φ (N + k.1 + 1)) := by
  rw [thmCombinedSetting_minmax_regret N hL (iidModelClass_nonempty _ hΘ₁) hsub]
  exact iSup₂_le fun _ hp ↦ combRegretObjective_iid_le_sum N hL Θ₁ Φ hproj hp

/-- Monotonicity of `minimaxCombRegret` in the data-generating class `Φ`. -/
lemma minimaxCombRegret_mono_right [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {Θ Φ₁ Φ₂ : Set (PMF (Fin (N + L) → Y))} (hsub : Φ₁ ⊆ Φ₂) :
    minimaxCombRegret N hL Θ Φ₁ ≤ minimaxCombRegret N hL Θ Φ₂ := by
  rw [minimaxCombRegret_def, minimaxCombRegret_def]
  exact iInf_mono fun _ ↦ iSup₂_le fun P_φ hφ ↦ le_iSup₂_of_le P_φ (hsub hφ) le_rfl

/-- Every family of i.i.d. product sequence distributions `iidModelClass _ Φ₁` is projective
under prefix marginals `combSlice`. -/
lemma iidModelClass_projective [Fintype Y] (Φ₁ : Set (PMF Y)) (N L : ℕ) (k : Fin L)
    {P : PMF (Fin (N + L) → Y)} (hP : P ∈ iidModelClass (N + L) Φ₁) :
    combSlice N L k P ∈ iidModelClass (N + k.1 + 1) Φ₁ := by
  rcases hP with ⟨q, hq, rfl⟩
  exact ⟨q, hq, (combSlice_iidModel N L k q).symm⟩

/-- **Theorem 5 (Finite-Horizon Combined Regret Bounds)** (`\label{thmCombinedSettingBounds}`,
`main.tex:707-743`). -/
theorem thmCombinedSettingBounds_finite [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {Θ₁ : Set (PMF Y)} (hΘ₁ : Θ₁.Nonempty) (Φ : ∀ M : ℕ, Set (PMF (Fin M → Y)))
    (hsub_comb : iidModelClass (N + L) Θ₁ ⊆ Φ (N + L))
    (hsub_step : ∀ k : Fin L, iidModelClass (N + k.1 + 1) Θ₁ ⊆ Φ (N + k.1 + 1))
    (hproj : ∀ (k : Fin L) {P}, P ∈ Φ (N + L) → combSlice N L k P ∈ Φ (N + k.1 + 1))
    (ε : ℕ → ℝ) (hε : ∀ k : Fin L, 0 < ε (N + k.1 + 1))
    (hlam : ∀ k : Fin L,
      (condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
        ε (N + k.1 + 1) ≤ 1 / 2) :
    minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) ≤
      minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ∧
    minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ≤
      (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
        (condCapacity (by omega : 1 ≤ N + k.1 + 1)
          (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
            (Φ (N + k.1 + 1)) (ε (N + k.1 + 1))) : EReal) +
      (((L : ℝ)⁻¹ * ∑ k : Fin L,
        Real.binEntropy ((condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
          ε (N + k.1 + 1)) /
        (1 - (condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
          ε (N + k.1 + 1)) : ℝ) : EReal) := by
  refine ⟨minimaxCombRegret_mono_right N hL hsub_comb, ?_⟩
  let C : Fin L → ℝ := fun k ↦ (condCapacity (by omega : 1 ≤ N + k.1 + 1)
    (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
      (Φ (N + k.1 + 1)) (ε (N + k.1 + 1)))).toReal
  let E : Fin L → ℝ := fun k ↦
    Real.binEntropy ((condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
      ε (N + k.1 + 1)) /
    (1 - (condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
      ε (N + k.1 + 1))
  have hC_eq : ∀ k : Fin L,
      (condCapacity (by omega : 1 ≤ N + k.1 + 1)
        (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
          (Φ (N + k.1 + 1)) (ε (N + k.1 + 1))) : EReal) = (C k : EReal) := fun k ↦
    (EReal.coe_ennreal_toReal (condCapacity_ne_top _ _)).symm
  have hterm : ∀ k : Fin L,
      minimaxBatchRegret (by omega : 1 ≤ N + k.1 + 1)
        (iidModelClass (N + k.1 + 1) Θ₁) (Φ (N + k.1 + 1)) ≤ ((C k + E k : ℝ) : EReal) := fun k ↦ by
    rw [EReal.coe_add, ← hC_eq k]
    exact (thm2_regretBounds_finite (by omega : 1 ≤ N + k.1 + 1) (iidModelClass_nonempty _ hΘ₁)
      (hsub_step k) (hε k) (hlam k)).2
  refine (minimaxCombRegret_iid_le_avg_batch N hL hΘ₁ Φ hsub_comb hproj).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum_ereal Finset.univ fun k _ ↦ hterm k)
    (EReal.coe_nonneg.mpr (inv_natCast_pos' hL).le)).trans_eq ?_
  rw [ereal_coe_sum, ← EReal.coe_mul, Finset.sum_add_distrib, mul_add, EReal.coe_add]
  congr 1
  simp_rw [hC_eq, ereal_coe_sum, ← EReal.coe_mul]

/-- **Theorem 5 (Asymptotic Combined Batch and Online Regret Bounds)**
(`\label{thmCombinedSettingBounds}`, `main.tex:707-715`): the remainder `r N` tends to `0`
uniformly in the online horizon `L ≥ 1`. -/
theorem thmCombinedSettingBounds [Fintype Y] [Nonempty Y] (Θ₁ : Set (PMF Y))
    (Φ : ∀ M : ℕ, Set (PMF (Fin M → Y))) (ε : ℕ → ℝ) (hΘ₁ : Θ₁.Nonempty)
    (hsub : ∀ M, 1 ≤ M → iidModelClass M Θ₁ ⊆ Φ M)
    (hproj : ∀ (N L : ℕ) (k : Fin L) {P}, P ∈ Φ (N + L) → combSlice N L k P ∈ Φ (N + k.1 + 1))
    (_hτ : Tendsto (fun M ↦ if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0)
      atTop (𝓝 0))
    (hε : ∀ᶠ M in atTop, 0 < ε M)
    (hτ_div : Tendsto
      (fun M ↦ (if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0) / ε M)
      atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ (L : ℕ) (hL : 1 ≤ L),
        minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) ≤
          minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ∧
        minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ≤
          (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
            (condCapacity (by omega : 1 ≤ N + k.1 + 1)
              (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
                (Φ (N + k.1 + 1)) (ε (N + k.1 + 1))) : EReal) + (r N : EReal) := by
  let lamBar : ℕ → ℝ := fun M ↦
    (if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0) / ε M
  let r₀ : ℕ → ℝ := fun M ↦
    if 0 ≤ lamBar M ∧ lamBar M ≤ 1 / 2 then Real.binEntropy (lamBar M) / (1 - lamBar M) else 0
  have hr₀_nn : ∀ M, 0 ≤ r₀ M := fun M ↦ by
    dsimp only [r₀]; split_ifs with h
    · exact div_nonneg (Real.binEntropy_nonneg h.1 (h.2.trans (by norm_num))) (by linarith [h.2])
    · exact le_rfl
  have hr₀_le : ∀ M, r₀ M ≤ 2 * Real.log 2 := fun M ↦ by
    dsimp only [r₀]; split_ifs with h
    · have h1 : Real.binEntropy (lamBar M) ≤ Real.log 2 := Real.binEntropy_le_log_two
      have h2 : 1 / 2 ≤ 1 - lamBar M := by linarith [h.2]
      calc Real.binEntropy (lamBar M) / (1 - lamBar M)
          ≤ Real.log 2 / (1 / 2) := div_le_div₀ (Real.log_nonneg (by norm_num)) h1 (by norm_num) h2
        _ = 2 * Real.log 2 := by ring
    · exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hr₀_tend : Tendsto r₀ atTop (𝓝 0) := by
    have hbin : Tendsto (fun M ↦ Real.binEntropy (lamBar M) / (1 - lamBar M)) atTop
        (𝓝 (Real.binEntropy 0 / (1 - 0))) :=
      (Real.binEntropy_continuous.continuousAt.tendsto.comp hτ_div).div
        (tendsto_const_nhds.sub hτ_div) (by norm_num : (1 - 0 : ℝ) ≠ 0)
    have hbin0 : Tendsto (fun M ↦ Real.binEntropy (lamBar M) / (1 - lamBar M)) atTop (𝓝 0) := by
      simpa [Real.binEntropy_zero] using hbin
    refine hbin0.congr' ?_
    have hev_nn : ∀ᶠ M in atTop, 0 ≤ lamBar M := hε.mono fun M hεM ↦
      div_nonneg (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hεM.le
    have hev_le : ∀ᶠ M in atTop, lamBar M ≤ 1 / 2 :=
      hτ_div.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev_nn, hev_le] with M h1 h2
    simp only [r₀, h1, h2, and_self, ↓reduceIte]
  let r : ℕ → ℝ := fun N ↦ ⨆ m : ℕ, r₀ (N + m + 1)
  have hbdd : ∀ N, BddAbove (Set.range fun m : ℕ ↦ r₀ (N + m + 1)) := fun N ↦
    ⟨2 * Real.log 2, by rintro _ ⟨m, rfl⟩; exact hr₀_le _⟩
  refine ⟨r, ?_, ?_⟩
  · refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hr₀_tend (δ / 2) (half_pos hδ)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hr_nn : 0 ≤ r N := (hr₀_nn (N + 0 + 1)).trans (le_ciSup (hbdd N) 0)
    have hr_le : r N ≤ δ / 2 := ciSup_le fun m ↦ by
      have hdist := hN₀ (N + m + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr₀_nn _)] at hdist
      exact hdist.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]
    linarith
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hε
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hτ_div.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun N hN L hL ↦ ?_⟩
    have hN1 : N₁ ≤ N := (le_max_left N₁ N₂).trans hN
    have hN2 : N₂ ≤ N := (le_max_right N₁ N₂).trans hN
    have hε_k : ∀ k : Fin L, 0 < ε (N + k.1 + 1) := fun k ↦ hN₁ _ (by omega)
    have hlam_k : ∀ k : Fin L,
        (condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
          ε (N + k.1 + 1) ≤ 1 / 2 := fun k ↦ by
      have h := hN₂ _ (by omega : N₂ ≤ N + k.1 + 1)
      simpa [show 1 ≤ N + k.1 + 1 by omega] using h
    have hfin := thmCombinedSettingBounds_finite N hL hΘ₁ Φ (hsub (N + L) (by omega))
      (fun k ↦ hsub (N + k.1 + 1) (by omega)) (fun k P hP ↦ hproj N L k hP) ε hε_k hlam_k
    refine ⟨hfin.1, hfin.2.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_))⟩
    have havg : (L : ℝ)⁻¹ * ∑ k : Fin L,
        Real.binEntropy ((condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
          ε (N + k.1 + 1)) /
        (1 - (condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
          ε (N + k.1 + 1)) ≤ (L : ℝ)⁻¹ * ∑ _ : Fin L, r N := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
        (inv_natCast_pos' hL).le
      have hnn : 0 ≤ lamBar (N + k.1 + 1) := div_nonneg (by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (hε_k k).le
      have hle : lamBar (N + k.1 + 1) ≤ 1 / 2 := by
        simpa [lamBar, show 1 ≤ N + k.1 + 1 by omega] using hlam_k k
      have hr_eq : r₀ (N + k.1 + 1) =
          Real.binEntropy ((condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
            ε (N + k.1 + 1)) /
          (1 - (condCapacity (by omega : 1 ≤ N + k.1 + 1) (Φ (N + k.1 + 1))).toReal /
            ε (N + k.1 + 1)) := by
        dsimp only [r₀]
        split_ifs with hcond
        · simp [lamBar, show 1 ≤ N + k.1 + 1 by omega]
        · exact False.elim (hcond ⟨hnn, hle⟩)
      rw [← hr_eq]
      exact le_ciSup (hbdd N) k.1
    refine havg.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

end MinimaxCombinedBounds

end Papers.arxiv_2405_07252

